// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface IERC721 {
    function ownerOf(uint256 tokenId) external view returns (address);
    function safeTransferFrom(address from, address to, uint256 tokenId) external;
}

/// Fixed-price listings, offers whose ether is held in escrow, a fee on every
/// sale, and pull payments. Sellers keep their token until it is sold.
/// @custom:key invariant feeBps <= 1000
contract NftMarketplaceTry {
    struct Listing {
        address seller;
        uint256 price;
    }

    struct Offer {
        address maker;
        address collection;
        uint256 tokenId;
        uint256 amount;
        uint256 expiry;
    }

    uint256 public constant MAX_FEE_BPS = 1000;
    uint256 private constant BPS = 10000;

    address public owner;
    address public feeRecipient;
    uint256 public feeBps;
    bool public paused;
    bool private entered;
    uint256 public nextOfferId;
    mapping(address => mapping(uint256 => Listing)) public listings;
    mapping(uint256 => Offer) public offers;
    mapping(address => uint256) public pendingWithdrawals;

    event Listed(address indexed collection, uint256 indexed tokenId, address indexed seller, uint256 price);
    event ListingCancelled(address indexed collection, uint256 indexed tokenId);
    event Sold(address indexed collection, uint256 indexed tokenId, address seller, address buyer, uint256 price);
    event OfferMade(uint256 indexed offerId, address indexed maker, uint256 amount, uint256 expiry);
    event OfferCancelled(uint256 indexed offerId);
    event Withdrawn(address indexed account, uint256 amount);
    event FeeChanged(address feeRecipient, uint256 feeBps);
    event PausedSet(bool paused);
    event OwnershipTransferred(address indexed from, address indexed to);

    error NotOwner(address caller);
    error NotSeller(address caller);
    error NotOfferMaker(address caller);
    error NotTokenOwner(address caller);
    error Paused();
    error Reentered();
    error ZeroAddress();
    error ZeroPrice();
    error NotListed();
    error WrongPayment(uint256 sent, uint256 price);
    error FeeTooHigh(uint256 feeBps);
    error BadExpiry(uint256 expiry);
    error NoSuchOffer(uint256 offerId);
    error OfferExpired(uint256 expiry);
    error NothingToWithdraw();
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert Paused();
        _;
    }

    modifier nonReentrant() {
        if (entered) revert Reentered();
        entered = true;
        _;
        entered = false;
    }

    /// @custom:key ensures owner == msg.sender && feeRecipient == feeRecipient_ && feeRecipient_ != 0
    /// @custom:key ensures feeBps == feeBps_ && !paused && !entered && nextOfferId == 0
    constructor(address feeRecipient_, uint256 feeBps_) {
        if (feeRecipient_ == address(0)) revert ZeroAddress();
        if (feeBps_ > MAX_FEE_BPS) revert FeeTooHigh(feeBps_);
        owner = msg.sender;
        feeRecipient = feeRecipient_;
        feeBps = feeBps_;
    }

    /// @notice Offer a token the caller holds for a fixed price.
    /// @custom:key ensures !paused && price > 0
    /// @custom:key ensures listings[collection][tokenId].seller == msg.sender && listings[collection][tokenId].price == price
    /// @custom:key assignable listings[collection][tokenId]
    function list(address collection, uint256 tokenId, uint256 price) external whenNotPaused {
        if (price == 0) revert ZeroPrice();
        try IERC721(collection).ownerOf(tokenId) returns (address holder) {
            if (holder != msg.sender) revert NotTokenOwner(msg.sender);
        } catch {
            revert TransferFailed();
        }
        listings[collection][tokenId] = Listing(msg.sender, price);
        emit Listed(collection, tokenId, msg.sender, price);
    }

    /// @custom:key ensures price > 0 && \old(listings[collection][tokenId].seller) == msg.sender
    /// @custom:key ensures listings[collection][tokenId].seller == msg.sender && listings[collection][tokenId].price == price
    /// @custom:key assignable listings[collection][tokenId]
    function updatePrice(address collection, uint256 tokenId, uint256 price) external {
        Listing storage item = listings[collection][tokenId];
        if (item.seller != msg.sender) revert NotSeller(msg.sender);
        if (price == 0) revert ZeroPrice();
        item.price = price;
        emit Listed(collection, tokenId, msg.sender, price);
    }

    /// @custom:key ensures \old(listings[collection][tokenId].seller) == msg.sender
    /// @custom:key ensures listings[collection][tokenId].seller == 0 && listings[collection][tokenId].price == 0
    /// @custom:key assignable listings[collection][tokenId]
    function cancelListing(address collection, uint256 tokenId) external {
        if (listings[collection][tokenId].seller != msg.sender) revert NotSeller(msg.sender);
        delete listings[collection][tokenId];
        emit ListingCancelled(collection, tokenId);
    }

    /// @notice Buy a listed token at exactly its price.
    /// @custom:key ensures !paused && !\old(entered) && !entered
    /// @custom:key ensures \old(listings[collection][tokenId].seller) != 0
    /// @custom:key ensures msg.value == \old(listings[collection][tokenId].price)
    /// @custom:key ensures listings[collection][tokenId].seller == 0 && listings[collection][tokenId].price == 0
    /// @custom:key ensures \forall address a; a != \old(listings[collection][tokenId].seller) && a != feeRecipient -> pendingWithdrawals[a] == \old(pendingWithdrawals[a])
    /// @custom:key ensures \old(listings[collection][tokenId].seller) != feeRecipient -> pendingWithdrawals[\old(listings[collection][tokenId].seller)] == \old(pendingWithdrawals[listings[collection][tokenId].seller]) + (msg.value - msg.value * feeBps / 10000)
    /// @custom:key ensures \old(listings[collection][tokenId].seller) != feeRecipient -> pendingWithdrawals[feeRecipient] == \old(pendingWithdrawals[feeRecipient]) + msg.value * feeBps / 10000
    /// @custom:key ensures \old(listings[collection][tokenId].seller) == feeRecipient -> pendingWithdrawals[feeRecipient] == \old(pendingWithdrawals[feeRecipient]) + msg.value
    /// @custom:key assignable listings[collection][tokenId], pendingWithdrawals[*], entered
    function buy(address collection, uint256 tokenId) external payable nonReentrant whenNotPaused {
        Listing memory item = listings[collection][tokenId];
        if (item.seller == address(0)) revert NotListed();
        if (msg.value != item.price) revert WrongPayment(msg.value, item.price);
        delete listings[collection][tokenId];
        _settle(item.seller, item.price);
        emit Sold(collection, tokenId, item.seller, msg.sender, item.price);
        IERC721(collection).safeTransferFrom(item.seller, msg.sender, tokenId);
    }

    /// @notice Offer `msg.value` for a token until `expiry`; the ether stays here.
    /// @custom:key ensures !paused && msg.value > 0 && expiry > block.timestamp
    /// @custom:key ensures \result == \old(nextOfferId) && (\result != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> nextOfferId == \result + 1)
    /// @custom:key ensures offers[\result].maker == msg.sender && offers[\result].collection == collection
    /// @custom:key ensures offers[\result].tokenId == tokenId && offers[\result].amount == msg.value
    /// @custom:key ensures offers[\result].expiry == expiry
    /// @custom:key assignable offers[\old(nextOfferId)], nextOfferId
    function makeOffer(address collection, uint256 tokenId, uint256 expiry)
        external payable whenNotPaused returns (uint256 offerId)
    {
        if (msg.value == 0) revert ZeroPrice();
        if (expiry <= block.timestamp) revert BadExpiry(expiry);
        offerId = nextOfferId;
        unchecked { nextOfferId = offerId + 1; } // 2^256 offers cannot be made
        offers[offerId] = Offer(msg.sender, collection, tokenId, msg.value, expiry);
        emit OfferMade(offerId, msg.sender, msg.value, expiry);
    }

    /// @notice Take an offer back; its ether can then be withdrawn.
    /// @custom:key ensures \old(offers[offerId].maker) == msg.sender && offers[offerId].maker == 0 && offers[offerId].amount == 0
    /// @custom:key ensures pendingWithdrawals[msg.sender] == \old(pendingWithdrawals[msg.sender]) + \old(offers[offerId].amount)
    /// @custom:key assignable offers[offerId], pendingWithdrawals[msg.sender]
    function cancelOffer(uint256 offerId) external {
        Offer storage offer = offers[offerId];
        if (offer.maker != msg.sender) revert NotOfferMaker(msg.sender);
        uint256 amount = offer.amount;
        delete offers[offerId];
        pendingWithdrawals[msg.sender] += amount;
        emit OfferCancelled(offerId);
    }

    /// @notice Sell the token an open offer asks for to its maker.
    /// @custom:key ensures !paused && !\old(entered) && !entered
    /// @custom:key ensures \old(offers[offerId].maker) != 0 && \old(offers[offerId].expiry) >= block.timestamp
    /// @custom:key ensures offers[offerId].maker == 0 && offers[offerId].amount == 0
    /// @custom:key ensures listings[\old(offers[offerId].collection)][\old(offers[offerId].tokenId)].seller == 0 && listings[\old(offers[offerId].collection)][\old(offers[offerId].tokenId)].price == 0
    /// @custom:key ensures \forall address a; a != msg.sender && a != feeRecipient -> pendingWithdrawals[a] == \old(pendingWithdrawals[a])
    /// @custom:key ensures msg.sender != feeRecipient -> pendingWithdrawals[msg.sender] == \old(pendingWithdrawals[msg.sender]) + (\old(offers[offerId].amount) - \old(offers[offerId].amount) * feeBps / 10000)
    /// @custom:key ensures msg.sender != feeRecipient -> pendingWithdrawals[feeRecipient] == \old(pendingWithdrawals[feeRecipient]) + \old(offers[offerId].amount) * feeBps / 10000
    /// @custom:key ensures msg.sender == feeRecipient -> pendingWithdrawals[feeRecipient] == \old(pendingWithdrawals[feeRecipient]) + \old(offers[offerId].amount)
    /// @custom:key assignable offers[offerId], listings[\old(offers[offerId].collection)][\old(offers[offerId].tokenId)], pendingWithdrawals[*], entered
    function acceptOffer(uint256 offerId) external nonReentrant whenNotPaused {
        Offer memory offer = offers[offerId];
        if (offer.maker == address(0)) revert NoSuchOffer(offerId);
        if (offer.expiry < block.timestamp) revert OfferExpired(offer.expiry);
        delete offers[offerId];
        delete listings[offer.collection][offer.tokenId];
        _settle(msg.sender, offer.amount);
        emit Sold(offer.collection, offer.tokenId, msg.sender, offer.maker, offer.amount);
        IERC721(offer.collection).safeTransferFrom(msg.sender, offer.maker, offer.tokenId);
    }

    /// @notice Collect everything owed to the caller.
    /// @custom:key ensures \old(pendingWithdrawals[msg.sender]) > 0 && pendingWithdrawals[msg.sender] == 0
    /// @custom:key ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - \old(pendingWithdrawals[msg.sender])
    /// @custom:key assignable pendingWithdrawals[msg.sender], entered
    function withdraw() external nonReentrant {
        uint256 amount = pendingWithdrawals[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        pendingWithdrawals[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
        emit Withdrawn(msg.sender, amount);
    }

    /// @custom:key ensures \old(owner) == msg.sender && feeRecipient == feeRecipient_ && feeRecipient_ != 0 && feeBps == feeBps_
    /// @custom:key assignable feeRecipient, feeBps
    function setFee(address feeRecipient_, uint256 feeBps_) external onlyOwner {
        if (feeRecipient_ == address(0)) revert ZeroAddress();
        if (feeBps_ > MAX_FEE_BPS) revert FeeTooHigh(feeBps_);
        feeRecipient = feeRecipient_;
        feeBps = feeBps_;
        emit FeeChanged(feeRecipient_, feeBps_);
    }

    /// @custom:key ensures \old(owner) == msg.sender && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures \old(owner) == msg.sender && owner == newOwner && newOwner != 0
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @notice The fee on a sale at `price`, rounded down.
    /// @custom:key ensures \result == price * feeBps / 10000 && \result <= price
    /// @custom:key assignable \nothing
    function feeOf(uint256 price) public view returns (uint256) {
        return price * feeBps / BPS;
    }

    /// Credit a sale: the fee to `feeRecipient`, the rest to the seller.
    function _settle(address seller, uint256 price) private {
        uint256 fee = feeOf(price);
        uint256 proceeds;
        unchecked { proceeds = price - fee; } // feeBps <= MAX_FEE_BPS < BPS
        pendingWithdrawals[seller] += proceeds;
        pendingWithdrawals[feeRecipient] += fee;
    }
}
