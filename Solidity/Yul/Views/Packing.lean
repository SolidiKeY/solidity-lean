import Solidity.Yul.Layout.Shared.Vocabulary
/-!
# Packed field arithmetic and typed scalar codec interfaces

Storage offsets count from the least significant byte, unlike memory words.
`Storage.Loc.word` is reused; no hash injectivity is postulated. The existing
G27 layout is word-granular, so packed-field/source layout agreement is an
explicit obligation, not a replacement for that owner's layout.
-/
