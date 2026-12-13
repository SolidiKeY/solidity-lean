namespace Solidity.Docs

structure DocFile where
  path : String
  lines : List String
deriving Inhabited

abbrev Corpus := List DocFile

namespace HistoryPurged

def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def tokenChar (c : Char) : Bool := wordChar c || c == '-'

def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

def boundaryAfter : List Char → Bool
  | [] => true
  | c :: _ => !wordChar c

def digitRun : List Char → Bool
  | [] => true
  | c :: cs => if c.isDigit then digitRun cs else !wordChar c

def idTail : List Char → Bool
  | c :: cs => c.isDigit && digitRun cs
  | [] => false

def hasProcessIdFrom : Bool → List Char → Bool
  | _, [] => false
  | prev, c :: cs =>
    (!prev && (c == 'G' || c == 'H') && idTail cs) || hasProcessIdFrom (wordChar c) cs

def hasProcessId (l : String) : Bool := hasProcessIdFrom false l.toList

def segmentTail : List Char → Bool
  | [] => true
  | '-' :: c :: cs => lower c && segmentTail cs
  | c :: cs => (lower c || c.isDigit) && segmentTail cs

def segments : List Char → Bool
  | '-' :: c :: cs => lower c && segmentTail cs
  | _ => false

def afterDigits : List Char → Bool
  | c :: cs => if lower c then segments cs else segments (c :: cs)
  | [] => false

def digitPart : Nat → List Char → Bool
  | _, [] => false
  | n, c :: cs => if c.isDigit then n < 2 && digitPart (n + 1) cs else 0 < n && afterDigits (c :: cs)

def wordPrefixes : List (List Char) :=
  ["and", "the", "its", "old", "cxx", "erc"].map String.toList

def letterPart : List Char → List Char → Bool
  | _, [] => false
  | acc, c :: cs =>
    if lower c then acc.length < 3 && letterPart (c :: acc) cs
    else 0 < acc.length && !List.contains wordPrefixes acc.reverse && digitPart 0 (c :: cs)

def isStepId (token : List Char) : Bool := letterPart [] token

def hasStepIdFrom : List Char → List Char → Bool
  | acc, [] => isStepId acc.reverse
  | acc, c :: cs =>
    if tokenChar c then hasStepIdFrom (c :: acc) cs
    else isStepId acc.reverse || hasStepIdFrom [] cs

def hasStepId (l : String) : Bool := hasStepIdFrom [] l.toList

def dateAt : List Char → Bool
  | '2' :: '0' :: a :: b :: '-' :: c :: d :: '-' :: e :: f :: rest =>
    a.isDigit && b.isDigit && c.isDigit && d.isDigit && e.isDigit && f.isDigit &&
      boundaryAfter rest
  | _ => false

def hasDateFrom : Bool → List Char → Bool
  | _, [] => false
  | prev, c :: cs => (!prev && dateAt (c :: cs)) || hasDateFrom (wordChar c) cs

def hasDate (l : String) : Bool := hasDateFrom false l.toList

def wordAt : List Char → List Char → Bool
  | [], rest => boundaryAfter rest
  | _ :: _, [] => false
  | w :: ws, c :: cs => c.toLower == w && wordAt ws cs

def hasWordFrom (w : List Char) : Bool → List Char → Bool
  | _, [] => false
  | prev, c :: cs => (!prev && wordAt w (c :: cs)) || hasWordFrom w (wordChar c) cs

def hasWord (w : String) (l : String) : Bool := hasWordFrom w.toList false l.toList

def historyWords : List String := ["landed", "merged", "was"]

def datedHistory (l : String) : Bool := hasDate l && List.any historyWords (hasWord · l)

def historyLine (l : String) : Bool := hasProcessId l || hasStepId l || datedHistory l

end HistoryPurged

def historyFree (c : Corpus) : Bool :=
  c.all fun f => f.lines.all fun l => !HistoryPurged.historyLine l

end Solidity.Docs
