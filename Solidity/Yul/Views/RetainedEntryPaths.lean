import Solidity.Yul.Views.RetainedArrayLength

namespace Solidity.Yul.Views

def valueStoragePathsM {D : Source.Layout} {σ : Source.STy} (v : Source.Val D σ) : List Source.SPath := by
  cases v with
  | storRef _ p => exact [p]
  | udvt v => exact valueStoragePathsM v
  | int | bool | address | fixedBytes | fixed | enum | contract | internalFn | externalFn | memRef | cdRef => exact []
termination_by structural v

/-- Syntactic reference collection from actual typed values. No current-length
or historical index-formation assertion is made. UDVT payloads are traversed:
valid frontends restrict them further, but arbitrary Layout does not. -/
@[implemented_by valueStoragePathsM]
def valueStoragePaths {D : Source.Layout} : {σ : Source.STy} → Source.Val D σ → List Source.SPath := by
  intro σ v
  induction v with
  | storRef _ p => exact [p]
  | udvt _ ih => exact ih
  | int | bool | address | fixedBytes | fixed | enum | contract | internalFn | externalFn | memRef | cdRef => exact []


def localStoragePathsM {D : Source.Layout} {Γ : Source.RCtx} (locals : Source.Locals D Γ) : List Source.SPath := by
  cases locals with
  | nil => exact []
  | cons value rest => exact valueStoragePaths value ++ localStoragePathsM rest
termination_by structural locals

@[implemented_by localStoragePathsM]
def localStoragePaths {D : Source.Layout} : {Γ : Source.RCtx} → Source.Locals D Γ → List Source.SPath := by
  intro Γ locals
  induction locals with
  | nil => exact []
  | cons value rest ih => exact valueStoragePaths value ++ ih


def returnStoragePathsM {D : Source.Layout} {types : List Source.STy} (values : Source.Vals D types) : List Source.SPath := by
  cases values with
  | nil => exact []
  | cons value rest => exact valueStoragePaths value ++ returnStoragePathsM rest
termination_by structural values

@[implemented_by returnStoragePathsM]
def returnStoragePaths {D : Source.Layout} : {types : List Source.STy} → Source.Vals D types → List Source.SPath := by
  intro types values
  induction values with
  | nil => exact []
  | cons value rest ih => exact valueStoragePaths value ++ ih










end Solidity.Yul.Views
