import Solidity.Yul.Views.RetainedRuntimePaths

namespace Solidity.Yul.Views

def locationStoragePathsM {D Γ σ} (loc : Source.Loc D Γ σ) : List Source.SPath := by
  cases loc with
  | stor p => exact [p]
  | «local» _ => exact []
  | mem _ _ => exact []
  | memByte _ _ => exact []
  | cd _ => exact []
  | cdBytes _ _ => exact []
  | cdString _ _ => exact []
  | cdArray _ _ => exact []
  | cdFixedArray _ _ => exact []

/-- Locations are observed before reading: scalar storage locations still carry
paths. This syntactic collector establishes neither pathTy nor reachability.
Local indices remain local; heap-contained references need separate traversal.
Calldata locations carry offsets, not storage paths; their actual bytes remain
in the independently preserved Source.Fr.cd carrier. -/
@[implemented_by locationStoragePathsM]
def locationStoragePaths {D Γ σ} (loc : Source.Loc D Γ σ) : List Source.SPath :=
  Source.Loc.rec (motive := fun _ _ => List Source.SPath)
    (fun _ => []) (fun p => [p]) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) loc











end Solidity.Yul.Views
