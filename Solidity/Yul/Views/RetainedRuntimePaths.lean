import Solidity.Yul.Views.RetainedEntryPaths

namespace Solidity.Yul.Views

mutual
  def runtimeStoragePathsM {D : Source.Layout} {σ : Source.STy} (value : Source.RVal D σ) : List Source.SPath := by
    cases value with
    | val v => exact valueStoragePaths v
    | const | strLit | hex => exact []
    | tuple values => exact runtimeValuesPathsM values
  termination_by structural value

  def runtimeValuesPathsM {D : Source.Layout} {types : List Source.STy} (values : Source.RVals D types) : List Source.SPath := by
    cases values with
    | nil => exact []
    | cons value rest => exact runtimeStoragePathsM value ++ runtimeValuesPathsM rest
  termination_by structural values
end

/-- Capture before getV: a tuple is not a plain Val, but each of its actual
indexed constituents may hold a retained storage reference. No conversion,
current-length test, formation witness or owner representation change. -/
@[implemented_by runtimeStoragePathsM]
def runtimeStoragePaths {D : Source.Layout} {σ : Source.STy} (value : Source.RVal D σ) : List Source.SPath :=
  Source.RVal.rec (motive_1 := fun _ _ => List Source.SPath) (motive_2 := fun _ _ => List Source.SPath)
    (fun v => valueStoragePaths v) (fun _ => []) (fun _ => []) (fun _ _ => [])
    (fun _ paths => paths) [] (fun _ _ head tail => head++tail) value

@[implemented_by runtimeValuesPathsM]
def runtimeValuesPaths {D : Source.Layout} {types : List Source.STy} (values : Source.RVals D types) : List Source.SPath :=
  Source.RVals.rec (motive_1 := fun _ _ => List Source.SPath) (motive_2 := fun _ _ => List Source.SPath)
    (fun v => valueStoragePaths v) (fun _ => []) (fun _ => []) (fun _ _ => [])
    (fun _ paths => paths) [] (fun _ _ head tail => head++tail) values






end Solidity.Yul.Views
