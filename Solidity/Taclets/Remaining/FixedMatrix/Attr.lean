import Solidity.Calculus.Closers

/-! The evaluation equations a matrix leaf is stepped by: the closer's, without its frame
lemmas, whose place the facts of `StorageMatrix` and `MemMatrix` take. -/

/-- Evaluation equations of one update of a fixed-matrix leaf. -/
register_simp_attr matrix_eval
