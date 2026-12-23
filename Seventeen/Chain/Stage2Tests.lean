import Seventeen.Chain.Stage2
/-! The finite tests of the first regions of the two cases. -/
set_option maxRecDepth 100000
theorem Left.start : Left.grid.Start Left.cells leftCase (nth [] Left.cuts) := by test_start
theorem Right.start : Right.grid.Start Right.cells rightCase (nth [] Right.cuts) := by test_start
