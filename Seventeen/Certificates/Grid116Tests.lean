import Seventeen.Certificates.Grid116
/-! The finite tests of the grid and of its first regions. -/
set_option maxRecDepth 100000
theorem Grid116.ok : Grid116.grid.Ok := by test_grid
theorem Grid116.start : Grid116.grid.Start Grid116.cells lowCase (nth [] Grid116.cuts) := by test_start
