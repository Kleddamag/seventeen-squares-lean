import Seventeen.Certificates.Grid48
/-! The finite tests of the grid and of its first regions. -/
set_option maxRecDepth 100000
theorem Grid48.ok : Grid48.grid.Ok := by test_grid
theorem Grid48.start : Grid48.grid.Start Grid48.cells places (nth [] Grid48.cuts) := by test_start
