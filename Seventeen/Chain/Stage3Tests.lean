import Seventeen.Chain.Stage3
/-! The finite tests of the grid and of its first regions. -/
set_option maxRecDepth 100000
theorem Stage3.ok : Stage3.grid.Ok := by test_grid
theorem Stage3.start : Stage3.grid.Start Stage3.cells after2 (nth [] Stage3.cuts) := by test_start
