import Seventeen.Certificates.Twins
/-! The finite tests of this grid and of its first regions. -/
set_option maxRecDepth 100000
theorem Twins.ok : Twins.grid.Ok := by test_grid
theorem Twins.start : Twins.grid.Start Twins.cells twins (nth [] Twins.cuts) := by test_start
