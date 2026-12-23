import Seventeen.Certificates.Grid116
import Seventeen.Checker.Load
/-! The one group that needs the fine grid, in two cases: the square of cell 6 lies below or above a line. -/
set_option maxRecDepth 100000
leads Low.leads Grid116 never "data/low.txt"
same_grid High Grid116 highCase
leads High.leads High never "data/high.txt"
theorem High.start : High.grid.Start High.cells highCase (nth [] High.cuts) := by test_start
