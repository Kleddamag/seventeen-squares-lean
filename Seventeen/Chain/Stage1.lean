import Seventeen.Certificates.Grid48
import Seventeen.Checker.Load
import Seventeen.Chain.After
/-! Stage 1 of the chain, on the grid of 48 bins: from the cells to the places `after1`. -/
set_option maxRecDepth 100000
def Stage1.goal : St → Bool := Grid48.grid.inside after1
leads Stage1.leads Grid48 Stage1.goal "data/stage1.txt"
