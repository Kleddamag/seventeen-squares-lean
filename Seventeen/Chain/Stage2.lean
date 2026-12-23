import Seventeen.Certificates.Grid116
import Seventeen.Checker.Load
import Seventeen.Chain.After
/-! Stage 2, on the bins of `Grid116`: from `after1` to `after2`. There are two cases: the left one is impossible, the right one leads on. -/
set_option maxRecDepth 100000
same_grid Left Grid116 leftCase
leads Left.leads Left never "data/left.txt"
same_grid Right Grid116 rightCase
def Right.goal : St → Bool := Right.grid.inside after2
leads Right.leads Right Right.goal "data/stage2.txt"
