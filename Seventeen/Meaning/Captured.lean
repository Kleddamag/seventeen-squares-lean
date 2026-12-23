import Seventeen.Meaning.Bridge
import Seventeen.Certificates.Grid48Tests
import Seventeen.Certificates.Grid116Tests
import Seventeen.Chain.Stage1
import Seventeen.Chain.Stage2Tests
import Seventeen.Chain.Stage3Tests
/-! The captured group: three stages lead from Bidwell's cells to the table of the last step. -/
namespace Cover

theorem stage1 : Reach bidwell after1 := Reach.start.next Grid48.ok Grid48.start Stage1.leads
/-- In stage 2 the square of cell 9 is not left of the line `x = 323600`. -/
theorem stage2 : Reach bidwell after2 :=
  (stage1.cases (by decide) (Place.two_boxes (by decide) (by decide) (by decide)) Grid116.ok Left.start Left.leads).next Grid116.ok Right.start Right.leads
/-- A packing with squares in Bidwell's cells has them in the rows of the table. -/
theorem captured : Captured := (stage2.next Stage3.ok Stage3.start Stage3.leads).captured
end Cover
