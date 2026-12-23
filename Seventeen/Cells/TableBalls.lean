import Seventeen.Geometry.Ball
import Seventeen.Cells.Table

/-! The table of `Cells/Table.lean` in ball arithmetic. -/
open Ball
open Set (Icc)

/-- The table, measured from the middle of the box, … -/
def middle : Rough 17 := fun i => let (x, x', y, y', a, a') := rows i
  ((ends (x / 500000) (x' / 500000), ends (y / 500000) (y' / 500000)), dirT (a / 32768) (a' / 32768))

/-- … and from its lower left corner, for all sides from 4.6755 to 4.6756. -/
def table : Rough 17 := fun i => let ((x, y), u) := middle i; ((x + ends 2.33775 2.3378, y + ends 2.33775 2.3378), u)

theorem fits_table {S : ℝ} (hS : S ∈ Icc (4.6755 : ℝ) 4.6756) {z : Fin 17 → ℝ × ℝ} {θ : Fin 17 → ℝ} (h : Fits middle z θ) :
    Fits table (fun i => z i + (S / 2, S / 2)) θ := by
  have half : S / 2 ∈ ends 2.33775 2.3378 := mem_ends (by push_cast; constructor <;> linarith [hS.1, hS.2])
  exact fun i => ⟨⟨mem_add (h i).1.1 half, mem_add (h i).1.2 half⟩, (h i).2⟩
