import Seventeen.Geometry.Separation
import Seventeen.Geometry.Polygon
import Seventeen.Cells.Shapes

/-! Every centre of a packing lies in one of the 21 cells, and the symmetries of the box permute the cells. -/
open Real Set

namespace Cells

/-- The point `p`, measured from the middle of the box, lies in the cell `c`. -/
def At (c : ℕ) (p : ℝ × ℝ) : Prop := ∃ l ∈ polys c, Hull l (20000 * p.1, 20000 * p.2)

/-- The cells under `(x, y) ↦ (y, x)` and `(x, y) ↦ (-x, y)`. -/
def swap : Fin 21 → Fin 21 := ![0, 6, 5, 8, 7, 2, 1, 4, 3, 10, 9, 12, 11, 13, 16, 15, 14, 17, 20, 19, 18]
def flip : Fin 21 → Fin 21 := ![0, 7, 6, 5, 8, 3, 2, 1, 4, 11, 10, 9, 12, 14, 13, 16, 15, 18, 17, 20, 19]

theorem At.swap {c : Fin 21} {p : ℝ × ℝ} : At c p → At (swap c) (p.2, p.1) := fun ⟨l, hl, h⟩ =>
  have ⟨l', hl', e⟩ := (by decide +kernel : ∀ c : Fin 21, ∀ l ∈ polys c, ∃ l' ∈ polys (Cells.swap c),
    ∀ v ∈ l, (v.2, v.1) ∈ l') c l hl
  ⟨l', hl', fun a b c H => by linarith [h b a c fun v hv => by linarith [H _ (e v hv)]]⟩

theorem At.flip {c : Fin 21} {p : ℝ × ℝ} : At c p → At (flip c) (-p.1, p.2) := fun ⟨l, hl, h⟩ =>
  have ⟨l', hl', e⟩ := (by decide +kernel : ∀ c : Fin 21, ∀ l ∈ polys c, ∃ l' ∈ polys (Cells.flip c),
    ∀ v ∈ l, (-v.1, v.2) ∈ l') c l hl
  ⟨l', hl', fun a b c H => by linarith [h (-a) b c fun v hv => by have := H _ (e v hv); push_cast at this; linarith]⟩

/-- Proves that `p` lies in part `k` of the cell `c`. -/
local macro "cell" c:term:max k:term:max : tactic => `(tactic| (
  refine ⟨$c, _, List.mem_of_getElem? (i := $k) rfl, .of_inside ?_ ?_⟩ <;> norm_num [left, Inside, quart]
  all_goals (try constructorm* _ ∧ _) <;> linarith))

/-- The cells cover the square of the centres. -/
theorem cover {p : ℝ × ℝ} (h : |p.1| ≤ 1.8378 ∧ |p.2| ≤ 1.8378) : ∃ c : Fin 21, At c p := by
  obtain ⟨x, y⟩ := p
  dsimp only at h
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨c, hc⟩ := this (-x) (by simpa using h) (by linarith)
    exact ⟨_, by simpa using hc.flip⟩
  wlog hy : 0 ≤ y generalizing y
  · obtain ⟨c, hc⟩ := this (-y) (by simpa using h) (by linarith)
    exact ⟨_, by simpa using hc.swap.flip.swap⟩
  wlog hxy : y ≤ x generalizing x y
  · obtain ⟨c, hc⟩ := this y hy x h.symm hx (by linarith)
    exact ⟨_, hc.swap⟩
  replace h := (abs_le.1 h.1).2
  -- half of a quarter is left, cut along the edges of the cells
  rcases le_total (20000 * x) 7700 with h1 | h1
  · rcases le_total (20000 * (x + y)) 14040 with h2 | h2
    exacts [by cell 0 0, by cell 13 0]
  rcases le_total (12300 * (20000 * y - 6340)) (2060 * (20000 * x - 7700)) with h2 | h2
  · rcases le_total (6620 * (20000 * y)) (8400 * (26620 - 20000 * x)) with h3 | h3
    exacts [by cell 9 0, by cell 1 0]
  rcases le_total (20000 * (x + y)) 41200 with h3 | h3
  · rcases le_total (9040 * (20000 * x - 20000)) (3760 * (20000 * y - 8400)) with h4 | h4
    exacts [by cell 13 0, by cell 1 0]
  rcases le_total (7640 * (20000 * y - 17440)) (1460 * (20000 * x - 23760)) with h4 | h4
  · rcases le_total (5356 * (20000 * y - 18160)) (740 * (36756 - 20000 * x)) with h5 | h5
    exacts [by cell 1 0, by cell 17 0]
  · rcases le_total (20000 * (x + y)) 50300 with h5 | h5
    exacts [by cell 17 1, by cell 17 0]
end Cells
