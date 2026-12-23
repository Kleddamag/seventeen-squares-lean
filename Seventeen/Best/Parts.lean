import Seventeen.AllBest
import Seventeen.Cells.TableBalls

/-! The parts of the proof of `AllBest`, and that they are enough. `α`, `β` are Bidwell's two angles. The table (`Cells/Table.lean`) uses another frame
and another order of the squares than `AllBest.lean`: `back` turns the box, `place` renumbers. -/
open Real Set Ball

/-- the number in `AllBest` of the square `i` of the table -/
def place : Fin 17 → Fin 17 := ![2, 6, 9, 1, 4, 10, 8, 15, 12, 13, 14, 16, 11, 3, 5, 7, 0]
theorem place_bijective : place.Bijective := by decide
/-- from the frame of `AllBest` to the frame of the table -/
def back (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (L - p.2, p.1)

/-- Every packing arises by a symmetry and a renumbering from one whose squares are in the table. -/
def Found : Prop := ∀ a b L, Bidwell a b L → ∀ z θ, IsPacking L z θ → ∃ g ∈ symmetries L, ∃ e : Equiv.Perm (Fin 17), ∃ z' θ',
  IsPacking L z' θ' ∧ Fits table z' θ' ∧ ∀ i, square (z i) (θ i) = g '' square (z' (e i)) (θ' (e i))

/-- In the table all squares except `O` are where `AllBest` says, for some `l`, `m`, `t`. Nothing is said yet about the size of these. -/
def Rigid : Prop := ∀ a b L, Bidwell a b L → ∀ z θ, IsPacking L z θ → Fits table z θ →
  ∃ w : Choice, ∀ i ≠ Sq.O, z i = back L (w.centre (2 * arctan a) (2 * arctan b) L (place i)) ∧
    dir (θ i) = dir (w.angle (2 * arctan a) (2 * arctan b) (place i))

/-- Then the choice is allowed, with the centre and the angle of `O` in it. -/
def Loose : Prop := ∀ a b L, Bidwell a b L → ∀ z θ, IsPacking L z θ → Fits table z θ →
  (∃ w : Choice, ∀ i ≠ Sq.O, z i = back L (w.centre (2 * arctan a) (2 * arctan b) L (place i)) ∧
    dir (θ i) = dir (w.angle (2 * arctan a) (2 * arctan b) (place i))) →
  ∃ w : Choice, w.Ok (2 * arctan a) L ∧
    ∀ i, square (z i) (θ i) = back L '' square (w.centre (2 * arctan a) (2 * arctan b) L (place i)) (w.angle (2 * arctan a) (2 * arctan b) (place i))

/-- Every allowed choice is a packing. -/
def Enough : Prop := ∀ a b L, Bidwell a b L → ∀ w : Choice, w.Ok (2 * arctan a) L →
  IsPacking L (w.centre (2 * arctan a) (2 * arctan b) L) (w.angle (2 * arctan a) (2 * arctan b))

/-- A symmetry and a renumbering make a packing out of a packing. -/
def Same : Prop := ∀ L z θ z' θ', IsPacking L z' θ' → ∀ g ∈ symmetries L, ∀ e : Equiv.Perm (Fin 17),
  (∀ i, square (z i) (θ i) = g '' square (z' (e i)) (θ' (e i))) → IsPacking L z θ

theorem symm_back {L : ℝ} {g : ℝ × ℝ → ℝ × ℝ} (h : g ∈ symmetries L) : g ∘ back L ∈ symmetries L := by
  simp only [symmetries, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [funext_iff, Function.comp, back]

/-- **The parts are enough.** -/
theorem allBest_of_parts (found : Found) (rigid : Rigid) (loose : Loose) (enough : Enough) (same : Same) : AllBest := by
  intro a b L h z θ
  constructor
  · intro hp
    obtain ⟨g, hg, e, z', θ', hp', hT, hs⟩ := found a b L h z θ hp
    obtain ⟨w, hw, hs'⟩ := loose a b L h z' θ' hp' hT (rigid a b L h z' θ' hp' hT)
    refine ⟨w, hw, g ∘ back L, symm_back hg, e.trans (Equiv.ofBijective place place_bijective), fun i => ?_⟩
    rw [hs, hs', image_comp]; rfl
  · rintro ⟨w, hw, g, hg, e, hs⟩
    exact same L z θ _ _ (enough a b L h w hw) g hg e hs
