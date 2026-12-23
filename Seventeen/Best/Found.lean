import Seventeen.Best.Parts
import Seventeen.Meaning.Bridge
import Seventeen.LastStep.NoSmaller

/-! Every best packing comes from one in the table (`Found`), and a symmetry and a renumbering keep packings (`Same`). -/
open Real Set

/-- The symmetries of the box are the two mirrors by turns … -/
theorem exists_move {L : ℝ} {g : ℝ × ℝ → ℝ × ℝ} (h : g ∈ symmetries L) : ∃ n, move L n = g := by
  simp only [symmetries, mem_insert_iff, mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> [use 0; use 7; use 3; use 4; use 1; use 2; use 6; use 5] <;>
    ext <;> simp [move, mirror]

/-- … and the ways back are symmetries too. -/
theorem move_symm {L : ℝ} {n : ℕ} (hn : n < 8) : ⇑(move L n).symm ∈ symmetries L := by
  simp only [symmetries, mem_insert_iff, mem_singleton_iff, funext_iff]
  interval_cases n <;> simp [move, mirror, neg_add_eq_sub]

theorem same : Same := fun L z θ z' θ' h g hg e hs => by
  obtain ⟨n, rfl⟩ := exists_move hg
  exact h.map (move L n) (move_box L n) e.toEmbedding fun i => by rw [hs, preimage_image_eq _ (move L n).injective]; rfl

open Cover in
/-- `Found` from what the certificates show, the hypotheses of `Cover.search`. -/
theorem found {groups : List ℕ} (single : ∀ c ∈ [0, 1, 9, 13, 17], Single c) (impossible : ∀ g ∈ groups, Impossible g)
    (captured : Captured) (test : covers (bidwell :: groups)) : Found := fun a b L h z θ hp => by
  obtain ⟨⟨l1, l2⟩, -⟩ := lower h
  obtain ⟨n, hn, e, z', θ', hp', fits, hs⟩ := search single impossible captured test l2.le hp
  exact ⟨_, move_symm hn, e.symm, _, θ', hp', fits_table ⟨l1.le, l2.le⟩ fits, fun i => by
    rw [(move L n).image_symm, hs, e.apply_symm_apply]⟩
