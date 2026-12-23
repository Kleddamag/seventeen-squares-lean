import Seventeen.Best.Parts
import Seventeen.Cells.Cover
import Seventeen.LastStep.Contacts

/-! Once sixteen squares are given by the formulas of `AllBest`, the contacts of `C`, `E`, `SE` and `O` say exactly that the choice is
allowed (`Loose` in `Best/Parts.lean`). The table leaves only one or two possible sides for each contact. -/
open Real Ball Sq
open Set (Icc image_preimage_eq)

/-- A square depends only on its direction. -/
theorem square_dir {α β : ℝ} (h : dir α = dir β) (z : ℝ × ℝ) : square z α = square z β := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [dir] at h1 h2
  simp only [square, h1, h2]

/-- `back` is one of the eight symmetries, a quarter turn, which doesn't change the angle of a square. -/
theorem back_square (L : ℝ) (p : ℝ × ℝ) (φ : ℝ) : back L '' square p φ = square (back L p) φ := by
  have e : ⇑(move L 2) = back L := by ext <;> simp [move, mirror, back]
  have h := move_square L p φ 2
  rw [e, even_two.neg_one_pow, one_mul] at h
  rw [← h, image_preimage_eq _ (e ▸ (move L 2).surjective)]

section
variable {L : ℝ} {z : Fin 17 → ℝ × ℝ} {θ : Fin 17 → ℝ} (hT : Fits table z θ) (hp : IsPacking L z θ)
include hT hp

/-- If the table rules out three normals of each of two squares, one of the two others separates them. -/
theorem one_side (i j k) (h : i ≠ j ∧ ∀ l, l = k ∨ let I := dot (turn l (table i).2) ((table j).1 - (table i).1)
    let J := dot (turn l (table j).2) ((table j).1 - (table i).1); I.m + I.r < 1 ∧ J.m + J.r < 1 := by decide +kernel) :
    width (dir (θ i)) (dir (θ j)) ≤ dot (turn k (dir (θ i))) (z j - z i) ∨
      width (dir (θ i)) (dir (θ j)) ≤ dot (turn k (dir (θ j))) (z j - z i) := by
  obtain ⟨l, hl⟩ := separation (hp.2 i j h.1)
  rcases h.2 l with rfl | ⟨h1, h2⟩
  · exact hl
  have w := one_le_width (dot_dir (θ i)) (dot_dir (θ j))
  have d := (hT j).1.sub (hT i).1
  have h1 := (Rat.cast_lt (K := ℝ)).2 h1
  have h2 := (Rat.cast_lt (K := ℝ)).2 h2
  push_cast at h1 h2
  have i1 := (abs_le.1 (show |_ - _| ≤ _ from ((hT i).2.turn l).dot d)).2
  have i2 := (abs_le.1 (show |_ - _| ≤ _ from ((hT j).2.turn l).dot d)).2
  rcases hl with hl | hl <;> linarith

/-- `O` in the corner: beside the wall, above `W` and above `SE`, here in the frame of `AllBest`. -/
theorem corner {t x y : ℝ} (hO : z O = (L - y, x)) (hSE : z SE = (L - (1 / 2 + t), 1 / 2)) (hW : z W = (L - 1 / 2, 3 / 2))
    (dSE : dir (θ SE) = dir 0) (dW : dir (θ W) = dir 0) :
    let c := cos (θ O); let s := sin (θ O); let h := (c + |s|) / 2
    h ≤ x ∧ 1 + h ≤ y ∧ 0 ≤ t ∧ t ≤ y - 1 - h + max 0 (-s / c) * max 0 (x - h + c - 1) := by
  intro c s h
  rw [show dir 0 = (1, 0) by simp [dir]] at dSE dW
  have c0 : 0 < c := pos (hT O).2.1
  have e : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
  have c1 : c ≤ 1 := cos_le_one _
  have h1 : 1 / 2 ≤ h := by
    change _ ≤ (c + |s|) / 2
    nlinarith only [e, c0, abs_nonneg s, sq_abs s, mul_nonneg c0.le (abs_nonneg s)]
  have hx : h ≤ x := by
    have := (wall (hp.1 O)).2.1
    rwa [hO, abs_of_pos c0] at this
  have ht : 0 ≤ t := by
    have := (wall (hp.1 SE)).1.2
    simp only [dir, Prod.mk.injEq] at dSE
    rw [hSE, dSE.1, dSE.2] at this
    norm_num at this
    linarith
  have hm : 0 ≤ max 0 (-s / c) * max 0 (x - h + c - 1) := by positivity
  have top := one_side hT hp SE O 2
  rw [dSE, hO, hSE] at top
  simp only [width, dot, cross, turn, dir, Prod.fst_sub, Prod.snd_sub] at top
  change (1 + |1 * c + 0 * s| + |1 * s - 0 * c|) / 2 ≤ _ ∨ (1 + |1 * c + 0 * s| + |1 * s - 0 * c|) / 2 ≤ -c * _ + -s * _ at top
  simp only [one_mul, zero_mul, add_zero, sub_zero, abs_of_pos c0] at top
  -- either O lies above the upper side of SE, or O is turned clockwise and SE lies below its lower side
  suffices H : 1 + h + t ≤ y ∨ s < 0 ∧ 1 + h ≤ y ∧ c * t ≤ c * (y - 1 - h) - s * (x - h + c - 1) by
    rcases H with H | ⟨s0, H, H'⟩
    · exact ⟨hx, by linarith, ht, by linarith⟩
    · refine ⟨hx, H, ht, ?_⟩
      have h2 : -s / c * (x - h + c - 1) ≤ max 0 (-s / c) * max 0 (x - h + c - 1) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (by linarith) c0.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_left _ _))
      refine le_trans ?_ (add_le_add_right h2 _)
      rw [← mul_le_mul_iff_right₀ c0]
      field_simp
      linarith
  rcases top with top | top
  -- the upper side of SE separates
  · left; change (1 + c + |s|) / 2 ≤ _ at top; simp only [h]; linarith
  -- the lower side of O separates
  rcases le_or_gt 0 s with s0 | s0
  · left
    have : 1 / 2 + h ≤ c * (y - 1 / 2 - t) := by simp only [h] at *; nlinarith
    nlinarith
  right
  have hh : h = (c - s) / 2 := by simp only [h, abs_of_neg s0]; ring
  have low : c * t ≤ c * (y - 1 - h) - s * (x - h + c - 1) := by
    rw [abs_of_neg s0] at top; rw [hh]; linarith
  refine ⟨s0, ?_, low⟩
  by_contra! H
  -- now the lowest corner of O lies beyond SE and inside W
  have x1 : 1 < x - h + c := by nlinarith
  have x2 : x ≤ 1 := by have := (bounds (hT O).1.2 0 1).2; rw [hO] at this; exact_mod_cast this
  have sc : 0 < c + s := pos (mem_add (hT O).2.1 (hT O).2.2)
  have y0 : 0 < y - h := by nlinarith
  have hq := subset_closure_interior _ _ (go_mem (z := z O) (θ := θ O) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num))
  refine Set.disjoint_left.1 ((hp.2 O W (by decide)).closure_left isOpen_interior) hq (inside fun k => ?_)
  rw [dW, hW, hO]
  change dot (turn k (1, 0)) ((L - 1 / 2, 3 / 2) - (L - y + 1 / 2 * c - 1 / 2 * s, x + 1 / 2 * s + 1 / 2 * c)) < 1 / 2
  fin_cases k <;> simp [dot, turn] <;> linarith

omit hp in
/-- The angle of `O` can be taken from `[-π/4, π/4]`. -/
theorem small_angle : ∃ φ, |φ| ≤ π / 4 ∧ dir φ = dir (θ O) := by
  obtain ⟨h1, h2⟩ : sin (θ O) ∈ _ := bounds (hT O).2.2 (-1 / 2) (1 / 2)
  have r := one_lt_sqrt_two
  push_cast at h1 h2
  refine ⟨arcsin (sin (θ O)), abs_le.2 ⟨(le_arcsin_iff_sin_le' ?_).2 ?_, (arcsin_le_iff_le_sin' ?_).2 ?_⟩,
    Prod.ext ((cos_arcsin _).trans ?_) (sin_arcsin (neg_one_le_sin _) (sin_le_one _))⟩
  · constructor <;> linarith [pi_pos]
  · rw [sin_neg, sin_pi_div_four]; linarith
  · constructor <;> linarith [pi_pos]
  · rw [sin_pi_div_four]; linarith
  · exact (abs_cos_eq_sqrt_one_sub_sin_sq _).symm.trans (abs_of_pos (pos (hT O).2.1))

/-- All conditions hold, with the centre of `O` and its angle `φ`. -/
theorem allowed {w : Choice} {α β φ : ℝ} (hφ : |φ| ≤ π / 4) (hd : dir φ = dir (θ O))
    (hw : ∀ i ≠ O, z i = back L (w.centre α β L (place i)) ∧ dir (θ i) = dir (w.angle α β (place i))) :
    Choice.Ok ⟨w.l, w.m, w.t, (z O).2, L - (z O).1, φ⟩ α L := by
  obtain ⟨A1, A2⟩ := hw A (by decide)
  obtain ⟨C1, C2⟩ := hw C (by decide)
  obtain ⟨E1, E2⟩ := hw E (by decide)
  obtain ⟨W1, W2⟩ := hw W (by decide)
  obtain ⟨S1, S2⟩ := hw SE (by decide)
  simp only [show place A = 10 from rfl, show place C = 13 from rfl, show place E = 14 from rfl, show place W = 1 from rfl,
    show place SE = 0 from rfl, Choice.centre, Choice.angle, back, Matrix.cons_val] at A1 A2 C1 C2 E1 E2 W1 W2 S1 S2
  obtain ⟨h1, h2, h3, h4⟩ := corner hT hp (x := (z O).2) (y := L - (z O).1) (by simp) S1 W1 S2 W2
  have ac := touch hT hp A C 3 (mem_rat (1 / 4)) (mem_rat (-1 / 2))
  have ce := touch hT hp C E 3 (mem_rat (1 / 4)) (mem_rat (-1 / 2))
  have oe := touch hT hp O E 1 (mem_rat (-1 / 2)) (mem_rat (1 / 2))
  have e := cos_sq_add_sin_sq α
  obtain ⟨hc, hs⟩ := Prod.ext_iff.1 hd
  rw [A1, A2, C1, C2] at ac
  rw [C1, C2, E1, E2] at ce
  rw [E1, E2] at oe
  simp only [dot, turn, go, dir, Prod.fst_sub, Prod.snd_sub] at ac ce oe hc hs
  push_cast at ac ce oe
  -- the angle between E and O is positive
  have eo : 0 < sin α * cos (θ O) - cos α * sin (θ O) := by
    have := pos ((hT O).2.cross (hT E).2)
    rw [E2] at this
    simp only [cross, dir] at this
    linarith
  simp only [Choice.Ok, cos_sub, sin_sub, tan_eq_sin_div_cos, sin_neg, cos_neg, hc, hs, abs_of_pos eo]
  refine ⟨hφ, h1, h2, ?_, ?_, ?_, h3, h4⟩
  · linear_combination ac + (w.l + 1 / 2) * e
  · linear_combination ce + (w.m + 1 / 2) * e
  · linear_combination oe + (2 * cos α + sin α * L + cos (2 * α) / 2 - 2 - w.l - w.m) * e
end

/-- Only the entry of `O` depends on `x`, `y`, `φ`. -/
theorem others (w : Choice) (x y φ α β L : ℝ) {j : Fin 17} (h : j ≠ 9) :
    let w' : Choice := ⟨w.l, w.m, w.t, x, y, φ⟩
    w'.centre α β L j = w.centre α β L j ∧ w'.angle α β j = w.angle α β j := by
  fin_cases j <;> first | exact absurd rfl h | simp [Choice.centre, Choice.angle]

/-- **The loose squares.** With the other sixteen squares in place, the choice is allowed. -/
theorem loose : Loose := by
  rintro a b L - z θ hp hT ⟨w, hw⟩
  obtain ⟨φ, hφ, hd⟩ := small_angle hT
  refine ⟨_, allowed hT hp hφ hd hw, fun i => ?_⟩
  rw [back_square]
  by_cases h : i = O
  · subst h
    rw [← square_dir hd]
    congr 1
    exact Prod.ext (sub_sub_cancel _ _).symm rfl
  · obtain ⟨h1, h2⟩ := others w (z O).2 (L - (z O).1) φ (2 * arctan a) (2 * arctan b) L
      fun e => h (place_bijective.1 (e.trans (by decide)))
    rw [(hw i h).1, square_dir (hw i h).2, h1, h2]
