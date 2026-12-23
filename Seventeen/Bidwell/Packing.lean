import Seventeen.Bidwell.Family

/-! Bidwell's packing exists: it is the simplest member of the family in `Bidwell/Family.lean`, and the numbers exist. -/
open Real Ball
open Set (Icc)

namespace Upper

/-- One packing is enough: nothing is moved or turned. -/
theorem packs {a b L : ℝ} (h : Bidwell a b L) : Packs 17 L := by
  refine ⟨_, _, family h ⟨0, 0, 0, 1 / 2, 3 / 2, 0⟩ ?_⟩
  obtain ⟨hc, hs, -, -, -, -, hL, -⟩ := endpoint h
  generalize 2 * arctan a = θ at *
  have K : 0 < 2 * cos θ + sin θ * L + (cos θ * cos θ - sin θ * sin θ) * 0.5 - 2.5 - (cos θ + 2 * sin θ) := pos (by enclose)
  norm_num [Choice.Ok, abs_of_pos (pos hs), cos_two_mul', pi_pos.le]
  exact ⟨by positivity, by linarith⟩

/-! ### The numbers exist -/

/-- The two equations of `Bidwell` without denominators. -/
def first (a b : ℝ) : ℝ := b * (1 - a) * (1 - a) * (1 + a) * (1 + a * a) + 2 * a * (1 - a) * (1 - b * b)
  - a * (1 + a) * (1 + a * a) * (1 + b * b)
def second (a b : ℝ) : ℝ := (1 - a) * (1 + a) * (1 + a * a) * (1 + b * b) * (1 + b * b)
  - (a * (1 - b * b) + b * (1 - a * a)) * (1 + a * a) * (1 + a) * (1 + b * b)
  - (1 - b * b) * (1 - a) * ((1 - a * a) * (1 - b * b) - 4 * a * b)

/-- A curve `K` over an interval `I` that meets every vertical line once is connected, so a continuous `q` that changes
its sign on `K` has a zero there. -/
theorem zero_on_curve {K : Set (ℝ × ℝ)} {I : Set ℝ} (hK : IsCompact K) (hI : IsPreconnected I) (over : ∀ x ∈ K, x.1 ∈ I)
    (onto : I ⊆ Prod.fst '' K) (inj : K.InjOn Prod.fst) {q : ℝ × ℝ → ℝ} (hq : Continuous q) {x y : ℝ × ℝ} (hx : x ∈ K)
    (hy : y ∈ K) (h : 0 ∈ Icc (q x) (q y)) : ∃ x ∈ K, q x = 0 := by
  have := isCompact_iff_compactSpace.1 hK
  have c := hI.preimage_of_isClosedMap (f := fun x : K => x.1.1) (fun x y e => Subtype.ext (inj x.2 y.2 e))
    (Continuous.isClosedMap (by fun_prop)) fun a h => have ⟨x, hx, e⟩ := onto h; ⟨⟨x, hx⟩, e⟩
  obtain ⟨z, -, e⟩ := c.intermediate_value (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (over x hx) (over y hy)
    (hq.comp continuous_subtype_val).continuousOn h
  exact ⟨z, z.2, e⟩

/-- The numbers exist: `first a b = 0` is such a curve, and `second` changes its sign on it. Ball arithmetic gives all
signs. -/
theorem exists_bidwell : ∃ a b L, Bidwell a b L := by
  have cross {a : ℝ} {l r : ℚ} (h : l ≤ r) (hl : 0 < first a l) (hr : 0 < -first a r) :
      ∃ b ∈ Icc (l : ℝ) r, first a b = 0 :=
    intermediate_value_Icc' (by exact_mod_cast h) (by unfold first; fun_prop) ⟨by linarith, hl.le⟩
  -- the points of the curve at both ends
  obtain ⟨b₀, h₀, e₀⟩ := cross (a := (0.3620438933143 : ℚ)) (l := 0.33094867472392) (r := 0.33094867472393)
    (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
  obtain ⟨b₁, h₁, e₁⟩ := cross (a := (0.3620438933144 : ℚ)) (l := 0.33094867471884) (r := 0.33094867471885)
    (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
  have := mem_ends h₀
  have := mem_ends h₁
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, h1⟩, h2⟩ := zero_on_curve (q := fun x => second x.1 x.2) (x := (_, b₁)) (y := (_, b₀))
    (K := Icc ((0.3620438933143 : ℚ) : ℝ) (0.3620438933144 : ℚ) ×ˢ
      Icc ((0.3309486747 : ℚ) : ℝ) (0.3309486748 : ℚ) ∩ {x | first x.1 x.2 = 0})
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (by unfold first; fun_prop) continuous_const))
    isPreconnected_Icc (fun x h => h.1.1)
    (fun a h => have := mem_ends h
      have ⟨b, hb, e⟩ := cross (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
      ⟨(a, b), ⟨⟨h, hb⟩, e⟩, rfl⟩)
    (by
      rintro ⟨a, b⟩ ⟨⟨h, hb⟩, e⟩ ⟨_, b'⟩ ⟨⟨-, hb'⟩, e'⟩ rfl
      have := mem_ends h; have := mem_ends hb; have := mem_ends hb'
      have e : (b - b') * ((b + b') * (2 * a * (1 - a) + a * (1 + a) * (1 + a * a))
          - (1 - a) * (1 - a) * (1 + a) * (1 + a * a)) = 0 := by
        simp only [Set.mem_ofPred_eq, first] at e e'; linear_combination e' - e
      rw [sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (pos (by enclose)).ne')])
    (by unfold second; fun_prop) ⟨⟨by norm_num, by norm_num at h₁ ⊢; constructor <;> linarith⟩, e₁⟩
    ⟨⟨by norm_num, by norm_num at h₀ ⊢; constructor <;> linarith⟩, e₀⟩
    ⟨(neg_pos.1 (pos (by unfold second; enclose))).le, (pos (by unfold second; enclose)).le⟩
  norm_num at ha hb
  have a0 : 0 < a := by linarith [ha.1]
  have a1 : 0 < 1 - a := by linarith [ha.2]
  have a2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  refine ⟨a, b, _, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, ?_, rfl⟩
  · rw [← sub_eq_zero, ← zero_div (a * (1 + a) * (1 + a ^ 2) * (1 + b ^ 2)), ← h1]
    simp only [first]; field_simp; ring
  · rw [← sub_eq_zero, ← zero_div ((1 + a ^ 2) ^ 2 * (1 + a) * (1 + b ^ 2) ^ 2 / 2), ← h2]
    simp only [second]; field_simp; ring
end Upper

/-- Bidwell's packing exists. -/
theorem upper : ∃ a b L, Bidwell a b L ∧ Packs 17 L :=
  let ⟨a, b, L, h⟩ := Upper.exists_bidwell
  ⟨a, b, L, h, Upper.packs h⟩
