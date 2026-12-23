import Seventeen.Bidwell.Numbers
import Seventeen.LastStep.Contacts
import Seventeen.Cells.TableBalls

/-! Five inequalities between four angles and two lengths exclude each other. They are the equations of `endpoint` in the
same order, with `≤` for `=`: (1) to (4) are `h1` to `h4` of `five`, and (5) is `Fall`. The angles are written as steps from Bidwell's: `θ + ρ` for B, `θ + σ` for F, `θ + τ` for D and `φ + γ` for G. -/
open Real Ball Sq
open Set (Icc)

namespace Vertex

/-- Inequality (5) in a box of side `S`: a way from the upper left to the lower right corner through B or D, at the
angle `x`, and through F, at the angle `f`. The way passes from the first square to F at the place `β`. -/
def Fall (S f x β : ℝ) : Prop := 3 * cos (f - x) + β * sin (f - x) ≤ sin f * (S - 2) + cos f * (S - 3)

section
variable {θ φ L X Y X' Y' ρ σ τ γ : ℝ} (ic : cos θ ∈ ends 0.768228 0.768229) (is : sin θ ∈ ends 0.640176 0.640177)
  (id : cos φ ∈ ends 0.802569 0.80257) (ie : sin φ ∈ ends (-0.596559) (-0.596558))
  (iL : L ∈ ends 4.67552 4.67554) (iX : X' ∈ ends 0.8282 0.82821) (iY : Y' ∈ ends 0.56206 0.56208)

include ic is iL in
/-- *Balance:* for every `ν` in this range there is a place `β` at which inequality (5) gives `0 < sin ρ + ν sin σ`. -/
theorem balance {j} (hj : j = B ∨ j = D) (hx : In (dir (θ + ρ)) (table j).2) (hf : In (dir (θ + σ)) (table F).2)
    (e : sin θ * (L - 2) + cos θ * (L - 3) = 3) {S : ℝ} (wide : 0 < (cos (θ + σ) + sin (θ + σ)) * (L - S))
    (h : ∀ β ∈ ends 0.15 0.36, Fall S (θ + σ) (θ + ρ) β) {ν : ℝ} (iν : ν ∈ ends 2.25 3.2) :
    0 < sin ρ + ν * sin σ := by
  obtain ⟨iC, x0⟩ : cos ρ ∈ ends 0.96 1.04 ∧ sin ρ ∈ Icc ((-0.0112 : ℚ) : ℝ) (0.1 : ℚ) := by
    obtain ⟨hc, hs⟩ := hx.diff (.mk ic is)
    rcases hj with rfl | rfl <;> exact ⟨round hc, bounds hs _ _⟩
  have iC' : cos σ ∈ ends 0.98 1.02 := round (hf.diff (.mk ic is)).1
  have f0 : sin σ ∈ Icc ((-0.0073 : ℚ) : ℝ) (0.1 : ℚ) := bounds (hf.diff (.mk ic is)).2 _ _
  have ν0 := bounds iν 2.25 3.2
  push_cast at x0 f0 ν0
  -- if `sin ρ` is large there is nothing to show
  rcases lt_or_ge 0.024 (sin ρ) with hx | hx
  · nlinarith only [hx, f0.1, ν0.1, ν0.2]
  have ix : sin ρ ∈ ends (-0.0112) 0.024 := mem_ends (by push_cast; exact ⟨x0.1, hx⟩)
  have c0 := pos (x := 1 + cos ρ) (by enclose)
  have im : sin ρ / (1 + cos ρ) ∈ ends (-0.0058) 0.0123 := mem_div ix (by enclose)
  have e' : 1 - cos ρ = sin ρ / (1 + cos ρ) * sin ρ := by field_simp; linear_combination -cos_sq_add_sin_sq ρ
  obtain ⟨β, iβ, eβ⟩ : ∃ β ∈ ends 0.15 0.36, β * (cos ρ + ν * cos σ) =
      cos θ * (L - 2) - sin θ * (L - 3) - 3 * sin ρ - ν * cos σ * (3 * (sin ρ / (1 + cos ρ))) :=
    ⟨_, mem_div (by enclose) (by enclose), div_mul_cancel₀ _ (pos (by enclose)).ne'⟩
  have b0 := pos (x := cos σ * (3 * (sin ρ / (1 + cos ρ)) + β)) (by enclose)
  have h := h β iβ
  simp only [Fall, add_sub_add_left_eq_sub, cos_add, sin_add, cos_sub, sin_sub] at h wide
  refine (mul_pos_iff_of_pos_left b0).1 ?_
  linarith only [h, wide, congrArg (cos σ * ·) e, congrArg (3 * cos σ * ·) e', congrArg (sin σ * ·) eβ]

include ic is iL iX iY in
/-- *What P and Q lose:* the more B turns, the less room P leaves on its right, and the more F turns, the less room Q
leaves above. -/
theorem loss (e1 : cos θ * (L - 2 - X') + sin θ * (L - 3) = 2 + sin θ * cos θ)
    (h1 : 2 + sin (θ + ρ) * cos (θ + ρ) ≤ cos (θ + ρ) * (L - 2 - X) + sin (θ + ρ) * (L - 3))
    (e2 : cos θ * (L - 3) + sin θ * (L - 3 - Y') = 2)
    (h2 : 2 ≤ cos (θ + σ) * (L - 3) + sin (θ + σ) * (L - 3 - Y)) :
    (∃ p ∈ ends 0.0757 0.0759, p * sin ρ ≤ cos (θ + ρ) * (X' - X)) ∧
      ∃ q ∈ ends 0.2172 0.2173, q * sin σ ≤ sin (θ + σ) * (Y' - Y) := by
  have rest := mul_nonneg (sub_nonneg.2 (cos_le_one ρ)) (show 0 ≤ 2 - sin (θ + (θ + ρ)) - sin θ * cos θ by
    linarith only [sin_le_one (θ + (θ + ρ)), sq_nonneg (sin θ - cos θ), cos_sq_add_sin_sq θ])
  simp only [sin_add, cos_add] at h1 h2 rest ⊢
  constructor
  · refine ⟨cos θ * cos θ - sin θ * sin θ - cos θ * (L - 3) + sin θ * (L - 2 - X'),
      round (by enclose), ?_⟩
    linear_combination h1 + rest + cos ρ * e1 + sin θ * cos θ * cos_sq_add_sin_sq ρ
  · refine ⟨sin θ * (L - 3) - cos θ * (L - 3 - Y'), round (by enclose), ?_⟩
    linear_combination h2 + 2 * cos_le_one σ + cos σ * e2

include ic is id ie iL iX iY in
/-- *The angle of G drops out:* add `l` times inequality (3) to (4), with the `l` for which `sin γ` cancels. The rest is
of second order, a sum of squares with positive factors. -/
theorem without_G (ht : In (dir (θ + τ)) (table D).2) (hg : In (dir (φ + γ)) (table G).2)
    (e3 : cos φ * X' - sin φ * Y' = 1) (h3 : 1 ≤ cos (φ + γ) * X - sin (φ + γ) * Y)
    (e4 : 2 + cos (θ - φ) + sin (θ - φ) = cos θ * (L - 2) + sin θ * (L - 3) - cos (θ - φ) * (sin φ * Y'))
    (h4 : 2 + cos (θ + τ - (φ + γ)) + sin (θ + τ - (φ + γ)) ≤
      cos (θ + τ) * (L - 2) + sin (θ + τ) * (L - 3) - cos (θ + τ - (φ + γ)) * (sin (φ + γ) * Y)) :
    ∃ l ∈ ends 12 12.1, ∃ w ∈ ends 0.014 0.0142, l * cos (φ + γ) * (X' - X) -
      (l + cos (θ + τ - (φ + γ))) * sin (φ + γ) * (Y' - Y) + w * sin τ ≤ 0 := by
  obtain ⟨iC, iS⟩ := ht.diff (.mk ic is)
  obtain ⟨iC', iS'⟩ := hg.diff (.mk id ie)
  have p := cos_sq_add_sin_sq γ
  have a3 : 0 ≤ sin τ * sin γ + (1 - cos τ) + (1 - cos γ) := by
    linarith only [sq_nonneg (sin τ + sin γ), cos_sq_add_sin_sq τ, p, sq_nonneg (1 - cos τ), sq_nonneg (1 - cos γ)]
  have c1 := sub_nonneg.2 (cos_le_one τ)
  have c1' := sub_nonneg.2 (cos_le_one γ)
  replace hg := hg.2
  simp only [dir, cos_add, sin_add, cos_sub, sin_sub] at *
  generalize cos θ = c, sin θ = s, cos φ = d, sin φ = e, cos τ = C, sin τ = T, cos γ = C', sin γ = T' at *
  obtain ⟨K, iK, eK⟩ : ∃ K ∈ ends 0.23465 0.23466, K = c * d + s * e := ⟨_, round (by enclose), rfl⟩
  obtain ⟨M, iM, eM⟩ : ∃ M ∈ ends 0.97207 0.97209, M = s * d - c * e := ⟨_, round (by enclose), rfl⟩
  obtain ⟨l, il, el⟩ : ∃ l ∈ ends 12 12.1, l * (-(e * X') - d * Y') = M - K + M * (e * Y') + K * (d * Y') :=
    ⟨_, mem_div (by enclose) (by enclose), div_mul_cancel₀ _ (pos (by enclose)).ne'⟩
  obtain ⟨u, iu, eu⟩ : ∃ u ∈ ends 0.1 1, u = K + M + K * ((e * C' + d * T') * Y') - M * (d * Y') * C' :=
    ⟨_, round (by enclose), rfl⟩
  have a1 := pos (x := 2 + K * (e * Y') - (M - K + M * (e * Y')) * T' - K * ((e * C' + d * T') * Y') - u) (by enclose)
  have a2 := pos (x := l + (M - K + M * (e * Y')) * T - K * (e * Y') - (K + M) * C - K * ((e * C' + d * T') * Y') * C +
    M * (e * Y') * (T * C' - C * T') + M * (d * Y') * C * (1 + C') - u) (by enclose)
  have second := add_nonneg (add_nonneg (mul_nonneg c1 a1.le) (mul_nonneg c1' a2.le)) (mul_nonneg (pos iu).le a3)
  refine ⟨l, il, s * (L - 2) - c * (L - 3) - M + K - M * (e * Y'), round (by enclose), ?_⟩
  have l0 := (pos il).le
  subst eK eM eu
  linear_combination l * h3 + h4 + second - C * e4 + l * C' * e3 + T' * el - (s * d - c * e) * (d * Y') * C * p
end

/-- **The vertex.** The five inequalities between the angles `r`, `f`, `t`, `g` of B, F, D and G exclude each other. -/
theorem five {a b L S r f t g X Y : ℝ} (h : Bidwell a b L) (hS : S < L) (hr : In (dir r) (table B).2)
    (hf : In (dir f) (table F).2) (ht : In (dir t) (table D).2) (hg : In (dir g) (table G).2)
    (h1 : 2 + sin r * cos r ≤ cos r * (S - 2 - X) + sin r * (S - 3))
    (h2 : 2 ≤ cos f * (S - 3) + sin f * (S - 3 - Y)) (h3 : 1 ≤ cos g * X - sin g * Y)
    (h4 : 2 + cos (t - g) + sin (t - g) ≤ cos t * (S - 2) + sin t * (S - 3) - cos (t - g) * (sin g * Y))
    (hB : ∀ β ∈ ends 0.15 0.36, Fall S f r β) (hD : ∀ β ∈ ends 0.15 0.36, Fall S f t β) : False := by
  obtain ⟨θ, φ, X', Y', ⟨ic, is⟩, ⟨id, ie⟩, iL, iX, iY, e1, e2, e3, e4, e5⟩ := endpoint h
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = θ + ρ := ⟨r - θ, by ring⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, f = θ + σ := ⟨f - θ, by ring⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, t = θ + τ := ⟨t - θ, by ring⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, g = φ + γ := ⟨g - φ, by ring⟩
  have ⟨rc, rs⟩ := hr
  have ⟨fc, fs⟩ := hf
  have ⟨tc, ts⟩ := ht
  have ⟨gc, gs⟩ := hg
  simp only [dir] at ic is id ie rc rs fc fs tc ts gc gs
  -- a larger box only helps
  have wB := mul_pos (pos (mem_add rc rs)) (sub_pos.2 hS)
  have wF := mul_pos (pos (mem_add fc fs)) (sub_pos.2 hS)
  have wD := mul_pos (pos (mem_add tc ts)) (sub_pos.2 hS)
  have r0 {ν : ℝ} := balance (ν := ν) ic is iL (.inl rfl) hr hf e5 wF hB
  have t0 {ν : ℝ} := balance (ν := ν) ic is iL (.inr rfl) ht hf e5 wF hD
  obtain ⟨⟨p, ip, x1⟩, q, iq, y1⟩ := loss (ρ := ρ) (σ := σ) (X := X) (Y := Y) ic is iL iX iY
    e1 (by linarith only [h1, wB]) e2 (by linarith only [h2, wF])
  obtain ⟨l, il, w, iw, key⟩ := without_G ic is id ie iL iX iY ht hg e3 h3 e4 (by linarith only [h4, wD])
  rw [cos_sub (θ + τ)] at key
  generalize cos (θ + ρ) = c, sin (θ + σ) = s, cos (θ + τ) = c', sin (θ + τ) = s', cos (φ + γ) = d, sin (φ + γ) = e at *
  -- the sum, with the `ν` for which its terms are in balance
  obtain ⟨ν, iν, eν⟩ : ∃ ν ∈ ends 2.25 3.2,
      ν * (s * (l * d) * p + c * s * w) = c * ((l + (c' * d + s' * e)) * -e) * q :=
    ⟨_, mem_div (by enclose) (by enclose), div_mul_cancel₀ _ (pos (by enclose)).ne'⟩
  have o₁ := pos (x := s * (l * d)) (by enclose)
  have o₂ := pos (x := c * ((l + (c' * d + s' * e)) * -e)) (by enclose)
  have o₃ := pos (x := c * s) (by enclose)
  linarith only [mul_pos (mul_pos o₁ (pos ip)) (r0 iν), mul_pos (mul_pos o₃ (pos iw)) (t0 iν), congrArg (sin σ * ·) eν,
    mul_le_mul_of_nonneg_left x1 o₁.le, mul_le_mul_of_nonneg_left y1 o₂.le, mul_nonpos_of_nonneg_of_nonpos o₃.le key]

end Vertex
