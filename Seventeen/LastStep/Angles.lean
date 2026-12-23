import Seventeen.Bidwell.Numbers
import Seventeen.LastStep.Contacts
import Seventeen.Cells.TableBalls

/-! Five inequalities between four angles and two lengths hold in a box of side `S ≤ L` only at Bidwell's packing. They are the
equations of `Endpoint` in the same order, with `≤` for `=`: (1) to (4) are `h1` to `h4` of `Chains`, and (5) is `Fall`. The angles
are written as steps from Bidwell's: `θ + ρ` for B, `θ + σ` for F, `θ + τ` for D and `φ + γ` for G. -/
open Real Ball Sq
open Set (Icc)

namespace Vertex

/-- Inequality (5) in a box of side `S`: a way from the upper left to the lower right corner through B or D, at the
angle `x`, and through F, at the angle `f`. The way passes from the first square to F at the place `β`. -/
def Fall (S f x β : ℝ) : Prop := 3 * cos (f - x) + β * sin (f - x) ≤ sin f * (S - 2) + cos f * (S - 3)

/-- The five inequalities in a box of side `S`, with the angles `r`, `f`, `t`, `g` of B, F, D and G and the gaps `X`, `Y` at P and Q. -/
structure Chains (S r f t g X Y : ℝ) : Prop where
  h1 : 2 + sin r * cos r ≤ cos r * (S - 2 - X) + sin r * (S - 3)
  h2 : 2 ≤ cos f * (S - 3) + sin f * (S - 3 - Y)
  h3 : 1 ≤ cos g * X - sin g * Y
  h4 : 2 + cos (t - g) + sin (t - g) ≤ cos t * (S - 2) + sin t * (S - 3) - cos (t - g) * (sin g * Y)
  hB : ∀ β ∈ ends 0.15 0.36, Fall S f r β
  hD : ∀ β ∈ ends 0.15 0.36, Fall S f t β

variable {θ φ L X Y X' Y' ρ σ τ γ : ℝ} (n : Endpoint (cos θ) (sin θ) (cos φ) (sin φ) X' Y' L)
include n

/-- *Balance:* for every `ν` in this range there is a place `β` at which inequality (5) gives `0 ≤ sin ρ + ν sin σ`, and `0 <` in a
smaller box. -/
theorem balance {j} (hj : j = B ∨ j = D) (hx : In (dir (θ + ρ)) (table j).2) (hf : In (dir (θ + σ)) (table F).2)
    {S : ℝ} (hS : S ≤ L) (h : ∀ β ∈ ends 0.15 0.36, Fall S (θ + σ) (θ + ρ) β) {ν : ℝ} (iν : ν ∈ ends 2.25 3.2) :
    Sharp 0 (sin ρ + ν * sin σ) (S = L) := by
  have ⟨ic, is, _, _, _, _, iL, _, _, _, _, e⟩ := n
  obtain ⟨iC, x0⟩ : cos ρ ∈ ends 0.96 1.04 ∧ sin ρ ∈ Icc ((-0.0112 : ℚ) : ℝ) (0.1 : ℚ) := by
    obtain ⟨hc, hs⟩ := hx.diff (.mk ic is)
    rcases hj with rfl | rfl <;> exact ⟨round hc, bounds hs _ _⟩
  have iC' : cos σ ∈ ends 0.98 1.02 := round (hf.diff (.mk ic is)).1
  have f0 : sin σ ∈ Icc ((-0.0073 : ℚ) : ℝ) (0.1 : ℚ) := bounds (hf.diff (.mk ic is)).2 _ _
  have ν0 := bounds iν 2.25 3.2
  push_cast at x0 f0 ν0
  -- if `sin ρ` is large there is nothing to show
  rcases lt_or_ge 0.024 (sin ρ) with hx | hx
  · have o : 0 < sin ρ + ν * sin σ := by nlinarith only [hx, f0.1, ν0.1, ν0.2]
    exact ⟨o.le, fun h => absurd h o.not_ge⟩
  have ix : sin ρ ∈ ends (-0.0112) 0.024 := mem_ends (by push_cast; exact ⟨x0.1, hx⟩)
  have c0 := pos (x := 1 + cos ρ) (by enclose)
  have im : sin ρ / (1 + cos ρ) ∈ ends (-0.0058) 0.0123 := mem_div ix (by enclose)
  have e' : 1 - cos ρ = sin ρ / (1 + cos ρ) * sin ρ := by field_simp; linear_combination -cos_sq_add_sin_sq ρ
  obtain ⟨β, iβ, eβ⟩ : ∃ β ∈ ends 0.15 0.36, β * (cos ρ + ν * cos σ) =
      cos θ * (L - 2) - sin θ * (L - 3) - 3 * sin ρ - ν * cos σ * (3 * (sin ρ / (1 + cos ρ))) :=
    ⟨_, mem_div (by enclose) (by enclose), div_mul_cancel₀ _ (pos (by enclose)).ne'⟩
  have b0 := pos (x := cos σ * (3 * (sin ρ / (1 + cos ρ)) + β)) (by enclose)
  have w0 := pos (mem_add hf.1 hf.2)
  have h := h β iβ
  have key : (cos (θ + σ) + sin (θ + σ)) * (L - S) ≤ cos σ * (3 * (sin ρ / (1 + cos ρ)) + β) * (sin ρ + ν * sin σ) := by
    simp only [Fall, add_sub_add_left_eq_sub, cos_add, sin_add, cos_sub, sin_sub] at h ⊢
    linarith only [h, congrArg (cos σ * ·) e, congrArg (3 * cos σ * ·) e', congrArg (sin σ * ·) eβ]
  exact ⟨(mul_nonneg_iff_of_pos_left b0).1 ((mul_nonneg w0.le (sub_nonneg.2 hS)).trans key), fun h =>
    (sub_eq_zero.1 (eq_zero_of w0 (sub_nonneg.2 hS) (key.trans (mul_nonpos_of_nonneg_of_nonpos b0.le h)))).symm⟩

/-- *What P and Q lose:* the more B turns, the less room P leaves on its right, and the more F turns, the less room Q
leaves above. -/
theorem loss (h1 : 2 + sin (θ + ρ) * cos (θ + ρ) ≤ cos (θ + ρ) * (L - 2 - X) + sin (θ + ρ) * (L - 3))
    (h2 : 2 ≤ cos (θ + σ) * (L - 3) + sin (θ + σ) * (L - 3 - Y)) :
    (∃ p ∈ ends 0.0757 0.0759, p * sin ρ ≤ cos (θ + ρ) * (X' - X)) ∧
      ∃ q ∈ ends 0.2172 0.2173, q * sin σ ≤ sin (θ + σ) * (Y' - Y) := by
  have ⟨ic, is, _, _, iX, iY, iL, e1, e2, _, _, _⟩ := n
  have rest := mul_nonneg (sub_nonneg.2 (cos_le_one ρ)) (show 0 ≤ 2 - sin (θ + (θ + ρ)) - sin θ * cos θ by
    linarith only [sin_le_one (θ + (θ + ρ)), sq_nonneg (sin θ - cos θ), cos_sq_add_sin_sq θ])
  simp only [sin_add, cos_add] at h1 h2 rest ⊢
  constructor
  · refine ⟨cos θ * cos θ - sin θ * sin θ - cos θ * (L - 3) + sin θ * (L - 2 - X'),
      round (by enclose), ?_⟩
    linear_combination h1 + rest + cos ρ * e1 + sin θ * cos θ * cos_sq_add_sin_sq ρ
  · refine ⟨sin θ * (L - 3) - cos θ * (L - 3 - Y'), round (by enclose), ?_⟩
    linear_combination h2 + 2 * cos_le_one σ + cos σ * e2

/-- *The angle of G drops out:* add `l` times inequality (3) to (4), with the `l` for which `sin γ` cancels. The rest is
of second order, a sum of squares with positive factors, and vanishes only if G does not turn. -/
theorem without_G (ht : In (dir (θ + τ)) (table D).2) (hg : In (dir (φ + γ)) (table G).2)
    (h3 : 1 ≤ cos (φ + γ) * X - sin (φ + γ) * Y)
    (h4 : 2 + cos (θ + τ - (φ + γ)) + sin (θ + τ - (φ + γ)) ≤
      cos (θ + τ) * (L - 2) + sin (θ + τ) * (L - 3) - cos (θ + τ - (φ + γ)) * (sin (φ + γ) * Y)) :
    ∃ l ∈ ends 12 12.1, ∃ w ∈ ends 0.014 0.0142, Sharp 0 ((l + cos (θ + τ - (φ + γ))) * sin (φ + γ) * (Y' - Y) -
      l * cos (φ + γ) * (X' - X) - w * sin τ) (sin γ = 0) := by
  have ⟨ic, is, id, ie, iX, iY, iL, _, _, e3, e4, _⟩ := n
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
  refine ⟨l, il, s * (L - 2) - c * (L - 3) - M + K - M * (e * Y'), round (by enclose), ?_⟩
  have l0 := (pos il).le
  subst eK eM eu
  refine .of a2 c1' (by
    linear_combination l * h3 + h4 + mul_nonneg c1 a1.le + mul_nonneg (pos iu).le a3 - C * e4 + l * C' * e3 + T' * el -
      (s * d - c * e) * (d * Y') * C * p) fun h => pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination p + (1 + C') * h)

/-- **The vertex.** In a box of side `S ≤ L` the five inequalities hold only for `S = L` and Bidwell's angles and gaps. -/
theorem five {S r f t g : ℝ} (hS : S ≤ L) (hr : In (dir r) (table B).2) (hf : In (dir f) (table F).2) (ht : In (dir t) (table D).2)
    (hg : In (dir g) (table G).2) (h : Chains S r f t g X Y) :
    S = L ∧ (dir r = dir θ ∧ dir f = dir θ ∧ dir t = dir θ ∧ dir g = dir φ) ∧ X = X' ∧ Y = Y' := by
  have ⟨ic, is, id, ie, _, _, _, _, _, _, _, _⟩ := n
  obtain ⟨h1, h2, h3, h4, hB, hD⟩ := h
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = θ + ρ := ⟨r - θ, by ring⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, f = θ + σ := ⟨f - θ, by ring⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, t = θ + τ := ⟨t - θ, by ring⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, g = φ + γ := ⟨g - φ, by ring⟩
  have ⟨rc, rs⟩ := hr
  have ⟨fc, fs⟩ := hf
  have ⟨tc, ts⟩ := ht
  have ⟨gc, gs⟩ := hg
  simp only [dir] at rc rs fc fs tc ts gc gs
  -- a larger box only helps
  have wB := mul_nonneg (pos (mem_add rc rs)).le (sub_nonneg.2 hS)
  have wF := mul_nonneg (pos (mem_add fc fs)).le (sub_nonneg.2 hS)
  have wD := mul_nonneg (pos (mem_add tc ts)).le (sub_nonneg.2 hS)
  have r0 {ν : ℝ} := balance (ν := ν) n (.inl rfl) hr hf hS hB
  have t0 {ν : ℝ} := balance (ν := ν) n (.inr rfl) ht hf hS hD
  obtain ⟨⟨p, ip, x1⟩, q, iq, y1⟩ := loss (X := X) (Y := Y) n (by linarith only [h1, wB]) (by linarith only [h2, wF])
  obtain ⟨l, il, w, iw, key⟩ := without_G n ht hg h3 (by linarith only [h4, wD])
  have ck : cos (θ + τ - (φ + γ)) ∈ ends 0.05 0.3 := cos_sub (θ + τ) _ ▸ round (by enclose)
  have o₁ := pos (x := l * cos (φ + γ)) (by enclose)
  have o₂ := pos (x := (l + cos (θ + τ - (φ + γ))) * -sin (φ + γ)) (by enclose)
  have o₃ := mul_pos (pos rc) (pos fs)
  have o₄ := mul_pos (mul_pos (pos fs) o₁) (pos ip)
  have o₅ := mul_pos o₃ (pos iw)
  -- the sum, with the `ν` for which its terms are in balance; no term is negative, so all vanish
  obtain ⟨ν, iν, eν⟩ : ∃ ν ∈ ends 2.26 3.19, ν * (sin (θ + σ) * (l * cos (φ + γ)) * p + cos (θ + ρ) * sin (θ + σ) * w) =
      cos (θ + ρ) * ((l + cos (θ + τ - (φ + γ))) * -sin (φ + γ)) * q :=
    ⟨_, mem_div (by enclose) (by enclose), div_mul_cancel₀ _ (pos (by enclose)).ne'⟩
  have jν := round iν (a := 2.25) (b := 3.2)
  have a := mul_nonneg o₄.le (r0 jν).le
  have b := mul_nonneg o₅.le (t0 jν).le
  have c := mul_nonneg o₃.le key.le
  have d₁ := congrArg (sin σ * ·) eν
  have d₂ := mul_le_mul_of_nonneg_left x1 (mul_pos (pos fs) o₁).le
  have d₃ := mul_le_mul_of_nonneg_left y1 (mul_pos (pos rc) o₂).le
  have u0 := eq_zero_of o₄ (r0 jν).le (by linarith only [b, c, d₁, d₂, d₃])
  have v0 := eq_zero_of o₅ (t0 jν).le (by linarith only [a, c, d₁, d₂, d₃])
  have k0 := eq_zero_of o₃ key.le (by linarith only [a, b, d₁, d₂, d₃])
  -- a smaller and a larger `ν` give the signs of `sin σ`
  have iν := bounds iν 2.26 3.19
  push_cast at iν
  have sσ : sin σ = 0 := by
    nlinarith only [u0, (r0 (ν := 2.25) (mem_ends (by norm_num))).le, (r0 (ν := 3.2) (mem_ends (by norm_num))).le, iν.1, iν.2]
  have sρ : sin ρ = 0 := by linear_combination u0 - ν * sσ
  have sτ : sin τ = 0 := by linear_combination v0 - ν * sσ
  rw [sρ, mul_zero] at x1
  rw [sσ, mul_zero] at y1
  have w0 := congrArg (w * ·) sτ
  have x0 := (mul_nonneg_iff_of_pos_left (pos rc)).1 x1
  have y0 := (mul_nonneg_iff_of_pos_left (pos fs)).1 y1
  exact ⟨(r0 jν).eq u0.le, ⟨dir_add sρ (pos (hr.diff (.mk ic is)).1), dir_add sσ (pos (hf.diff (.mk ic is)).1),
    dir_add sτ (pos (ht.diff (.mk ic is)).1), dir_add (key.eq k0.le) (pos (hg.diff (.mk id ie)).1)⟩,
    (sub_eq_zero.1 (eq_zero_of o₁ x0 (by linarith only [k0, w0, mul_nonneg o₂.le y0]))).symm,
    (sub_eq_zero.1 (eq_zero_of o₂ y0 (by linarith only [k0, w0, mul_nonneg o₁.le x0]))).symm⟩

end Vertex
