import Seventeen.Geometry.Ball

/-! The numbers in Bidwell's packing: how large they are, and the five equations between them that make it rigid. -/
open Real Ball

/-- What is known about the directions `(c, s)` and `(d, e)` of the turned squares, two gaps `X`, `Y` and the side `L`. -/
structure Endpoint (c s d e X Y L : ℝ) : Prop where
  ic : c ∈ ends 0.768228 0.768229
  is : s ∈ ends 0.640176 0.640177
  id : d ∈ ends 0.802569 0.80257
  ie : e ∈ ends (-0.596559) (-0.596558)
  iX : X ∈ ends 0.8282 0.82821
  iY : Y ∈ ends 0.56206 0.56208
  iL : L ∈ ends 4.67552 4.67554
  e1 : c * (L - 2 - X) + s * (L - 3) = 2 + s * c
  e2 : c * (L - 3) + s * (L - 3 - Y) = 2
  e3 : d * X - e * Y = 1
  e4 : 2 + (c * d + s * e) + (s * d - c * e) = c * (L - 2) + s * (L - 3) - (c * d + s * e) * (e * Y)
  e5 : s * (L - 2) + c * (L - 3) = 3

theorem endpoint {a b L : ℝ} (h : Bidwell a b L) : let c := cos (2 * arctan a); let s := sin (2 * arctan a)
    Endpoint c s (cos (-(2 * arctan b))) (sin (-(2 * arctan b))) ((1 - s) * (1 + c) / c) ((1 - s) / s) L := by
  obtain ⟨ia, ib, h1, h2, h3⟩ := h
  have hθ := mem_dirT (a := 0.3620438933) (b := 0.3620438934) (by push_cast; exact ia) (by norm_num)
  have hφ := mem_dirT (a := 0.3309486747) (b := 0.3309486748) (by push_cast; exact ib) (by norm_num)
  have h5 : sin (2 * arctan a) * (L - 2) + cos (2 * arctan a) * (L - 3) = 3 := by
    have hD : 1 + 2 * a - a ^ 2 ≠ 0 := by nlinarith [ia.1, ia.2]
    rw [(sin_cos_half a).1, (sin_cos_half a).2, h3]; field_simp; ring
  simp only [← (sin_cos_half _).1, ← (sin_cos_half _).2] at h1 h2
  generalize 2 * arctan a = θ at *
  generalize 2 * arctan b = φ at *
  have hc : cos θ ∈ ends 0.768228 0.768229 := round hθ.1
  have hs : sin θ ∈ ends 0.640176 0.640177 := round hθ.2
  have hd : cos φ ∈ ends 0.802569 0.80257 := round hφ.1
  have he : -sin φ ∈ ends (-0.596559) (-0.596558) := round (mem_neg hφ.2)
  have c0 := (pos hc).ne'
  have s0 := (pos hs).ne'
  have hL : L = (3 + 2 * sin θ + 3 * cos θ) / (sin θ + cos θ) := by
    rw [eq_div_iff (pos (mem_add hs hc)).ne']; linarith
  rw [cos_neg, sin_neg]
  refine ⟨hc, hs, hd, he, mem_div (by enclose) (by enclose), mem_div (by enclose) (by enclose),
    hL ▸ mem_div (by enclose) (by enclose), ?_, ?_, by linarith, ?_, h5⟩
  · field_simp; linear_combination h5
  · field_simp; linear_combination h5
  · linear_combination -h2 - h5 - (cos θ * cos φ - sin θ * sin φ) * h1
