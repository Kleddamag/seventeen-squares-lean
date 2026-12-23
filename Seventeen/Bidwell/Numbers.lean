import Seventeen.Geometry.Ball

/-! The numbers in Bidwell's packing: how large they are, and the five equations between them that make it rigid. -/
open Real Ball

/-- The angles `θ`, `φ` of the turned squares, the side `L` and two gaps `X`, `Y`. -/
theorem endpoint {a b L : ℝ} (h : Bidwell a b L) : ∃ θ φ X Y : ℝ,
    In (dir θ) (ends 0.768228 0.768229, ends 0.640176 0.640177) ∧
    In (dir φ) (ends 0.802569 0.80257, ends (-0.596559) (-0.596558)) ∧
    L ∈ ends 4.67552 4.67554 ∧ X ∈ ends 0.8282 0.82821 ∧ Y ∈ ends 0.56206 0.56208 ∧
    cos θ * (L - 2 - X) + sin θ * (L - 3) = 2 + sin θ * cos θ ∧
    cos θ * (L - 3) + sin θ * (L - 3 - Y) = 2 ∧
    cos φ * X - sin φ * Y = 1 ∧
    2 + cos (θ - φ) + sin (θ - φ) = cos θ * (L - 2) + sin θ * (L - 3) - cos (θ - φ) * (sin φ * Y) ∧
    sin θ * (L - 2) + cos θ * (L - 3) = 3 := by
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
  refine ⟨θ, -φ, (1 - sin θ) * (1 + cos θ) / cos θ, (1 - sin θ) / sin θ, ⟨hc, hs⟩, ?_⟩
  rw [dir, cos_neg, sin_neg, sub_neg_eq_add, cos_add, sin_add]
  refine ⟨⟨hd, he⟩, hL ▸ mem_div (by enclose) (by enclose), mem_div (by enclose) (by enclose),
    mem_div (by enclose) (by enclose), ?_, ?_, by linarith, ?_, h5⟩
  · field_simp; linear_combination h5
  · field_simp; linear_combination h5
  · linear_combination -h2 - h5 - (cos θ * cos φ - sin θ * sin φ) * h1
