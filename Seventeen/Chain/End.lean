import Seventeen.Checker.Sound
import Seventeen.Chain.After
import Seventeen.Cells.TableBalls

/-! The end of the chain: what is in the last places is in the table of the last step. The checker knows a square by its angle between 0
and 90 degrees, so that an angle below 0 stands there a quarter turn later. -/
open Real Set Ball

/-- If the direction of `θ` lies between those of `half a` and `half a'`, then `t = tan (θ / 2)` lies between `a / 32768` and
`a' / 32768`, because the cross product is a positive multiple of `32768 t - a`. -/
theorem half_between {a a' : ℤ} {θ : ℝ} (ha : |a| < 32768 ∧ |a'| < 32768) (hθ : |θ| ≤ π / 2)
    (h : 0 ≤ cross (re (half a)) (dir θ)) (h' : cross (re (half a')) (dir θ) ≤ 0) :
    In (dir θ) (dirT (a / 32768) (a' / 32768)) := by
  have hθ := abs_le.1 hθ
  have c0 := cos_nonneg_of_mem_Icc hθ
  obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * arctan t := ⟨tan (θ / 2), by rw [arctan_tan] <;> linarith [pi_pos]⟩
  obtain ⟨hs, hc⟩ := sin_cos_half t
  have t0 : 0 < 1 + t ^ 2 := by positivity
  have t1 : |t| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by rw [hc, le_div_iff₀ t0] at c0; linarith)
  have key {x : ℤ} (hx : |x| < 32768) : 0 < 2 * (32768 + x * t) / (1 + t ^ 2) ∧
      cross (re (half x)) (dir (2 * arctan t)) = (32768 * t - x) * (2 * (32768 + x * t) / (1 + t ^ 2)) := by
    have : |x * t| < 32768 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) t1).trans_lt (by exact_mod_cast hx)
    refine ⟨div_pos (by linarith [(abs_lt.1 this).1]) t0, ?_⟩
    simp only [cross, re, half, dir, hs, hc]; push_cast; field_simp; ring
  obtain ⟨p, e⟩ := key ha.1
  obtain ⟨p', e'⟩ := key ha.2
  have l := nonneg_of_mul_nonneg_left (e ▸ h) p
  have l' := nonpos_of_mul_nonpos_left (e' ▸ h') p'
  refine mem_dirT (by push_cast; constructor <;> linarith) ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by linarith [(abs_lt.1 ha.1).1] : -1 * 32768 ≤ a)
  · rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by linarith [(abs_lt.1 ha.2).2] : a' ≤ 1 * 32768)

/-- A square in its last place is in the table. -/
theorem in_table {i : Fin 17} {x : ℝ × ℝ} {θ : ℝ} (h : (lastPlace i).Has x θ) :
    ∃ φ, (∀ z, square z θ = square z φ) ∧ In x (middle i).1 ∧ In (dir φ) (middle i).2 := by
  obtain ⟨h1, w, hw, φ, e, hφ, ht⟩ := h
  have ok := (by decide +kernel : ∀ i, let (x, x', y, y', a, a') := rows i; x ≤ x' ∧ y ≤ y' ∧
    |a| < 32768 ∧ |a'| < 32768) i
  unfold middle; unfold lastPlace at h1 hw
  generalize rows i = b at *
  obtain ⟨x₀, x', y, y', a, a'⟩ := b
  obtain ⟨hx, hy, ha⟩ := ok
  dsimp only at *
  replace h1 := (hull_rect (by simpa using hx) (by simpa using hy)).1 h1
  simp only [scale] at h1
  have hx : In x (ends (x₀ / 500000) (x' / 500000), ends (y / 500000) (y' / 500000)) := by
    refine ⟨mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  obtain ⟨hw, b⟩ := List.mem_filter.1 hw
  obtain ⟨p, p', -⟩ := before_iff.1 b
  have h2 := (tilt_le p (quadrant hφ).2.2).1 ht.1
  have h3 := (tilt_le (quadrant hφ).2.2 p').1 ht.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨φ, e, hx, half_between ha (abs_le.2 ⟨by linarith [hφ.1, pi_pos], hφ.2⟩) h2 (by simp only [cross] at *; linarith)⟩
  · refine ⟨φ - π / 2, fun z => (e z).trans (congrFun (square_periodic.sub_eq φ) z).symm, hx,
      half_between ha (abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2, pi_pos]⟩) ?_ ?_⟩ <;>
      simp only [quarter, cross, re, dir, cos_sub_pi_div_two, sin_sub_pi_div_two] at * <;> push_cast at * <;> linarith
