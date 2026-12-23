import Seventeen.Best.Parts
import Seventeen.LastStep.NoSmaller

/-! In a best packing in the table every contact in `LastStep/NoSmaller.lean` is tight, so each of them says where its squares are. -/
open Real Ball Sq Vertex

/-- The frame of `AllBest` for a turned square, read along its normals. -/
theorem frame {α u v L : ℝ} {p : ℝ × ℝ} (h1 : cos α * p.1 + sin α * p.2 = cos α * L - v)
    (h2 : sin α * p.1 - cos α * p.2 = sin α * L - u) :
    p = back L (u * cos α - v * sin α, u * sin α + v * cos α) := by
  have e := cos_sq_add_sin_sq α
  exact Prod.ext (by simp only [back]; linear_combination cos α * h1 + sin α * h2 - (p.1 - L) * e)
    (by simp only [back]; linear_combination sin α * h1 - cos α * h2 - p.2 * e)

/-- **Rigidity.** -/
theorem rigid : Rigid := by
  intro a b L h z θ hp hT
  have n := endpoint h
  generalize 2 * arctan a = α, 2 * arctan b = β at n ⊢
  have iS : L ∈ ends 4.6755 4.6756 := round n.iL
  obtain ⟨-, ⟨dB, dF, dD, dG⟩, hX, hY⟩ := five n le_rfl (hT B).2 (hT F).2 (hT D).2 (hT G).2 (chains hT hp iS)
  obtain ⟨⟨hC, hE, hB, hF, hG⟩, pB, pG, qG, qF⟩ := walls hT hp
  have ab := rise hT hp
  have cd := next hT hp C D 0 (.mk mem_one (mem_num 2)) hC.le
  have ef := next hT hp E F 0 (.mk (mem_num 2) mem_one) hE.le
  have gd := touch hT hp G D 2 (mem_rat (-1 / 2)) (mem_rat (-1 / 2))
  have hD := (next hT hp B D 3 (.mk mem_one (mem_sub iS mem_one)) hB.le).le
  have bd := touch hT hp B D 3 (mem_rat 0) (mem_rat (-1 / 2))
  have bf := (next hT hp D F 3 ((hT B).1.go (hT B).2 (mem_rat 0) (mem_rat (-1 / 2))) bd).le
  have df := touch hT hp D F 3 (mem_rat 0) (mem_rat (-1 / 2))
  have ⟨ic, is, id, ie, _, _, _, e1, e2, e3, e4, e5⟩ := n
  have k := pos (mem_add (mem_mul ic id) (mem_mul is ie))
  have m := pos (mem_sub (mem_mul is id) (mem_mul ic ie))
  have e := cos_sq_add_sin_sq α
  have e' := cos_sq_add_sin_sq (-β)
  have c2 := cos_two_mul α
  have ⟨cB, sB⟩ := Prod.mk.inj dB
  have ⟨cF, sF⟩ := Prod.mk.inj dF
  have ⟨cD, sD⟩ := Prod.mk.inj dD
  have ⟨cG, sG⟩ := Prod.mk.inj dG
  simp only [← hX, ← hY, cos_neg, sin_neg] at e1 e2 e3 e4 e' k m cG sG
  simp only [Press, dot, turn, dir, go, Prod.fst_sub, Prod.snd_sub, cB, sB, cF, sF, cD, sD, cG, sG] at hC hE hB hF hG pB pG qG qF ab cd ef gd hD bd bf df
  push_cast at *
  obtain ⟨dA, zA⟩ := ab.eq (by linarith only [pB.le, e1])
  have D1 : cos α * ((z D).1 - 1) + sin α * ((z D).2 - 2) ≤ 3 / 2 := by
    linear_combination gd + mul_le_mul_of_nonneg_left qG.le k.le + mul_le_mul_of_nonneg_left hG.le m.le - e4 -
      (cos α * ((z G).1 - (L - 1)) + sin α * ((z G).2 - (L - 1))) * e'
  obtain ⟨dC, C1⟩ := cd.eq D1
  obtain ⟨dE, E1⟩ := ef.eq (by linarith only [qF.le, e2])
  have g : -sin β * ((z G).1 - (L - 1)) + -cos β * ((z G).2 - (L - 1)) - 1 / 2 = 0 :=
    eq_zero_of m (by linarith only [hG.le]) (by linear_combination cd.le + gd + mul_le_mul_of_nonneg_left qG.le k.le - e4 -
      (cos α * ((z G).1 - (L - 1)) + sin α * ((z G).2 - (L - 1))) * e')
  have ⟨cC, sC⟩ := Prod.mk.inj dC
  have ⟨cE, sE⟩ := Prod.mk.inj dE
  rw [cC, sC] at hC C1
  rw [cE, sE] at hE E1
  obtain ⟨zV, dV⟩ := hC.eq C1.le
  obtain ⟨zU, dU⟩ := hE.eq E1.le
  obtain ⟨zNW, dNW⟩ := hB.eq (by linarith only [hF.le, hD, bd, bf, df, e5, e])
  obtain ⟨zW, dW⟩ := hF.eq (by linarith only [hB.le, hD, bd, bf, df, e5, e])
  obtain ⟨zNE, dNE⟩ := hG.eq (by linarith only [g])
  obtain ⟨zP, dP⟩ := pG.eq (by linarith only [qG.le, e3])
  obtain ⟨zQ, dQ⟩ := qG.eq (by linarith only [pG.le, e3])
  obtain ⟨cA, sA⟩ := Prod.mk.inj dA
  rw [cA, sA] at zA
  -- the squares in the lower corners are behind V, U and W
  have up {i j k p} (d : dir (θ j) = dir 0) (hz : dot (turn k (dir 0)) (z j - p) = 3 / 2)
      (s : Sharp (3 / 2) (dot (turn k (dir (θ j))) (z j - p)) (dir (θ i) = dir (θ j) ∧ dot (turn k (dir (θ i))) (z i - p) = 1 / 2)) :
      dir (θ i) = dir 0 ∧ dot (turn k (dir 0)) (z i - p) = 1 / 2 := by
    rw [d, hz] at s
    obtain ⟨h1, h2⟩ := s.eq le_rfl
    exact ⟨h1, h1 ▸ h2⟩
  obtain ⟨dSW, ySW⟩ := up dV (by rw [zV]; norm_num [dot, turn, dir]) (second hT hp SW V 1 (.mk (hT V).1.1 (mem_rat 0)) (by simp))
  obtain ⟨-, xSW⟩ := up dU (by rw [zU]; norm_num [dot, turn, dir]) (second hT hp SW U 0 (.mk (mem_rat 0) (hT U).1.2) (by simp))
  obtain ⟨dSE, ySE⟩ := up dW (by rw [zW]; norm_num [dot, turn, dir]) (second hT hp SE W 1 (.mk (hT W).1.1 (mem_rat 0)) (by simp))
  simp only [dot, turn, dir, cos_zero, sin_zero, Prod.fst_sub, Prod.snd_sub] at ySW xSW ySE
  refine ⟨⟨2 * cos α + cos (2 * α) / 2 - 1 + (sin α * (z C).1 - cos α * (z C).2),
    sin α * (z E).1 - cos α * (z E).2 - (sin α * (z C).1 - cos α * (z C).2) - 1, L - 1 / 2 - (z SE).1, 0, 0, 0⟩, fun i hi => ?_⟩
  -- in the order of the table
  fin_cases i
  · exact ⟨zQ.trans (by ext <;> simp [Choice.centre, place, back] <;> linarith only [hY]), dQ⟩
  · exact ⟨zV.trans (by ext <;> simp [Choice.centre, place, back] <;> ring), dV⟩
  · exact absurd rfl hi
  · exact ⟨zW.trans (by ext <;> simp [Choice.centre, place, back] <;> ring), dW⟩
  · exact ⟨zP.trans (by ext <;> simp [Choice.centre, place, back] <;> linarith only [hX]), dP⟩
  · exact ⟨frame (p := z A) (by rw [zA]; linear_combination e / 2) (by rw [zA]; linear_combination c2 / 2 + e / 2), dA⟩
  · exact ⟨zU.trans (by ext <;> simp [Choice.centre, place, back] <;> ring), dU⟩
  · exact ⟨frame (p := z F) (by linarith only [ef.le, qF.le, e2]) (by linarith only [hB.le, hF.le, hD, bd, bf, df, e5, e]), dF⟩
  · exact ⟨frame (p := z D) (by linarith only [cd.le, D1]) (by linarith only [hB.le, hF.le, hD, bd, bf, df, e5, e]), dD⟩
  · exact ⟨frame (p := z C) (by linarith only [C1]) (by dsimp only; ring), dC⟩
  · exact ⟨frame (p := z E) (by linarith only [E1]) (by dsimp only; ring), dE⟩
  · exact ⟨frame (p := z G) (by simp only [← hX, cos_neg, sin_neg]; linarith only [pG.le, qG.le, e3])
      (by simp only [cos_neg, sin_neg]; linarith only [g]), dG⟩
  · exact ⟨frame (p := z B) (by linarith only [ab.le, pB.le, e1]) (by linarith only [hB.le, hF.le, hD, bd, bf, df, e5, e]), dB⟩
  · exact ⟨zNE.trans (by ext <;> simp [Choice.centre, place, back] <;> ring), dNE⟩
  · exact ⟨zNW.trans (by ext <;> simp [Choice.centre, place, back] <;> ring), dNW⟩
  · exact ⟨(Prod.ext (by linarith only [xSW]) (by linarith only [ySW]) : z SW = (1 / 2, 1 / 2)).trans (by ext <;> simp [Choice.centre, place, back]), dSW⟩
  · exact ⟨(Prod.ext rfl (by linarith only [ySE]) : z SE = ((z SE).1, 1 / 2)).trans (by ext <;> simp [Choice.centre, place, back]; ring), dSE⟩
