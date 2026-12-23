import Seventeen.LastStep.Angles

/-! No packing in a smaller box has its squares in the table. -/
open Real Ball Sq Vertex
open Set (Icc)

section
variable {S : ℝ} {z : Fin 17 → ℝ × ℝ} {θ : Fin 17 → ℝ} (hT : Fits table z θ) (hp : IsPacking S z θ)
include hT hp

/-- The squares at the walls press their neighbours as if they stood upright. Only the places of P along the upper and
of Q along the right wall are open. -/
theorem walls : (1 / 2 ≤ dot (turn 0 (dir (θ C))) (z C - (1, 2)) ∧ 1 / 2 ≤ dot (turn 0 (dir (θ E))) (z E - (2, 1)) ∧
    1 / 2 ≤ dot (turn 3 (dir (θ B))) (z B - (1, S - 1)) ∧ 1 / 2 ≤ dot (turn 1 (dir (θ F))) (z F - (S - 1, 2)) ∧
    1 / 2 ≤ dot (turn 3 (dir (θ G))) (z G - (S - 1, S - 1))) ∧
    1 / 2 ≤ dot (turn 2 (dir (θ B))) (z B - ((z P).1 - 1 / 2, S - 1)) ∧
    1 / 2 ≤ dot (turn 0 (dir (θ G))) (z G - ((z P).1 + 1 / 2, S - 1)) ∧
    1 / 2 ≤ dot (turn 2 (dir (θ G))) (z G - (S - 1, (z Q).2 + 1 / 2)) ∧
    1 / 2 ≤ dot (turn 2 (dir (θ F))) (z F - (S - 1, (z Q).2 - 1 / 2)) := by
  have a (i) := abs_nonneg (sin (θ i))
  have v := depth hT hp V; have u := depth hT hp U; have nw := depth hT hp NW; have w := depth hT hp W
  have ne := depth hT hp NE; have p := depth hT hp P; have q := depth hT hp Q
  -- V and U stand on SW and W stands on SE, seen from the point of the wall next to the centre
  have v' := second hT hp SW V 1 (.mk (hT V).1.1 (mem_rat 0)) (by simp)
  have u' := second hT hp SW U 0 (.mk (mem_rat 0) (hT U).1.2) (by simp)
  have w' := second hT hp SE W 1 (.mk (hT W).1.1 (mem_rat 0)) (by simp)
  have far {i} {x : ℝ} (h : 1 / 2 + 0.4 * |sin (θ i)| ≤ x) : cos (θ i) * x ≤ x :=
    mul_le_of_le_one_left (by linarith only [h, a i]) (cos_le_one _)
  have v' : 3 / 2 ≤ (z V).2 := by simp [dot, turn, dir] at v'; linarith only [v', far v.2.1]
  have u' : 3 / 2 ≤ (z U).1 := by simp [dot, turn, dir] at u'; linarith only [u', far u.1.1]
  have w' : 3 / 2 ≤ (z W).2 := by simp [dot, turn, dir] at w'; linarith only [w', far w.2.1]
  exact ⟨⟨press hT hp V C 0 (1 / 2) (1 / 2) (by flush [v.1.1, v', a V]),
    press hT hp U E 0 (1 / 2) (1 / 2) (by flush [u', u.2.1, a U]),
    press hT hp NW B 3 (1 / 2) (-1 / 2) (by flush [nw.1.1, nw.2.2, a NW]),
    press hT hp W F 1 (-1 / 2) (1 / 2) (by flush [w', w.1.2, a W]),
    press hT hp NE G 3 (-1 / 2) (-1 / 2) (by flush [ne.1.2, ne.2.2, a NE])⟩,
    press hT hp P B 2 (-1 / 2) (-1 / 2) (by flush [p.2.2, a P]),
    press hT hp P G 0 (1 / 2) (-1 / 2) (by flush [p.2.2, a P]),
    press hT hp Q G 2 (-1 / 2) (1 / 2) (by flush [q.1.2, a Q]),
    press hT hp Q F 2 (-1 / 2) (-1 / 2) (by flush [q.1.2, a Q])⟩

/-- Inequality (1), first half: from the left wall through A to B. The left side of A is like a ladder of length 1 between
the floor `y = 2` and the wall `x = 0`. All lines through ladders are tangent to one curve, so where the ladder A touches this
curve it lies beyond the ladder parallel to B. -/
theorem rise : 3 / 2 + sin (θ B) * cos (θ B) ≤ dot (dir (θ B)) (z B - (0, 2)) := by
  have iA := (hT A).1.go (hT A).2 (mem_rat (-1 / 2)) (mem_rat (-1 / 2))
  have v := second hT hp SW V 1 (.mk iA.1 (mem_rat 0)) (by simp)
  have av := touch hT hp A V 3 (mem_rat (-1 / 2)) (mem_rat (-1 / 2))
  have left := (hp.1 A (go_mem (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num))).1.1
  have cV := pos (hT V).2.1
  have cA := pos (hT A).2.1
  have sA := pos (hT A).2.2
  have cB := pos (hT B).2.1
  have sB := pos (hT B).2.2
  have e := cos_sq_add_sin_sq (θ A)
  have e' := cos_sq_add_sin_sq (θ B)
  have ab := next hT hp A B 0 ((hT A).1.go (hT A).2 (mem_rat (-1 / 2))
    (mem_add (mem_mul (hT A).2.1 (hT A).2.1) (mem_rat (-1 / 2)))) (by
      simp only [dot, turn, dir, go, Prod.fst_sub, Prod.snd_sub]; push_cast; linear_combination (-1 / 2) * e)
  simp only [dot, turn, dir, go, Prod.fst_sub, Prod.snd_sub] at *
  push_cast at *
  generalize cos (θ A) = c, sin (θ A) = s, cos (θ B) = c', sin (θ B) = s' at *
  -- the lowest corner of A is above V, and V is above SW: both seen from the point of the wall below this corner
  have low : 2 ≤ (z A).2 + -1 / 2 * s + -1 / 2 * c := by
    by_contra! H
    nlinarith only [av, v, H, cV, cos_le_one (θ V)]
  have t : 0 ≤ c' * ((s - s') ^ 2 * (2 * s + s')) + s' * ((c - c') ^ 2 * (2 * c + c')) := by positivity
  linear_combination ab + c' * left + s' * low + t / 2 + (c' * s - 3 / 2 * c' * s') * e + c' * s' / 2 * e'

/-- Inequality (5): from the upper left to the lower right corner through square `x` (B or D) and F, along the normal of
F. Square `x` ends `m` below the corner, and F ends `3 - m` below the place `β` on the lower side of `x`, measured from
the corner. -/
theorem fall (x : Fin 17) (m : ℝ) {β : ℝ} (hm : m ≤ 3) (hc : 0 < dot (dir (θ F)) (dir (θ x)))
    (h1 : m - 1 / 2 ≤ dot (turn 3 (dir (θ x))) (z x - (1, S - 1)))
    (h2 : 5 / 2 - m ≤ dot (turn 3 (dir (θ F))) (z F -
      go (z x) (dir (θ x)) (β - dot (dir (θ x)) (z x - (1, S - 1))) (-1 / 2 : ℚ))) : Fall S (θ F) (θ x) β := by
  have hF := (walls hT hp).1.2.2.2.1
  rw [dot_dir_dir] at hc
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 (cos_le_one (θ F - θ x)))
  have e := cos_sq_add_sin_sq (θ x)
  rw [cos_sub] at h3 h4
  rw [Fall, cos_sub, sin_sub]
  simp only [dot, turn, dir, go, Prod.fst_sub, Prod.snd_sub] at *
  push_cast at h2
  linear_combination hF + h2 + h3 + h4 + (sin (θ F) * ((z x).1 - 1) - cos (θ F) * ((z x).2 - (S - 1))) * e

theorem falls (hS : S ∈ ends 4.6755 4.6756) {β : ℝ} (iβ : β ∈ ends 0.15 0.36) :
    Fall S (θ F) (θ B) β ∧ Fall S (θ F) (θ D) β := by
  have iS : In (1, S - 1) _ := .mk mem_one (mem_sub hS mem_one)
  -- the place `β`, measured from the middle of the side
  have ia (x) := mem_sub iβ ((hT x).2.dot ((hT x).1.sub iS))
  have hB := (walls hT hp).1.2.2.1
  have hD := next hT hp B D 3 iS hB
  have bd := touch hT hp B D 3 (ia B) (mem_rat (-1 / 2))
  have bf := next hT hp D F 3 ((hT B).1.go (hT B).2 (ia B) (mem_rat (-1 / 2))) bd
  have df := touch hT hp D F 3 (ia D) (mem_rat (-1 / 2))
  exact ⟨fall hT hp B 1 (by norm_num) (pos ((hT F).2.dot (hT B).2)) (by linarith only [hB]) (by linarith only [bf]),
    fall hT hp D 2 (by norm_num) (pos ((hT F).2.dot (hT D).2)) (by linarith only [hD]) (by linarith only [df])⟩

/-- The other four inequalities, with room `X` between P and the right wall and `Y` between Q and the upper wall. -/
theorem four : ∃ X Y : ℝ,
    2 + sin (θ B) * cos (θ B) ≤ cos (θ B) * (S - 2 - X) + sin (θ B) * (S - 3) ∧
    2 ≤ cos (θ F) * (S - 3) + sin (θ F) * (S - 3 - Y) ∧ 1 ≤ cos (θ G) * X - sin (θ G) * Y ∧
    2 + cos (θ D - θ G) + sin (θ D - θ G) ≤ cos (θ D) * (S - 2) + sin (θ D) * (S - 3) -
      cos (θ D - θ G) * (sin (θ G) * Y) := by
  obtain ⟨⟨hC, hE, -, -, hG⟩, pB, pG, qG, qF⟩ := walls hT hp
  have ab := rise hT hp
  have cd := next hT hp C D 0 (.mk mem_one (mem_num 2)) hC
  have ef := next hT hp E F 0 (.mk (mem_num 2) mem_one) hE
  have gd := touch hT hp G D 2 (mem_rat (-1 / 2)) (mem_rat (-1 / 2))
  have k := pos ((hT D).2.dot (hT G).2)
  have m := pos ((hT G).2.cross (hT D).2)
  have e := cos_sq_add_sin_sq (θ G)
  simp only [dot, cross, turn, dir, go, Prod.fst_sub, Prod.snd_sub] at *
  push_cast at *
  refine ⟨S - 3 / 2 - (z P).1, S - 3 / 2 - (z Q).2, by linarith only [ab, pB], by linarith only [ef, qF],
    by linarith only [pG, qG], ?_⟩
  -- the normal of D is a sum of the two normals of G
  rw [cos_sub, sin_sub]
  linear_combination cd + gd + mul_le_mul_of_nonneg_left qG k.le + mul_le_mul_of_nonneg_left hG m.le -
    (cos (θ D) * ((z G).1 - (S - 1)) + sin (θ D) * ((z G).2 - (S - 1))) * e

end

/-- In a box of side less than Bidwell's `L` no packing has its squares in the table. -/
theorem lower {a b L : ℝ} (h : Bidwell a b L) : L ∈ Set.Ioo (4.6755 : ℝ) 4.6756 ∧
    ∀ S ∈ Set.Ico (4.6755 : ℝ) L, ∀ {z θ}, IsPacking S z θ → ¬ Fits table z θ := by
  obtain ⟨_, _, _, _, -, -, iL, -⟩ := endpoint h
  have hL := bounds iL 4.67552 4.67554
  push_cast at hL
  refine ⟨⟨by linarith [hL.1], by linarith [hL.2]⟩, fun S hS _ _ hp hT => ?_⟩
  have iS : S ∈ ends 4.6755 4.6756 := mem_ends (by push_cast; exact ⟨hS.1, by linarith [hS.2, hL.2]⟩)
  obtain ⟨X, Y, h1, h2, h3, h4⟩ := four hT hp
  exact five h hS.2 (hT B).2 (hT F).2 (hT D).2 (hT G).2 h1 h2 h3 h4 (fun _ hβ => (falls hT hp iS hβ).1)
    fun _ hβ => (falls hT hp iS hβ).2
