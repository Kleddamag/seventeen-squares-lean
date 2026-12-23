import Seventeen.Geometry.Ball

/-! All contacts between the squares come from one fact: no point lies inside two squares of a packing, or inside one
of them and at the wall. If a table gives the centres and directions roughly, this says beyond which side of a square a
given point lies: `Clear` rules out the other three sides, by ball arithmetic over `ℚ` that the kernel evaluates. -/
open Real Ball
open Set (Icc)

/-- The points about 1 behind `P`, seen from square `j`, are clear on both sides of the line between `i` and `j`. -/
def Next {n : ℕ} (T : Rough n) (P : Ball × Ball) (i j : Fin n) (k : Fin 4) : Prop :=
  let F := go P (turn k (T j).2) (ends 0.99 1.001) (0 : ℚ); i ≠ j ∧ Clear T F j k ∧ Clear T F i (k + 2)
instance {n : ℕ} (T : Rough n) (P i j k) : Decidable (Next T P i j k) := inferInstanceAs (Decidable (_ ∧ _))

/-- `x` is at least `a`, and exactly `a` only if `P` holds. So every contact below also says what it means that it is tight. -/
structure Sharp (a x : ℝ) (P : Prop) : Prop where
  le : a ≤ x
  eq : x ≤ a → P

theorem eq_zero_of {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (h : k * x ≤ 0) : x = 0 :=
  (not_lt.1 fun h' => (mul_pos hk h').not_ge h).antisymm hx

/-- A rest `k * y` with `0 < k` that has been dropped: `x` is `a` only if `y = 0`. -/
theorem Sharp.of {a x k y : ℝ} {P : Prop} (hk : 0 < k) (hy : 0 ≤ y) (h : a + k * y ≤ x) (hP : y = 0 → P) : Sharp a x P :=
  ⟨by linarith [mul_nonneg hk.le hy], fun H => hP (eq_zero_of hk hy (by linarith))⟩

theorem dir_add {θ ρ : ℝ} (hs : sin ρ = 0) (hc : 0 < cos ρ) : dir (θ + ρ) = dir θ := by
  have e : cos ρ = 1 := by nlinarith only [cos_sq_add_sin_sq ρ, hc, congrArg (sin ρ * ·) hs]
  simp [dir, cos_add, sin_add, hs, e]

/-! ### Beyond which side a point lies -/

theorem inside {z p : ℝ × ℝ} {θ : ℝ} (h : ∀ k, dot (turn k (dir θ)) (z - p) < 1 / 2) : p ∈ interior (square z θ) := by
  refine mem_interior.2 ⟨{p | ∀ k, dot (turn k (dir θ)) (z - p) < 1 / 2}, fun q hq => ?_, ?_, h⟩
  · have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
    simp [dot, turn, dir] at h0 h1 h2 h3
    refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩ <;> constructor <;> linarith
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by unfold dot; fun_prop) continuous_const

theorem go_mem {z : ℝ × ℝ} {θ a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) : go z (dir θ) a b ∈ square z θ := by
  simp only [square, go, dir, Set.mem_ofPred_eq]
  constructor
  · convert ha using 2; linear_combination a * cos_sq_add_sin_sq θ
  · convert hb using 2; linear_combination b * cos_sq_add_sin_sq θ

theorem mem_abs {x : ℝ} {I : Ball} (h : x ∈ I) : |x| ≤ |(I.m : ℝ)| + I.r := by
  linarith [abs_sub_abs_le_abs_sub x I.m, show |x - I.m| ≤ I.r from h]

section
variable {n : ℕ} {T : Rough n} {S : ℝ} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (hT : Fits T z θ)
  {p : ℝ × ℝ} {P : Ball × Ball}
include hT

/-- *Out:* a point that is not inside square `j` lies beyond the only side that the table allows. -/
theorem out {j k} (hp : p ∉ interior (square (z j) (θ j))) (hP : In p P) (h : Clear T P j k) :
    1 / 2 ≤ dot (turn k (dir (θ j))) (z j - p) := by
  by_contra! H
  refine hp (inside fun l => ?_)
  rcases h l with rfl | h
  · exact H
  have h := (Rat.cast_lt (K := ℝ)).2 h
  push_cast at h
  linarith [(abs_le.1 (show |_ - _| ≤ _ from ((hT j).2.turn l).dot ((hT j).1.sub hP))).2]

/-- *Out* for a point of the wall. -/
theorem wall_touch (hp : IsPacking S z θ) (j k) (hP : In p P) (h : p.1 = 0 ∨ p.1 = S ∨ p.2 = 0 ∨ p.2 = S)
    (hc : Clear T P j k := by decide +kernel) : 1 / 2 ≤ dot (turn k (dir (θ j))) (z j - p) := by
  refine out hT (fun hq => ?_) hP hc
  have := interior_mono (hp.1 j) hq
  rw [interior_prod_eq, interior_Icc] at this
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
  rcases h with h | h | h | h <;> linarith

/-- *Out* for the point `a` in front of and `b` to the left of the centre of square `i`. -/
theorem touch (hp : IsPacking S z θ) (i j k) {a b : ℝ} {I J : Ball} (ha : a ∈ I) (hb : b ∈ J)
    (h : (i ≠ j ∧ |I.m| + I.r ≤ 1 / 2 ∧ |J.m| + J.r ≤ 1 / 2) ∧ Clear T (go (T i).1 (T i).2 I J) j k := by
      decide +kernel) : 1 / 2 ≤ dot (turn k (dir (θ j))) (z j - go (z i) (dir (θ i)) a b) := by
  obtain ⟨⟨hij, h1, h2⟩, h⟩ := h
  refine out hT (fun hq => ?_) ((hT i).1.go (hT i).2 ha hb) h
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1 h2
  have hi := subset_closure_interior (z i) (θ i) (go_mem ((mem_abs ha).trans h1) ((mem_abs hb).trans h2))
  exact Set.disjoint_left.1 ((hp.2 i j hij).closure_left isOpen_interior) hi hq

/-- *Next:* if square `i` lies behind `p` and `j` is the next square, then `j` ends at least 2 behind `p`, each measured
along its own normal. Nothing is lost by the angle between them, so `j` ends right there only if both have one direction and
`i` begins at `p`. -/
theorem next (hp : IsPacking S z θ) (i j k) (hP : In p P) (hi : 1 / 2 ≤ dot (turn k (dir (θ i))) (z i - p))
    (h : Next T P i j k := by decide +kernel) : Sharp (3 / 2) (dot (turn k (dir (θ j))) (z j - p))
      (dir (θ i) = dir (θ j) ∧ dot (turn k (dir (θ i))) (z i - p) = 1 / 2) := by
  obtain ⟨hij, h1, h2⟩ := h
  have c1 := cos_le_one (θ i - θ j)
  -- a point just behind the place where `j` begins, about 1 from `p`, is inside `j`, so `i` ends before it
  have key {τ : ℝ} (h3 : 0.99 ≤ τ) (h4 : τ ≤ 1.001) (H : dot (turn k (dir (θ j))) (z j - p) - 1 / 2 < τ) :
      1 / 2 + dot (turn k (dir (θ i))) (z i - p) ≤ τ * cos (θ i - θ j) := by
    have hF := hP.go ((hT j).2.turn k) (mem_ends (a := 0.99) (b := 1.001) (x := τ) (by push_cast; exact ⟨h3, h4⟩)) (mem_rat 0)
    have e (u v : ℝ × ℝ) : dot u (v - go p (turn k (dir (θ j))) τ (0 : ℚ)) =
        dot u (v - p) - τ * dot u (turn k (dir (θ j))) := by simp [dot, go]; ring
    have hq : go p (turn k (dir (θ j))) τ (0 : ℚ) ∈ interior (square (z j) (θ j)) := by
      by_contra hq
      have h6 := out hT hq hF h1
      rw [e, (dot_turn k _).trans (dot_dir _)] at h6
      linarith
    have h6 := out hT (Set.disjoint_right.1 (hp.2 i j hij) hq) hF h2
    have h7 : dot (turn k (dir (θ i))) (turn k (dir (θ j))) = cos (θ i - θ j) := by
      rw [cos_sub]; fin_cases k <;> simp [dot, turn, dir] <;> ring
    have h8 (u v : ℝ × ℝ) : dot (turn (k + 2) u) v = -dot (turn k u) v := by fin_cases k <;> simp [dot, turn] <;> ring
    rw [h8, e, h7] at h6
    linarith
  constructor
  · by_contra! H
    obtain ⟨τ, h3, h4⟩ := exists_between (max_lt (by norm_num : (0.99 : ℝ) < 1)
      (by linarith : dot (turn k (dir (θ j))) (z j - p) - 1 / 2 < 1))
    rw [max_lt_iff] at h3
    nlinarith [key h3.1.le (by linarith) h3.2]
  · intro H
    have c : 1 / 2 + dot (turn k (dir (θ i))) (z i - p) ≤ cos (θ i - θ j) := by
      by_contra! H'
      obtain ⟨τ, h3, h4⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 1.001) (by linarith :
        1 < 3 / 2 + dot (turn k (dir (θ i))) (z i - p) - cos (θ i - θ j)))
      rw [lt_min_iff] at h4
      nlinarith [key (by linarith) h4.1.le (by linarith)]
    exact ⟨by simpa using dir_add (θ := θ j) (by nlinarith [cos_sq_add_sin_sq (θ i - θ j)] : sin (θ i - θ j) = 0) (by linarith), by linarith⟩

/-! ### Squares at the wall -/

/-- *Second row:* square `i₀` comes behind the point `p` of a wall and `i` behind `i₀`. -/
theorem second (hp : IsPacking S z θ) (i₀ i k) (hP : In p P) (h : p.1 = 0 ∨ p.1 = S ∨ p.2 = 0 ∨ p.2 = S)
    (hc : Clear T P i₀ k ∧ Next T P i₀ i k := by decide +kernel) : Sharp (3 / 2) (dot (turn k (dir (θ i))) (z i - p))
      (dir (θ i₀) = dir (θ i) ∧ dot (turn k (dir (θ i₀))) (z i₀ - p) = 1 / 2) :=
  next hT hp i₀ i k hP (wall_touch hT hp i₀ k hP h hc.1) hc.2

/-- Square `i` is almost upright. -/
theorem flat (i) (h : |(T i).2.2.m| + (T i).2.2.r ≤ 0.1) : |sin (θ i)| ≤ 0.1 := by
  have h := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h
  exact (mem_abs (hT i).2.2).trans h

/-- *Depth:* a turned square is wider, so its centre keeps some extra distance from all four walls. -/
theorem depth (hp : IsPacking S z θ) (i) (h : |(T i).2.2.m| + (T i).2.2.r ≤ 0.1 := by decide +kernel) :
    let r := 1 / 2 + 0.45 * |sin (θ i)|; z i ∈ Set.Icc r (S - r) ×ˢ Set.Icc r (S - r) := by
  have hs := flat hT i h
  have : 1 + 0.9 * |sin (θ i)| ≤ |cos (θ i)| + |sin (θ i)| := by
    have e := cos_sq_add_sin_sq (θ i)
    rw [← sq_abs, ← sq_abs (sin _)] at e
    nlinarith only [e, hs, abs_nonneg (sin (θ i)), abs_nonneg (cos (θ i))]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := wall (hp.1 i)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [this, h1, h2, h3, h4]

/-- Square `i` presses square `j` with its corner `(α, β)` at least as if it stood upright with this corner at `q`; and if `j` begins
right there, square `i` does stand so. -/
def Press (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (i j : Fin n) (k : Fin 4) (α β : ℚ) (q : ℝ × ℝ) : Prop :=
  Sharp (1 / 2) (dot (turn k (dir (θ j))) (z j - q)) (z i = (q.1 - α, q.2 - β) ∧ dir (θ i) = dir 0)

/-- *Press:* it is enough that the corner is at least at `q` when `i` is turned upright about its centre, with the extra distance of
`depth` to spare. The normal of `j` has to run diagonally: neither of its parts is more than 1.6 times the other. -/
theorem press (hp : IsPacking S z θ) (i j k) (α β : ℚ) {q : ℝ × ℝ}
    (hq : 0 ≤ α * ((z i).1 + α - q.1) ∧ 0 ≤ β * ((z i).2 + β - q.2) ∧
      0.22 * |sin (θ i)| ≤ α * ((z i).1 + α - q.1) + β * ((z i).2 + β - q.2))
    (h : ((i ≠ j ∧ |α| + 0 ≤ 1 / 2 ∧ |β| + 0 ≤ 1 / 2) ∧ Clear T (go (T i).1 (T i).2 α β) j k) ∧
      (α ^ 2 = 1 / 4 ∧ β ^ 2 = 1 / 4) ∧ (T i).2.1.r < (T i).2.1.m ∧ |(T i).2.2.m| + (T i).2.2.r ≤ 0.1 ∧
      let n := turn k (T j).2; let a := (α : Ball) * n.1; let b := (β : Ball) * n.2
      (b - 1.6 * a).m + (b - 1.6 * a).r ≤ 0 ∧ (a - 1.6 * b).m + (a - 1.6 * b).r ≤ 0 := by decide +kernel) : Press z θ i j k α β q := by
  obtain ⟨h1, h2, h3⟩ := hq
  obtain ⟨h, ⟨hα, hβ⟩, hc, hs, ha, hb⟩ := h
  have t := touch hT hp i j k (mem_rat α) (mem_rat β) h
  have n1 := (dot_turn k _).trans (dot_dir (θ j))
  have ia := mem_mul (mem_rat α) ((hT j).2.turn k).1
  have ib := mem_mul (mem_rat β) ((hT j).2.turn k).2
  have ha := (bounds (mem_sub ib (mem_mul (mem_dec _ _ _) ia)) _ 0 ⟨le_rfl, ha⟩).2
  have hb := (bounds (mem_sub ia (mem_mul (mem_dec _ _ _) ib)) _ 0 ⟨le_rfl, hb⟩).2
  have hs := flat hT i hs
  have hc := pos (hT i).2.1 hc
  have e := cos_sq_add_sin_sq (θ i)
  have hα := congrArg ((↑) : ℚ → ℝ) hα
  have hβ := congrArg ((↑) : ℚ → ℝ) hβ
  rw [Press]
  generalize turn k (dir (θ j)) = n at *
  simp only [dot, dir, go, Prod.fst_sub, Prod.snd_sub] at t n1 hc
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  push_cast at *
  generalize hs' : sin (θ i) = s, hc' : cos (θ i) = c at *
  have s0 := abs_nonneg s
  -- turning the square upright about its centre moves the corner by this much against the normal
  have d : |α * n.2 - β * n.1| = |α * n.1 - β * n.2| :=
    (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linear_combination (n.2 ^ 2 - n.1 ^ 2) * (hα - hβ))
  have k1 := (neg_abs_le _).trans' (neg_le_neg (abs_mul s (α * n.2 - β * n.1)).le)
  have k2 : 1 - c ≤ 0.06 * |s| := by nlinarith only [e, hc, hs, s0, sq_abs s]
  have k3 := mul_nonneg (sub_nonneg.2 k2) (by linarith only [ha, hb] : 0 ≤ α * n.1 + β * n.2)
  rw [d] at k1
  have ka : |α * n.1 - β * n.2| + 0.06 * (α * n.1 + β * n.2) ≤ 0.8 * (α * n.1) :=
    le_sub_iff_add_le.1 (abs_le.2 ⟨by linarith only [ha, hb], by linarith only [ha, hb]⟩)
  have kb : |α * n.1 - β * n.2| + 0.06 * (α * n.1 + β * n.2) ≤ 0.8 * (β * n.2) :=
    le_sub_iff_add_le.1 (abs_le.2 ⟨by linarith only [ha, hb], by linarith only [ha, hb]⟩)
  have k0 : 0 < |α * n.1 - β * n.2| + 0.06 * (α * n.1 + β * n.2) := by
    by_contra! H
    have H := H.trans' (le_add_of_nonneg_left (abs_nonneg _))
    have a0 : α * n.1 = 0 := by linarith only [ha, hb, H]
    have b0 : β * n.2 = 0 := by linarith only [ha, hb, H]
    linarith only [n1, congrArg (4 * (α * n.1) * ·) a0, congrArg (4 * (β * n.2) * ·) b0, congrArg (n.1 * n.1 * ·) hα,
      congrArg (n.2 * n.2 * ·) hβ]
  have a := (by linarith only [h3, s0] : 0 ≤ α * ((z i).1 + α - q.1) + β * ((z i).2 + β - q.2) - 0.2 * |s|)
  refine .of (mul_pos (by norm_num : (0 : ℝ) < 5) k0) a (by
    linear_combination t + k1 + k3 + 5 * mul_nonneg h1 (sub_nonneg.2 ka) + 5 * mul_nonneg h2 (sub_nonneg.2 kb) +
      4 * n.1 * ((z i).1 + α - q.1) * hα + 4 * n.2 * ((z i).2 + β - q.2) * hβ) fun a => ?_
  have s1 : |s| = 0 := by linarith only [a, h3, s0]
  have a1 : α * ((z i).1 + α - q.1) = 0 := by linarith only [a, s1, h1, h2]
  have b1 : β * ((z i).2 + β - q.2) = 0 := by linarith only [a, s1, h1, h2]
  exact ⟨Prod.ext (by linear_combination 4 * α * a1 - 4 * ((z i).1 + α - q.1) * hα)
    (by linear_combination 4 * β * b1 - 4 * ((z i).2 + β - q.2) * hβ),
    by simpa using dir_add (θ := 0) (hs'.trans (abs_eq_zero.1 s1)) (hc' ▸ hc)⟩
end

/-- The condition of `press`, from the distances that `depth` gives. -/
macro "flush" "[" h:term,* "]" : tactic => `(tactic| (push_cast; refine ⟨?_, ?_, ?_⟩ <;> linarith only [$h,*]))
