import Seventeen.Checker.Run
import Seventeen.Geometry.Polygon

/-! What an accepted certificate means: from squares in the places `P` to the same squares in the places `Q`. -/
open Real Set Finset

/-! ### Squares on arcs and in places -/
theorem before_iff {u v : ℤ × ℤ} : before u v = true ↔
    0 < (re u).1 + (re u).2 ∧ 0 < (re v).1 + (re v).2 ∧ tilt (re u) ≤ tilt (re v) := by
  rw [before, decide_eq_true_eq]
  have e (u : ℤ × ℤ) : 0 < u.1 + u.2 ↔ 0 < (re u).1 + (re u).2 := by simp only [re]; exact_mod_cast Iff.rfl
  rw [e, e]
  refine and_congr_right fun hu => and_congr_right fun hv => ?_
  rw [tilt_le hu hv]; simp only [re, cross]; exact_mod_cast Iff.rfl

/-- the squares with the angle `θ` also have an angle between 0 and 90 degrees and between the directions `u` and `v` -/
def OnArc (u v : ℤ × ℤ) (θ : ℝ) : Prop :=
  ∃ φ, (∀ z, square z θ = square z φ) ∧ φ ∈ Icc 0 (π / 2) ∧ tilt (dir φ) ∈ Icc (tilt (re u)) (tilt (re v))
/-- a point in units of `1 / unitSide` -/
def scale (x : ℝ × ℝ) : ℝ × ℝ := (unitSide * x.1, unitSide * x.2)
/-- the unit square with the centre `x`, measured from the middle of the box, and the angle `θ` is where `P` says -/
def Place.Has (P : Place) (x : ℝ × ℝ) (θ : ℝ) : Prop := Hull P.corners (scale x) ∧ ∃ w ∈ P.arcs, OnArc w.1 w.2 θ

theorem quadrant {θ : ℝ} (h : θ ∈ Icc 0 (π / 2)) : 0 ≤ cos θ ∧ 0 ≤ sin θ ∧ 0 < (dir θ).1 + (dir θ).2 := by
  have h1 := cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩
  have h2 := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])
  exact ⟨h1, h2, by simp only [dir]; nlinarith [cos_sq_add_sin_sq θ]⟩
theorem OnArc.all (θ : ℝ) : OnArc (1, 0) (0, 1) θ := by
  obtain ⟨θ, h, e⟩ := exists_angle θ
  obtain ⟨h1, h2, h3⟩ := quadrant h
  exact ⟨θ, e, h, (tilt_le (by simp [re]) h3).2 (by simpa [re, cross, dir] using h2), (tilt_le h3 (by simp [re])).2 (by simpa [re, cross, dir] using h1)⟩

/-- what lies in a box lies between its sides, and the other way round -/
theorem hull_rect {u v : ℤ × ℤ} (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) {p : ℝ × ℝ} : Hull (rect u v) p ↔ ((u.1 : ℝ) ≤ p.1 ∧ p.1 ≤ v.1) ∧ (u.2 : ℝ) ≤ p.2 ∧ p.2 ≤ v.2 := by
  have h1 := (Int.cast_le (R := ℝ)).2 h1; have h2 := (Int.cast_le (R := ℝ)).2 h2
  simp only [Hull, rect, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun h => ?_, fun ⟨⟨a1, a2⟩, a3, a4⟩ a b c ⟨c1, c2, c3, c4⟩ => ?_⟩
  · have l := h (-1) 0 (-u.1) (by constructor <;> simp [h1]); have r := h 1 0 v.1 (by constructor <;> simp [h1])
    have d := h 0 (-1) (-u.2) (by constructor <;> simp [h2]); have t := h 0 1 v.2 (by constructor <;> simp [h2])
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases le_total 0 a with s | s <;> rcases le_total 0 b with t | t <;> nlinarith

theorem Bins.all_has {f : ℕ → ℕ → Bool} {a N : ℕ} : ∀ {b : Bins}, b.all f = true → b.Has a N → f a N = true
  | .cons .., h, .inl ⟨rfl, rfl⟩ => ((Bool.and_eq_true ..).mp h).1
  | .cons .., h, .inr h' => all_has ((Bool.and_eq_true ..).mp h).2 h'

namespace Grid
/-- the squares with this angle also have one in bin `a` -/
abbrev InBin (G : Grid) (a : ℕ) : ℝ → Prop := OnArc (G.ray a) (G.ray (a + 1))
/-- a vector in the middle of bin `a`, not longer than 1 -/
noncomputable def mean (G : Grid) (a : ℕ) : ℝ × ℝ := (entry G.gx a / 10 ^ 12, entry G.gy a / 10 ^ 12)
/-- the two ends of bin `a`, and bounds for their lengths -/
def ends' (G : Grid) (a : ℕ) (e : Fin 2) : ℝ × ℝ := re (G.ray (a + e))
def len (G : Grid) (a : ℕ) (e : Fin 2) : ℝ := entry G.hs (a + e)

namespace Ok
variable {G : Grid} (h : G.Ok)
include h
theorem len_pos {a : ℕ} (ha : a < G.K) (e : Fin 2) : 0 < G.len a e := Nat.cast_pos.2 (h.unit (a + e) (by omega)).2
theorem len_le {a : ℕ} (ha : a < G.K) (e : Fin 2) : dot (G.ends' a e) (G.ends' a e) ≤ G.len a e ^ 2 := by
  simp only [dot, ends', re, ray, len, ← pow_two]; exact_mod_cast (h.unit (a + e) (by omega)).1
theorem mean_le {a : ℕ} (ha : a < G.K) : dot (G.mean a) (G.mean a) ≤ 1 := by
  have : (entry G.gx a ^ 2 + entry G.gy a ^ 2 : ℝ) ≤ (10 ^ 12) ^ 2 := by exact_mod_cast h.mean a ha
  simp only [dot, Grid.mean]; linarith
theorem between {a : ℕ} (ha : a < G.K) {θ : ℝ} (h0 : θ ∈ Icc 0 (π / 2))
    (h1 : tilt (dir θ) ∈ Icc (tilt (re (G.ray a))) (tilt (re (G.ray (a + 1))))) : Between (G.ends' a) (dir θ) :=
  .of_cross (h.cross_ray a.lt_succ_self ha) ((tilt_le (h.ray_pos ha.le) (quadrant h0).2.2).1 h1.1) ((tilt_le (quadrant h0).2.2 (h.ray_pos ha)).1 h1.2)

/-- in its own end directions, a bin has at most the half-width of a square that is turned to its middle -/
theorem own_ok {a : ℕ} (ha : a < G.K) (e : Fin 2) : 2 * (G.radius a (a + e) / unitSide : ℝ) ≤ dot (G.ends' a e) (G.mean a) := by
  have : (2 * G.radius a (a + e) * 10 ^ 12 : ℝ) ≤ unitSide * (entry G.xs (a + e) * entry G.gx a + entry G.ys (a + e) * entry G.gy a) := by
    exact_mod_cast h.own a ha e e.2
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  simp only [dot, ends', re, ray, Grid.mean, Int.cast_natCast]; field_simp; linarith
/-- in every direction, a bin has at most the half-width of its two ends -/
theorem far_ok {b l : ℕ} (hb : b < G.K) (hl : l ≤ G.K) (f : Fin 2) : 2 * (G.radius b l / unitSide : ℝ) * G.len b f ≤
    dot (re (G.ray l)) (G.ends' b f) + (if l ≤ b then 1 else -1) * cross (re (G.ray l)) (G.ends' b f) := by
  have := Nat.le_of_ble_eq_true (List.all_eq_true.1 ((Bool.and_eq_true ..).mp (h.radius_at hb hl)).2 f (by fin_cases f <;> simp))
  have ble : Nat.ble l b = decide (l ≤ b) := by rw [Bool.eq_iff_iff]; simp
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  by_cases hab : l ≤ b
  all_goals
    simp only [ble, hab, decide_true, decide_false, Bool.cond_true, Bool.cond_false, Nat.mul_eq, Nat.add_eq] at this
    have : (_ : ℝ) ≤ _ := Nat.cast_le.2 this
    push_cast at this
    simp only [hab, ite_true, ite_false, dot, cross, ends', re, ray, len, Int.cast_natCast]; linarith
/-- **Separation for bins.** Let a side normal `w` of a square in bin `a` separate it from a square in bin `b` with the direction `w'`. Then an
end of `a` separates them by the sum of the half-widths. For what is needed along `w`, twice the `width`, is `1 + |w · w'| + |w × w'|`. This is
at least a linear function of `w`, which is at least twice the sum at both ends. The absolute values are linear only where no sign changes, that
is for `a ≠ b`; in the same bin their sum is at least 1, like the first term. -/
theorem one_end {a b : ℕ} (ha : a < G.K) (hb : b < G.K) {w w' D : ℝ × ℝ} {k : Fin 4} (hw : Between (G.ends' a) w) (hw' : Between (G.ends' b) w')
    (h1 : dot w w = 1) (h1' : dot w' w' = 1) (hD : width w w' ≤ dot (_root_.turn k w) D) :
    ∃ e : Fin 2, (G.radius a (a + e) / unitSide + G.radius b (a + e) / unitSide : ℝ) ≤ dot (_root_.turn k (G.ends' a e)) D := by
  have one : dot w (G.mean a) ≤ 1 := by have := dot_le one_pos.le (by simpa using h.mean_le ha) h1; simp only [dot] at this ⊢; linarith
  obtain ⟨L, hL, h2⟩ : ∃ L, (∀ e : Fin 2, 2 * (G.radius b (a + e) / unitSide : ℝ) ≤ dot (G.ends' a e) L) ∧ dot w L ≤ |dot w w'| + |cross w w'| := by
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨_, h.own_ok ha, by have := one_le_width h1 h1'; rw [width] at this; linarith⟩
    · let σ : ℝ := if a ≤ b then 1 else -1
      refine ⟨w' - σ • _root_.turn 1 w', fun e => ?_, ?_⟩
      · refine (hw'.le (z := G.ends' a e + σ • _root_.turn 1 (G.ends' a e)) (fun f => (h.len_pos hb f).le) (h.len_le hb) h1' (by positivity)
          fun f => ?_).trans_eq (by simp [dot, _root_.turn]; ring)
        have := h.far_ok hb (show a + e ≤ G.K by omega) f
        simp only [show a + e ≤ b ↔ a ≤ b by omega] at this
        exact this.trans_eq (by unfold σ; split_ifs <;> simp [dot, cross, _root_.turn, ends'] <;> ring)
      · have e : dot w (w' - σ • _root_.turn 1 w') = dot w w' + σ * cross w w' := by simp [dot, cross, _root_.turn]; ring
        have : σ * cross w w' ≤ |cross w w'| := by unfold σ; split_ifs <;> linarith [le_abs_self (cross w w'), neg_abs_le (cross w w')]
        linarith [le_abs_self (dot w w')]
  rw [width] at hD
  obtain ⟨e, he⟩ := hw.exists_end (by rintro rfl; simp [dot] at h1) (f := fun u => 2 * dot (_root_.turn k u) D - dot u (G.mean a) - dot u L)
    (by constructor <;> intros <;> fin_cases k <;> simp [dot, _root_.turn] <;> ring) (by linarith)
  exact ⟨e, by linarith [h.own_ok ha e, hL e]⟩

/-- an end direction, as a lane -/
theorem to_lane {a b j : ℕ} (hj : j ≤ G.K) (k : Fin 4) {x y : ℝ × ℝ}
    (hd : (G.radius a j / unitSide + G.radius b j / unitSide : ℝ) ≤ dot (_root_.turn k (re (G.ray j))) (y - x)) : G.Apart a b (scale x) (scale y) := by
  have hv : G.vec (j + (k + 3) * G.K) = quart k (G.ray j) := by
    have : G.vec j = quart 1 (G.ray j) := by
      rcases hj.lt_or_eq with h' | h'
      · rw [vec, Nat.div_eq_of_lt h', Nat.mod_eq_of_lt h']
      · rw [h', vec, Nat.div_self h.K0, Nat.mod_self, h.first, h.last]; rfl
    rw [h.vec_add, this, ← quart_add, show k + 3 + 1 = (k : ℕ) + 4 from rfl, quart_add]; simp [quart]
  have hm (a) : G.radius a ((j + (k + 3) * G.K) % G.W) = G.radius a j := by
    rw [← radius_mod, show G.W = 4 * G.K from rfl, Nat.mod_mod_of_dvd _ (Dvd.intro_left 4 rfl), Nat.add_mul_mod_self_right, radius_mod]
  refine ⟨(j + (k + 3) * G.K) % G.W, Nat.mod_lt _ h.W0, ?_⟩
  rw [show _root_.turn k (re (G.ray j)) = re (quart k (G.ray j)) by fin_cases k <;> simp [_root_.turn, quart, re], ← add_div, div_le_iff₀ (by positivity)] at hd
  rw [h.U_mod, hm, hm]
  refine hd.trans_eq ?_
  simp only [dot, U, hv, scale, Prod.fst_sub, Prod.snd_sub]; ring

theorem apart {a b : ℕ} (ha : a < G.K) (hb : b < G.K) {x y m : ℝ × ℝ} {α β : ℝ}
    (hd : Disjoint (interior (square (x + m) α)) (interior (square (y + m) β))) (hA : G.InBin a α) (hB : G.InBin b β) : G.Apart a b (scale x) (scale y) := by
  obtain ⟨α, e, h1, h2⟩ := hA; obtain ⟨β, e', h3, h4⟩ := hB; rw [e, e'] at hd
  have hα := h.between ha h1 h2; have hβ := h.between hb h3 h4
  obtain ⟨k, h' | h'⟩ := separation hd <;> rw [add_sub_add_right_eq_sub] at h'
  · obtain ⟨e, he⟩ := h.one_end ha hb hα hβ (dot_dir α) (dot_dir β) h'; exact h.to_lane (by omega) k he
  · obtain ⟨e, he⟩ := h.one_end hb ha hβ hα (dot_dir β) (dot_dir α) (width_comm _ _ ▸ h')
    exact h.to_lane (j := b + e) (by omega) k (by rwa [add_comm])

/-! ### The first regions -/
/-- an angle on the arc from `u` to `v` lies in a bin that meets more of the arc than an end -/
theorem cover {u v : ℝ × ℝ} {τ : ℝ} (h0 : 0 ≤ tilt u) (h1 : tilt u < tilt v) (h2 : tilt v ≤ 1) (hτ : τ ∈ Icc (tilt u) (tilt v)) :
    ∃ a < G.K, tilt (re (G.ray a)) < tilt v ∧ tilt u < tilt (re (G.ray (a + 1))) ∧ τ ∈ Icc (tilt (re (G.ray a))) (tilt (re (G.ray (a + 1)))) := by
  by_contra! H
  have go (a) : a ≤ G.K → tilt (re (G.ray a)) < tilt v ∧ tilt (re (G.ray a)) ≤ τ := by
    induction a with
    | zero => rw [h.first, show tilt (re (1, 0)) = 0 by simp [tilt, re]]; exact fun _ => ⟨h0.trans_lt h1, h0.trans hτ.1⟩
    | succ a ih =>
      intro ha; obtain ⟨i1, i2⟩ := ih (by omega)
      exact ⟨lt_of_not_ge fun h3 => H a ha i1 (h1.trans_le h3) ⟨i2, hτ.2.trans h3⟩, le_of_not_gt fun h3 => H a ha i1 (hτ.1.trans_lt h3) ⟨i2, h3.le⟩⟩
  have := (go G.K le_rfl).1
  rw [h.last, show tilt (re (0, 1)) = 1 by simp [tilt, re]] at this
  linarith
/-- a square with its angle in bin `a` is within the walls for `a` -/
theorem walls {a : ℕ} (ha : a < G.K) {x : ℝ × ℝ} {θ : ℝ} (hx : G.InBin a θ)
    (hA : square (x + (4.6756 / 2, 4.6756 / 2)) θ ⊆ Set.Icc 0 4.6756 ×ˢ Set.Icc 0 4.6756) : Hull (G.walls a) (scale x) := by
  obtain ⟨θ, e, h1, h2⟩ := hx; rw [e] at hA
  let r (j : ℕ) := unitSide * (entry G.xs j + entry G.ys j) / (2 * entry G.hs j)
  have h3 : 2 * ((min (r a) (r (a + 1)) : ℕ) : ℝ) / unitSide ≤ dot (dir θ) (1, 1) := by
    refine (h.between ha h1 h2).le (fun e => (h.len_pos ha e).le) (h.len_le ha) (dot_dir θ) (by positivity) fun e => ?_
    have l : ((min (r a) (r (a + 1)) : ℕ) : ℝ) ≤ r (a + e) := Nat.cast_le.2 (by fin_cases e; exacts [min_le_left _ _, min_le_right _ _])
    have u : (r (a + e) : ℝ) * (2 * entry G.hs (a + e)) ≤ unitSide * (entry G.xs (a + e) + entry G.ys (a + e)) := by exact_mod_cast Nat.div_mul_le_self ..
    have := mul_le_mul_of_nonneg_right l (h.len_pos ha e).le
    simp only [dot, ends', re, ray, len, mul_one, Int.cast_natCast] at *; linarith
  simp only [dot, dir, mul_one] at h3
  have h4 : (halfBox : ℝ) ≤ G.reach a + (min (r a) (r (a + 1)) : ℕ) := by exact_mod_cast le_tsub_add
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := _root_.wall hA
  have := le_abs_self (cos θ); have := le_abs_self (sin θ)
  simp only [Prod.fst_add, Prod.snd_add] at w1 w2 w3 w4
  refine (hull_rect (by simp) (by simp)).2 ?_
  simp only [scale]; push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- the bounds of a region allow all points between its corners -/
theorem hull_allows {V : List (ℤ × ℤ)} (hV : G.fine V = true) {c : Prop} {x : ℝ × ℝ} (hx : c → Hull V x) : G.Allows c (G.hull V) x := by
  suffices H : ∃ n, G.Lanes (G.hull V) n ∧ ∀ l < G.W, n l ≤ 2 * G.M + 1 ∧ ∀ v ∈ V, n l + dot (G.U l) (re v) ≤ G.M by
    obtain ⟨n, hn, rn⟩ := H
    refine ⟨n, hn, fun l hl => ⟨(rn l hl).1, fun hc => ?_⟩⟩
    have := hx hc (G.U l).1 (G.U l).2 (G.M - n l) fun v hv => by have := (rn l hl).2 v hv; simp only [dot, re] at this; linarith
    simp only [dot]; linarith
  clear hx
  induction V with
  | nil => exact ⟨_, const _, fun l _ => ⟨le_rfl, by simp⟩⟩
  | cons v V ih =>
    obtain ⟨hv, hV⟩ := (Bool.and_eq_true ..).mp hV
    obtain ⟨n, hn, rn⟩ := ih hV
    obtain ⟨r, hr, rr⟩ := h.row (G.code v)
    have cast {n : ℕ} {a : ℤ} (h : n = a + 2 ^ G.t) : (n : ℝ) - 2 ^ G.t = a := by rw [← Int.cast_natCast, h]; push_cast; ring
    have e : G.pt (G.code v) = re v := have := of_decide_eq_true hv; Prod.ext (cast this.1) (cast this.2)
    have := h.M2
    refine ⟨_, hn.lower hr all_marks fun l hl => ⟨by have := (rn l hl).1; omega, by have := (rr l hl).1; omega⟩, fun l hl => ?_⟩
    have r1 := (rr l hl).2; have := min_le_left (n l : ℝ) (r l); have := min_le_right (n l : ℝ) (r l); rw [e] at r1
    simp only [ite_true, Nat.cast_min, List.forall_mem_cons]
    exact ⟨(min_le_left ..).trans (rn l hl).1, by linarith, fun w hw => by linarith [(rn l hl).2 w hw]⟩

omit h in
theorem live_has {P : Place} {a N n : ℕ} : (G.live P n).Has a N ↔
    (a < n ∧ (P.arcs.any fun w => !before w.2 (G.ray a) && !before (G.ray (a + 1)) w.1) = true) ∧ N = G.raise G.all (G.hull (G.walls a)) (G.hull P.corners) := by
  induction n with
  | zero => simp [Grid.live, Bins.Has]
  | succ n ih => rw [Grid.live]; cases e : P.arcs.any fun w => !before w.2 (G.ray n) && !before (G.ray (n + 1)) w.1 <;> grind [Bins.Has]

/-- **The first regions are right** for every square of `P` in the box. -/
theorem first_good {P : Place} {b : Bins} {cs : List Caps} (hP : G.starts P b cs = true) {x : ℝ × ℝ} {θ : ℝ} (hx : P.Has x θ)
    (hA : square (x + (4.6756 / 2, 4.6756 / 2)) θ ⊆ Set.Icc 0 4.6756 ×ˢ Set.Icc 0 4.6756) : ∃ a < G.K, G.InBin a θ ∧ G.Good b a (scale x) := by
  obtain ⟨hs, w, hw, φ, e, h0, hθ⟩ := hx
  simp only [starts, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hP
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP.resolve_left (List.ne_nil_of_mem hw)
  obtain ⟨⟨w1, w2⟩, w3⟩ := h1 w hw
  obtain ⟨-, w4, w5⟩ := before_iff.1 w1; obtain ⟨w6, -, w7⟩ := before_iff.1 w3
  have w2 : tilt (re w.1) < tilt (re w.2) := not_le.1 fun h => by rw [before_iff.2 ⟨w6, w4, h⟩] at w2; exact Bool.noConfusion w2
  obtain ⟨a, ha, a1, a2, a3⟩ := h.cover (by simpa [tilt, re] using w5) w2 (by simpa [tilt, re] using w7) hθ
  have hb : G.InBin a θ := ⟨φ, e, h0, a3⟩
  have meets : (P.arcs.any fun w => !before w.2 (G.ray a) && !before (G.ray (a + 1)) w.1) = true := List.any_eq_true.2 ⟨w, hw, by
    rw [Bool.eq_false_iff.2 fun h => a1.not_ge (before_iff.1 h).2.2, Bool.eq_false_iff.2 fun h => a2.not_ge (before_iff.1 h).2.2]; rfl⟩
  obtain ⟨r, e, hr⟩ := h.bins (fun _ => h.foe_none ha) cs (G.live P G.K) .nil ⟨_, .inl (live_has.2 ⟨⟨ha, meets⟩, rfl⟩)⟩ (fun a' N hN => by
    obtain ⟨⟨ha', -⟩, rfl⟩ := live_has.1 (hN.resolve_right id)
    obtain ⟨n, hn, rn⟩ := h.hull_allows (h.fine a' ha') fun e : a' = a => e ▸ h.walls ha hb hA
    exact ⟨ha', h.raise (h.hull_allows h2 fun _ => hs) all_marks hn fun l hl => ⟨(rn l hl).1, fun hc _ => (rn l hl).2 hc⟩⟩) h3
  exact ⟨a, ha, hb, of_decide_eq_true e ▸ hr⟩

/-! ### The last regions -/
/-- **The end test is right**: a square in a live bin that passes it is in the place `P`. -/
theorem kept {P : Place} {a N : ℕ} (hk : G.keeps P a N = true) {x : ℝ × ℝ} {θ : ℝ} (hb : G.InBin a θ) {c : Prop} (hc : c)
    (hN : G.Allows c N (scale x)) : P.Has x θ := by
  simp only [keeps, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨w, hw, w1, w2⟩, ⟨e, o1, o2⟩, hk⟩ := hk
  obtain ⟨φ, eA, h0, hθ⟩ := hb
  refine ⟨?_, w, hw, φ, eA, h0, (before_iff.1 w1).2.2.trans hθ.1, hθ.2.trans (before_iff.1 w2).2.2⟩
  obtain ⟨n, hn, rn⟩ := hN
  -- the bound in the direction `j` quarter turns after `(0, 1)`
  have go (j : ℕ) (hj : j < 4) (c : ℤ) (hk : (G.M : ℤ) ≤ G.num N (j * G.K) + c) : dot (re (quart (j + 1) (1, 0))) (scale x) ≤ c := by
    have hl : j * G.K < G.W := Nat.mul_lt_mul_of_pos_right hj h.K0
    have h1 := (rn _ hl).2 hc
    rw [U, vec, Nat.mul_div_cancel _ h.K0, Nat.mul_mod_left, h.first] at h1
    rw [hn.num (fun l hl => (rn l hl).1.trans_lt (h.M2.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))) hl] at hk
    have hk : (G.M : ℝ) ≤ n (j * G.K) + c := by exact_mod_cast hk
    linarith
  simp only [List.zipIdx, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  have t := go 0 (by omega) _ hk.1; have l := go 1 (by omega) _ hk.2.1; have d := go 2 (by omega) _ hk.2.2.1; have r := go 3 (by omega) _ hk.2.2.2
  simp [quart, dot, re] at t l d r
  rw [e]; exact (hull_rect o1 o2).2 ⟨⟨l, r⟩, d, t⟩
end Ok
end Grid
open Grid

/-- the squares `f c` are where `P c` says, for the places `c` in `mask`; centres are measured from the middle of the box -/
def Placed (P : ℕ → Place) (mask : ℕ) {n : ℕ} (f : ℕ → Fin n) (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  ∀ c < maxPlaces, mask.testBit c → (P c).Has (z (f c)) (θ (f c))

section
variable {G : Grid} {cells : List Bins} {P : ℕ → Place} {cuts : ℕ → List Caps} {mask : ℕ} {n : ℕ}
  {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {f : ℕ → Fin n}
  -- the grid and the first regions pass the finite tests; a packing in the box of side 4.6756; different squares in different places
  (hG : G.Ok) (hP : G.Start cells P cuts) (hz : IsPacking 4.6756 (fun i => z i + (4.6756 / 2, 4.6756 / 2)) θ)
  (hf : ∀ c < maxPlaces, mask.testBit c → ∀ c' < maxPlaces, mask.testBit c' → f c = f c' → c = c')
include hG hP hz hf

/-- **Soundness.** If a certificate leads from the places `P` to regions that `e` accepts, and the squares are in these places, then `e` accepts
some regions that hold them. -/
theorem Leads.sound {e : St → Bool} (h : Leads G mask e cells) (hp : Placed P mask f z θ) :
    ∃ s, e s = true ∧ ∀ c < maxPlaces, mask.testBit c → ∃ a, G.InBin a (θ (f c)) ∧ G.Good (s c).bins a (scale (z (f c))) := by
  have : ∀ c, ∃ a, c < maxPlaces ∧ mask.testBit c → a < G.K ∧ G.InBin a (θ (f c)) ∧ G.Good (nth .nil cells c) a (scale (z (f c))) := fun c => by
    by_cases hc : c < maxPlaces ∧ mask.testBit c
    · obtain ⟨a, ha⟩ := hG.first_good (hP c hc.1) (hp c hc.1 hc.2) (hz.1 _); exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose a ha using this
  obtain ⟨s, h1, h2⟩ := hG.leads (b := a) (p := fun c => scale (z (f c))) (fun c hc => (ha c hc).1)
    (fun i j hi hj hne => hG.apart (ha i hi).1 (ha j hj).1 (hz.2 _ _ fun e => hne (hf _ hj.1 hj.2 _ hi.1 hi.2 e.symm)) (ha i hi).2.1 (ha j hj).2.1) h
    fun c hc => (ha c hc).2.2
  refine ⟨s, h1, fun c hc hm => ⟨a c, (ha c ⟨hc, hm⟩).2.1, ?_⟩⟩
  obtain ⟨r, e, hr⟩ := ((h2 c).resolve_right fun h => h.1 ⟨hc, hm⟩).2
  rw [e]; exact hr

/-- **From places to places.** If the end test asks for the places `Q`, the squares are there. -/
theorem Leads.placed {Q : ℕ → Place} (h : Leads G mask (G.inside Q) cells) (hp : Placed P mask f z θ) : Placed Q mask f z θ := by
  intro c hc hm
  obtain ⟨s, h1, h2⟩ := h.sound hG hP hz hf hp
  obtain ⟨a, hb, ⟨N, hN⟩, hg⟩ := h2 c hc hm
  exact hG.kept (Bins.all_has (List.all_eq_true.1 h1 c (List.mem_range.2 hc)) hN) hb rfl (hg a N hN).2

/-- **Exclusion.** If no regions are left, no packing has squares in these places. -/
theorem Leads.never (h : Leads G mask (fun _ => false) cells) : ¬ Placed P mask f z θ :=
  fun hp => let ⟨_, h1, _⟩ := h.sound hG hP hz hf hp; Bool.false_ne_true h1
end
