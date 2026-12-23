import Seventeen.AllBest
import Seventeen.Bidwell.Numbers

/-! Every allowed choice is a packing. The formulas are those of `AllBest`, written so that ball arithmetic can read them too. For most
pairs the kernel finds one side that separates them for all choices at once; this needs only crude ranges. The others touch, or need
the exact form of a condition in `Choice.Ok`: these are listed in `touching` and `loose`. -/
open Real Ball
open Set (Icc)

namespace Family

/-! ### The squares -/

/-- Cosine and sine of the two angles, two gaps, the side of the box; then the free choices, with cosine and sine of the tilt of `O`. -/
structure Num (R : Type*) where
  (c s d e X Y L l m t x y k r : R)

section
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [OfScientific R]

/-- The point with the coordinates `x`, `y` in the frame with direction `u`. -/
def turned (u : R × R) (x y : R) : R × R := (x * u.1 - y * u.2, x * u.2 + y * u.1)

variable (w : Num R)

/-- The directions, in the order of `AllBest`. The last four squares are upright and stand for the walls: they lie outside the box, left,
below, right and above. -/
def Num.dir (i : Fin 21) : R × R :=
  if i < 9 ∨ 16 < i then (1.0, 0.0) else if i = 9 then (w.k, w.r) else if i < 16 then (w.c, w.s) else (w.d, w.e)

/-- The centres. -/
def Num.centre : Fin 21 → R × R :=
  let ⟨c, s, d, e, X, Y, L, l, m, t, x, y, _, _⟩ := w
  let A := 2.0 * c + s * L + (c * c - s * s) * 0.5
  ![(0.5, 0.5 + t), (1.5, 0.5), (L - 1.5 - Y, 0.5), (L - 0.5, 0.5), (L - 0.5, 1.5 + X), (L - 0.5, L - 0.5),
    (1.5, L - 0.5), (0.5, L - 0.5), (0.5, L - 1.5), (x, y),
    turned (c, s) A (c * L - 2.0 * s - c * s - 0.5), turned (c, s) (2.0 * c + s + 2.5) (c * L - 2.0 * s - c * s - 1.5),
    turned (c, s) (2.0 * c + s + 1.5) (c * (L - 1.0) - 2.0 * s - 1.5), turned (c, s) (A - 1.0 - l) (c * (L - 1.0) - 2.0 * s - 0.5),
    turned (c, s) (A - 2.0 - l - m) (c * (L - 2.0) - s - 0.5), turned (c, s) (2.0 * c + s + 0.5) (c * (L - 2.0) - s - 1.5),
    turned (d, e) (d * (L - 1.0) + e - 0.5) (d * (1.0 + X) - e * (L - 1.0) - 0.5),
    (-0.5, 0.0), (0.0, -0.5), (L + 0.5, 0.0), (0.0, L + 0.5)]
end

/-- The side `k` of the square `i` separates it from the square `j`. -/
def Num.Sep (w : Num ℝ) (i j : Fin 21) (k : Fin 4) : Prop :=
  width (w.dir i) (w.dir j) ≤ dot (turn k (w.dir i)) (w.centre j - w.centre i)

/-- `(i, j, k)`: the side `k` of the square `i` separates it from `j`, by an equation or an inequality that enclosures don't show. -/
def touching : List (Fin 21 × Fin 21 × Fin 4) :=
  [(6, 10, 0), (8, 7, 1), (11, 4, 3), (11, 5, 0), (11, 10, 1), (12, 11, 0), (12, 16, 3), (13, 6, 1), (13, 10, 0), (13, 12, 3),
    (14, 0, 2), (14, 8, 1), (14, 13, 0), (15, 1, 2), (15, 2, 3), (15, 12, 0), (15, 13, 1), (15, 14, 1), (16, 2, 3), (16, 3, 0),
    (16, 4, 1), (19, 3, 2), (19, 4, 2), (19, 5, 2), (20, 5, 3), (20, 6, 3), (20, 7, 3), (20, 10, 3)]

/-- The same for `O`, whose width along a side depends on its tilt. -/
def loose : List (Fin 21 × Fin 21 × Fin 4) :=
  [(1, 9, 1), (8, 9, 3), (12, 9, 2), (13, 9, 2), (14, 9, 2), (15, 9, 2), (17, 9, 0), (18, 9, 1)]

/-! ### The test -/

/-- The numbers, enclosed. -/
abbrev W : Num Ball := ⟨ends 0.768228 0.768229, ends 0.640176 0.640177, ends 0.802569 0.80257, ends (-0.596559) (-0.596558),
  ends 0.8282 0.82821, ends 0.56206 0.56208, ends 4.67552 4.67554, ends 0 0.28, ends 0 0.28, ends 0 0.44, ends 0.5 1, ends 1.5 2,
  ends 0 1, ends (-1) 1⟩

/-- The side `k` of the square `i` separates it from the square `j`: this is in the lists, or the enclosures show it. -/
def Apart (i j : Fin 21) (k : Fin 4) : Prop :=
  let D := dot (turn k (W.dir i)) (W.centre j - W.centre i)
  let p := dot (W.dir i) (W.dir j)
  let q := cross (W.dir i) (W.dir j)
  (i, j, k) ∈ touching ∨ (i, j, k) ∈ loose ∨ 1 + (|p.m| + p.r) + (|q.m| + q.r) ≤ 2 * (D.m - D.r)
instance (i j k) : Decidable (Apart i j k) := by unfold Apart; infer_instance

/-- Only for `SE` and `O` the side depends on the choice. -/
theorem pairs : ∀ i j : Fin 17, i < j → (i = 0 ∧ j = 9) ∨
    ∃ k, Apart (i.castAdd 4) (j.castAdd 4) k ∨ Apart (j.castAdd 4) (i.castAdd 4) k := by decide +kernel
theorem walls : ∀ (i : Fin 17) (k : Fin 4), Apart (k.natAdd 17) (i.castAdd 4) k := by decide +kernel

/-! ### The free choices -/

/-- What is known about the numbers of an allowed choice: Bidwell's numbers and the conditions of `Choice.Ok`. -/
structure Num.Good (w : Num ℝ) : Prop where
  (n : Endpoint w.c w.s w.d w.e w.X w.Y w.L)
  (cs : w.c ^ 2 + w.s ^ 2 = 1) (de : w.d ^ 2 + w.e ^ 2 = 1) (kr : w.k ^ 2 + w.r ^ 2 = 1)
  (k0 : 0 < w.k) (rk : |w.r| ≤ w.k) (l0 : 0 ≤ w.l) (m0 : 0 ≤ w.m) (t0 : 0 ≤ w.t)
  (hx : (w.k + |w.r|) / 2 ≤ w.x) (hy : 1 + (w.k + |w.r|) / 2 ≤ w.y)
  (room : w.l + w.m + w.c * w.x + w.s * w.y + (w.c * w.k + w.s * w.r + |w.s * w.k - w.c * w.r|) / 2 ≤
    2 * w.c + w.s * w.L + (w.c * w.c - w.s * w.s) / 2 - 5 / 2)
  (below : w.t ≤ w.y - 1 - (w.k + |w.r|) / 2 + max 0 (-w.r / w.k) * max 0 (w.x - (w.k + |w.r|) / 2 + w.k - 1))

variable {w : Num ℝ}

/-- No width of a unit square is below 1. -/
theorem one_le {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (hu : 0 ≤ u) : 1 ≤ u + |v| := by
  nlinarith [abs_nonneg v, sq_abs v, mul_nonneg hu (abs_nonneg v)]

/-- `O` and the other tilted squares differ by at most a quarter turn. -/
theorem Num.Good.acute (h : w.Good) : 0 ≤ w.c * w.k + w.s * w.r := by
  nlinarith only [neg_abs_le w.r, pos (mem_sub h.n.ic h.n.is), pos h.n.is, pos h.n.ic, h.rk, h.k0]

/-- The free choices are in the enclosures, and two bounds are sharper. Of the tilt of `O` only `rk` is used, not how small it really is. -/
theorem Num.Good.ranges (h : w.Good) : (w.l ∈ W.l ∧ w.m ∈ W.m ∧ w.t ∈ W.t ∧ w.x ∈ W.x ∧ w.y ∈ W.y ∧ w.k ∈ W.k ∧ w.r ∈ W.r) ∧
    w.y + (w.k + |w.r|) / 2 ≤ 2.6 ∧ w.l + w.m + w.s * w.t + w.c + w.s ≤ 2.1 := by
  have q0 := h.acute
  obtain ⟨⟨hc, hs, hd, he, hX, hY, hL, h1, h2, h3, h4, h5⟩, cs, de, kr, k0, rk, l0, m0, t0, hx, hy, room, below⟩ := h
  have a := one_le kr k0.le
  have b := one_le (v := w.s * w.k - w.c * w.r) (by linear_combination kr + (w.k ^ 2 + w.r ^ 2) * cs) q0
  have hk : w.k ≤ 1 := by nlinarith only [kr, sq_nonneg w.r]
  have hr := abs_le.1 rk
  have tan : max 0 (-w.r / w.k) ≤ 1 := max_le zero_le_one ((div_le_one k0).2 (by linarith))
  have := mul_le_mul tan (max_le (by linarith) (by linarith) : max 0 (w.x - (w.k + |w.r|) / 2 + w.k - 1) ≤ w.x - (w.k + |w.r|) / 2)
    (le_max_left _ _) zero_le_one
  have K : 0 < 2.12 - (2 * w.c + w.s * w.L + (w.c * w.c - w.s * w.s) * 0.5 - 2.5) := pos (by enclose)
  have c1 : 0 < 0.77 - w.c := pos (by enclose)
  have s1 : 0 < 0.65 - w.s := pos (by enclose)
  have cx := mul_nonneg (pos (by enclose) : 0 < w.c - 0.768).le (show 0 ≤ w.x by linarith)
  have sy := mul_nonneg (pos (by enclose) : 0 < w.s - 0.64).le (show 0 ≤ w.y by linarith)
  have st := mul_nonneg s1.le t0
  refine ⟨⟨mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩,
    mem_ends ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The squares in the list do touch, or have the room they need: up to `cs` and `de` this is linear in the equations. -/
theorem Num.Good.touch (h : w.Good) {i j k} (hk : (i, j, k) ∈ touching) : w.Sep i j k := by
  obtain ⟨-, -, h6⟩ := h.ranges
  obtain ⟨⟨hc, hs, hd, he, hX, hY, hL, h1, h2, h3, h4, h5⟩, cs, de, kr, k0, rk, l0, m0, t0, hx, hy, room, below⟩ := h
  obtain ⟨c, s, d, e, X, Y, L, l, m, t, x, y, k', r⟩ := w
  dsimp only at *
  have K : 0 < 2 * c + s * L + (c * c - s * s) * 0.5 - 2.5 - 2.1 := pos (by enclose)
  have c0 := pos hc; have s0 := pos hs; have d0 := pos hd; have e0 := neg_pos.1 (pos (mem_neg he))
  have h7 : 0 < c * d + s * e := pos (by enclose)
  have h8 : c * e - s * d < 0 := neg_pos.1 (pos (by enclose))
  have h9 : 0 < c - s := pos (by enclose)
  have C (x) : x * (c ^ 2 + s ^ 2) = x := by rw [cs, mul_one]
  have D (x) : x * (d ^ 2 + e ^ 2) = x := by rw [de, mul_one]
  fin_cases hk <;> simp only [Num.Sep, Num.centre, turned, Matrix.cons_val] <;> norm_num [Num.dir, dot, cross, turn, width,
    abs_of_pos, abs_of_neg, c0, s0, d0, e0, ← sq, mul_comm s c, cs, abs_of_neg h8, abs_of_pos h7] <;>
    linarith [C c, C s, C L, C l, C m, C (c * L), C (c * s), C (s * L), C (c ^ 2), C (s ^ 2), D d, D e, D s, D c, D (d * L), D (e * L),
      D (d * X), D (s * L), congrArg (c * d * ·) h3, congrArg (s * e * ·) h3]

/-- The same for `O`: these are the conditions of `Choice.Ok`. -/
theorem Num.Good.loose (h : w.Good) {i j k} (hk : (i, j, k) ∈ loose) : w.Sep i j k := by
  obtain ⟨-, hU, -⟩ := h.ranges
  have q0 := h.acute
  obtain ⟨⟨hc, hs, -, -, -, -, hL, -⟩, cs, -, -, k0, -, l0, m0, -, hx, hy, room, -⟩ := h
  obtain ⟨c, s, d, e, X, Y, L, l, m, t, x, y, k', r⟩ := w
  dsimp only at *
  have F : 0 < 2 * c + s - (2 * c + s * L + (c * c - s * s) * 0.5 - 2.5) := pos (by enclose)
  have L0 : 0 < L - 4.6 := pos (by enclose)
  have C (x) : x * (c ^ 2 + s ^ 2) = x := by rw [cs, mul_one]
  rw [abs_sub_comm] at room
  fin_cases hk <;> simp only [Num.Sep, Num.centre, turned, Matrix.cons_val] <;> norm_num [Num.dir, dot, cross, turn, width,
    abs_of_pos k0, abs_of_nonneg q0] <;>
    linarith [C c, C s, C l, C m, C (s * L), C (c ^ 2), C (s ^ 2)]

/-- `SE` lies below `O`: the upper side of `SE` separates them, or, if the lowest corner of `O` lies beyond `SE`, the lower side of `O`. -/
theorem Num.Good.corner (h : w.Good) : w.Sep 0 9 1 ∨ w.Sep 9 0 3 := by
  obtain ⟨-, -, -, kr, k0, -, -, -, -, -, -, -, below⟩ := h
  obtain ⟨c, s, d, e, X, Y, L, l, m, t, x, y, k, r⟩ := w
  dsimp only at *
  norm_num [Num.Sep, Num.centre, Num.dir, dot, cross, turn, width, abs_of_pos k0]
  by_cases H : max 0 (-r / k) * max 0 (x - (k + |r|) / 2 + k - 1) = 0
  · left; linarith
  · right
    have p {a : ℝ} (h : max 0 a ≠ 0) : 0 < a := by by_contra! H; exact h (max_eq_left H)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 H
    have r0 := neg_pos.1 ((div_pos_iff_of_pos_right k0).1 (p h1))
    rw [max_eq_right (p h1).le, max_eq_right (p h2).le, abs_of_neg r0] at below
    have := mul_le_mul_of_nonneg_left below k0.le
    field_simp at this
    linarith [abs_of_neg r0]

/-- The enclosures of the numbers are correct, so the numeric part of the test is. -/
theorem Num.Good.far (h : w.Good) {i j k} (hk : Apart i j k) : w.Sep i j k := by
  rcases hk with hk | hk | hk
  · exact h.touch hk
  · exact h.loose hk
  obtain ⟨⟨hl, hm, ht, hx, hy, hk', hr⟩, -⟩ := h.ranges
  obtain ⟨⟨hc, hs, hd, he, hX, hY, hL, -⟩, -⟩ := h
  have hu (i) : In (w.dir i) (W.dir i) := by
    unfold Num.dir
    split_ifs <;> constructor <;> enclose
  have hz (i) : In (w.centre i) (W.centre i) := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;>
      simp only [Num.centre, turned, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> enclose
  have hD := abs_le.1 (((hu i).turn k).dot ((hz j).sub (hz i)) :)
  have hp : |_ - _| ≤ _ := (hu i).dot (hu j)
  have hq : |_ - _| ≤ _ := (hu i).cross (hu j)
  have h := (Rat.cast_le (K := ℝ)).2 hk
  push_cast at h
  rw [Num.Sep, width]
  linarith [(abs_sub_abs_le_abs_sub _ _).trans hp, (abs_sub_abs_le_abs_sub _ _).trans hq]
end Family

open Family in
/-- **Every allowed choice is a packing.** -/
theorem family {a b L : ℝ} (h : Bidwell a b L) (w : Choice) (hw : w.Ok (2 * arctan a) L) :
    IsPacking L (w.centre (2 * arctan a) (2 * arctan b) L) (w.angle (2 * arctan a) (2 * arctan b)) := by
  have n := endpoint h
  obtain ⟨hφ, hx, hy, l0, m0, room, t0, below⟩ := hw
  generalize 2 * arctan a = θ at *
  generalize 2 * arctan b = φ at *
  let N : Num ℝ := ⟨cos θ, sin θ, cos (-φ), sin (-φ), (1 - sin θ) * (1 + cos θ) / cos θ, (1 - sin θ) / sin θ, L, w.l, w.m, w.t, w.x, w.y,
    cos w.φ, sin w.φ⟩
  have rk : |sin w.φ| ≤ cos w.φ := by
    have := pi_pos
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), ← cos_abs, ← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg w.φ]) (by linarith [abs_nonneg w.φ]) (by linarith)
  have k0 : 0 < cos w.φ := cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hφ).1, pi_pos], by linarith [(abs_le.1 hφ).2, pi_pos]⟩
  rw [cos_sub, sin_sub, cos_two_mul'] at room
  rw [tan_neg, tan_eq_sin_div_cos, ← neg_div] at below
  have good : N.Good := ⟨n, cos_sq_add_sin_sq θ, cos_sq_add_sin_sq (-φ), cos_sq_add_sin_sq w.φ, k0, rk, l0, m0, t0, hx, hy,
    by simpa only [N, sq] using room, below⟩
  have hz (i : Fin 17) : w.centre θ φ L i = N.centre (i.castAdd 4) := by
    fin_cases i <;> simp [Choice.centre, Num.centre, turned, N, cos_two_mul'] <;> norm_num <;> ring_nf <;> simp
  have hu (i : Fin 17) : dir (w.angle θ φ i) = N.dir (i.castAdd 4) := by
    fin_cases i <;> norm_num [Choice.angle, Num.dir, dir, N]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · intro p hp
    have h (k) := good.far (walls i k)
    have h' (k) := (abs_le.1 (abs_dot_le hp (turn k (dir 0)))).1
    have e (k : Fin 4) : N.dir (k.natAdd 17) = dir 0 := by fin_cases k <;> norm_num [Num.dir, dir]
    simp only [Num.Sep, e, width_turn, hz, hu] at h h'
    have h (k) := add_le_add (h k) (h' k)
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at h
    norm_num [Num.centre, dot, turn, dir] at h
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · wlog h : i < j generalizing i j
    · exact (this j i hij.symm (hij.lt_or_gt.resolve_left h)).symm
    have apart (i j : Fin 17) {k} (h : N.Sep (i.castAdd 4) (j.castAdd 4) k) :=
      disjoint_of_width (by rwa [Num.Sep, ← hu, ← hu, ← hz, ← hz] at h)
    obtain ⟨rfl, rfl⟩ | ⟨k, hk | hk⟩ := pairs i j h
    · exact good.corner.elim (apart 0 9) fun h => (apart 9 0 h).symm
    · exact apart i j (good.far hk)
    · exact (apart j i (good.far hk)).symm
