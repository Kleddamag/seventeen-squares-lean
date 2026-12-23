import Seventeen.Bidwell.Numbers

/-! Bidwell's packing exists. All seventeen squares are given by formulas in the numbers of `endpoint`. The formulas are
those of DrTorkal (MIT licence), who gives a whole family of packings at Bidwell's side; here the three loose squares
of that family lie a little apart from their neighbours. For 116 of the 136 pairs the kernel finds a separating side in
ball arithmetic; the other 20 touch. Five of these contacts are the five equations of `endpoint`, the others hold for
all angles. -/
open Real Ball
open Set (Icc)

namespace Upper

/-! ### The squares -/

/-- Cosine and sine of the two angles, two gaps, the side of the box. -/
structure Num (R : Type*) where
  (c s d e Y X L : R)

section
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [OfScientific R] (w : Num R)

/-- Ten upright squares counterclockwise from the lower left corner, six turned by the first angle, one by the second.
The last four are upright and stand for the walls: they lie outside the box, left, below, right and above. -/
def Num.dir (i : Fin 21) : R × R :=
  if i < 10 ∨ 16 < i then (1.0, 0.0) else if i < 16 then (w.c, w.s) else (w.d, w.e)

/-- The centres, each in the frame turned with its square. -/
def Num.pos : Fin 21 → R × R :=
  let ⟨c, s, d, e, Y, X, L⟩ := w
  ![(0.5, 0.5), (1.5, 0.5), (L - 1.5 - Y, 0.5), (L - 0.5, 0.5), (L - 0.5, 1.5 + X), (L - 0.5, L - 0.5),
    (1.5, L - 0.5), (0.5, L - 0.5), (0.5, L - 1.5), (0.5, 1.52),
    (2.0 * c + s * L + (c * c - s * s) * 0.5, c * L - 2.0 * s - c * s - 0.5),
    (2.0 * c + s + 2.5, c * L - 2.0 * s - c * s - 1.5), (2.0 * c + s + 1.5, c * (L - 1.0) - 2.0 * s - 1.5),
    (3.6, c * (L - 1.0) - 2.0 * s - 0.5), (2.58, c * (L - 2.0) - s - 0.5), (2.0 * c + s + 0.5, c * (L - 2.0) - s - 1.5),
    (d * (L - 1.0) + e - 0.5, d * (X + 1.0) - e * (L - 1.0) - 0.5),
    (-0.5, 0.0), (0.0, -0.5), (L + 0.5, 0.0), (0.0, L + 0.5)]

def Num.centre (i : Fin 21) : R × R :=
  let (x, y) := w.pos i
  let (c, s) := w.dir i
  (x * c - y * s, x * s + y * c)
end

/-- `(i, j, k)`: the side `k` of the square `i` touches the square `j`. -/
def touching : List (Fin 21 × Fin 21 × Fin 4) :=
  [(0, 1, 0), (6, 10, 0), (7, 6, 0), (8, 6, 0), (8, 7, 1), (11, 4, 3), (11, 5, 0), (11, 10, 1), (12, 11, 0),
    (12, 16, 3), (13, 6, 1), (13, 12, 3), (14, 8, 1), (15, 1, 2), (15, 2, 3), (15, 12, 0), (15, 14, 1), (16, 2, 3),
    (16, 3, 0), (16, 4, 1), (17, 0, 0), (17, 7, 0), (17, 8, 0), (17, 9, 0), (18, 0, 1), (18, 1, 1), (18, 2, 1),
    (18, 3, 1), (19, 3, 2), (19, 4, 2), (19, 5, 2), (20, 5, 3), (20, 6, 3), (20, 7, 3), (20, 10, 3)]

/-! ### The test -/

/-- The numbers, enclosed. -/
def W : Num Ball := ⟨ends 0.768228 0.768229, ends 0.640176 0.640177, ends 0.802569 0.80257,
  ends (-0.596559) (-0.596558),
  ends 0.56206 0.56208, ends 0.8282 0.82821, ends 4.67552 4.67554⟩

/-- The side `k` of the square `i` separates it from the square `j`: they touch there, or the enclosures show it. -/
def Apart (i j : Fin 21) (k : Fin 4) : Prop :=
  let D := dot (turn k (W.dir i)) (W.centre j - W.centre i)
  let p := dot (W.dir i) (W.dir j)
  let q := cross (W.dir i) (W.dir j)
  (i, j, k) ∈ touching ∨ 1 + (|p.m| + p.r) + (|q.m| + q.r) ≤ 2 * (D.m - D.r)
instance (i j k) : Decidable (Apart i j k) := by unfold Apart; infer_instance

theorem pairs : ∀ i j : Fin 21, i < j → j < 17 → ∃ k, Apart i j k ∨ Apart j i k := by decide +kernel
theorem walls : ∀ i : Fin 21, i < 17 → ∀ k : Fin 4, Apart (k.natAdd 17) i k := by decide +kernel

/-- The touching pairs do touch: up to `cs` and `de` this is linear in `h1` to `h5`. -/
theorem touch {c s d e X Y L : ℝ} (hc : 0 < c) (hs : 0 < s) (hd : 0 < d) (he : e < 0) (h0 : 0 < c * d + s * e)
    (cs : c ^ 2 + s ^ 2 = 1) (de : d ^ 2 + e ^ 2 = 1) (h1 : c * (L - 2 - X) + s * (L - 3) = 2 + s * c)
    (h2 : c * (L - 3) + s * (L - 3 - Y) = 2) (h3 : d * X - e * Y = 1)
    (h4 : 2 + (c * d + s * e) + (s * d - c * e) = c * (L - 2) + s * (L - 3) - (c * d + s * e) * (e * Y))
    (h5 : s * (L - 2) + c * (L - 3) = 3) {w : Num ℝ}
    (hw : w = ⟨c, s, d, e, Y, X, L⟩) {i j k} (h : (i, j, k) ∈ touching) :
    width (w.dir i) (w.dir j) ≤ dot (turn k (w.dir i)) (w.centre j - w.centre i) := by
  subst hw
  have h6 : c * e - s * d < 0 := by linarith [mul_pos hc (neg_pos.2 he), mul_pos hs hd]
  have C (x) : x * (c ^ 2 + s ^ 2) = x := by rw [cs, mul_one]
  have D (x) : x * (d ^ 2 + e ^ 2) = x := by rw [de, mul_one]
  fin_cases h <;> simp only [Num.centre, Num.pos, Matrix.cons_val] <;> norm_num [Num.dir, dot, cross, turn, width,
    abs_of_pos, abs_of_neg, hc, hs, hd, he, ← sq, mul_comm s c, h0, h6, cs] <;> linarith [C c, C s, C L, C (c * L),
    C (c * s), D d, D e, D s, D c, D (d * L), D (e * L), D (d * X), D (s * L), congrArg (c * d * ·) h3,
    congrArg (s * e * ·) h3]

/-- The enclosures of the numbers are correct, so the numeric part of the test is. -/
theorem far {w : Num ℝ} (hc : w.c ∈ W.c) (hs : w.s ∈ W.s) (hd : w.d ∈ W.d) (he : w.e ∈ W.e) (hY : w.Y ∈ W.Y)
    (hX : w.X ∈ W.X) (hL : w.L ∈ W.L) {i j k} (h : Apart i j k) (ht : (i, j, k) ∉ touching) :
    width (w.dir i) (w.dir j) ≤ dot (turn k (w.dir i)) (w.centre j - w.centre i) := by
  have hu (i) : In (w.dir i) (W.dir i) := by
    unfold Num.dir
    split_ifs <;> constructor <;> enclose
  have hz (i) : In (w.centre i) (W.centre i) := by
    obtain ⟨hx, hy⟩ : In (w.pos i) (W.pos i) := by
      fin_cases i <;> refine ⟨?_, ?_⟩ <;>
        simp only [Num.pos, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> enclose
    obtain ⟨hc, hs⟩ := hu i
    constructor <;> simp only [Num.centre] <;> enclose
  have hD := abs_le.1 (((hu i).turn k).dot ((hz j).sub (hz i)) :)
  have hp : |_ - _| ≤ _ := (hu i).dot (hu j)
  have hq : |_ - _| ≤ _ := (hu i).cross (hu j)
  have h := (Rat.cast_le (K := ℝ)).2 (h.resolve_left ht)
  push_cast at h
  rw [width]
  linarith [(abs_sub_abs_le_abs_sub _ _).trans hp, (abs_sub_abs_le_abs_sub _ _).trans hq]

theorem packs {a b L : ℝ} (h : Bidwell a b L) : Packs 17 L := by
  obtain ⟨θ, φ, X, Y, ⟨hc, hs⟩, ⟨hd, he⟩, hL, hX, hY, h1, h2, h3, h4, h5⟩ := endpoint h
  rw [cos_sub, sin_sub] at h4
  let w : Num ℝ := ⟨cos θ, sin θ, cos φ, sin φ, Y, X, L⟩
  let θs (i : Fin 21) : ℝ := if i < 10 ∨ 16 < i then 0 else if i < 16 then θ else φ
  have hw (i) : w.dir i = dir (θs i) := by unfold Num.dir θs; split_ifs <;> norm_num [dir, w]
  have key {i j k} (h : Apart i j k) :
      width (dir (θs i)) (dir (θs j)) ≤ dot (turn k (dir (θs i))) (w.centre j - w.centre i) := by
    rw [← hw, ← hw]
    by_cases h' : (i, j, k) ∈ touching
    · exact touch (pos hc) (pos hs) (pos hd) (neg_pos.1 (pos (mem_neg he)))
        (pos (mem_add (mem_mul hc hd) (mem_mul hs he))) (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq φ)
        h1 h2 h3 h4 h5 rfl h'
    · exact far (w := w) hc hs hd he hY hX hL h h'
  refine ⟨fun i => w.centre (i.castLE (by decide)), fun i => θs (i.castLE (by decide)), fun i => ?_, fun i j hij => ?_⟩
  · intro p hp
    have h (k) := key (walls (i.castLE (by decide)) (by simp [Fin.lt_def]) k)
    have h' (k) := (abs_le.1 (abs_dot_le hp (turn k (dir 0)))).1
    have e (k : Fin 4) : θs (k.natAdd 17) = 0 := by fin_cases k <;> rfl
    simp only [e, width_turn] at h h'
    have h (k) := add_le_add (h k) (h' k)
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at h
    norm_num [Num.centre, Num.pos, Num.dir, dot, turn, dir, w] at h
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · wlog h : i < j generalizing i j
    · exact (this j i hij.symm (hij.lt_or_gt.resolve_left h)).symm
    obtain ⟨k, hk | hk⟩ := pairs (i.castLE (by decide)) (j.castLE (by decide)) h (by simp [Fin.lt_def])
    exacts [disjoint_of_width (key hk), (disjoint_of_width (key hk)).symm]

/-! ### The numbers exist -/

/-- The two equations of `Bidwell` without denominators. -/
def first (a b : ℝ) : ℝ := b * (1 - a) * (1 - a) * (1 + a) * (1 + a * a) + 2 * a * (1 - a) * (1 - b * b)
  - a * (1 + a) * (1 + a * a) * (1 + b * b)
def second (a b : ℝ) : ℝ := (1 - a) * (1 + a) * (1 + a * a) * (1 + b * b) * (1 + b * b)
  - (a * (1 - b * b) + b * (1 - a * a)) * (1 + a * a) * (1 + a) * (1 + b * b)
  - (1 - b * b) * (1 - a) * ((1 - a * a) * (1 - b * b) - 4 * a * b)

/-- A curve `K` over an interval `I` that meets every vertical line once is connected, so a continuous `q` that changes
its sign on `K` has a zero there. -/
theorem zero_on_curve {K : Set (ℝ × ℝ)} {I : Set ℝ} (hK : IsCompact K) (hI : IsPreconnected I) (over : ∀ x ∈ K, x.1 ∈ I)
    (onto : I ⊆ Prod.fst '' K) (inj : K.InjOn Prod.fst) {q : ℝ × ℝ → ℝ} (hq : Continuous q) {x y : ℝ × ℝ} (hx : x ∈ K)
    (hy : y ∈ K) (h : 0 ∈ Icc (q x) (q y)) : ∃ x ∈ K, q x = 0 := by
  have := isCompact_iff_compactSpace.1 hK
  have c := hI.preimage_of_isClosedMap (f := fun x : K => x.1.1) (fun x y e => Subtype.ext (inj x.2 y.2 e))
    (Continuous.isClosedMap (by fun_prop)) fun a h => have ⟨x, hx, e⟩ := onto h; ⟨⟨x, hx⟩, e⟩
  obtain ⟨z, -, e⟩ := c.intermediate_value (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (over x hx) (over y hy)
    (hq.comp continuous_subtype_val).continuousOn h
  exact ⟨z, z.2, e⟩

/-- The numbers exist: `first a b = 0` is such a curve, and `second` changes its sign on it. Ball arithmetic gives all
signs. -/
theorem exists_bidwell : ∃ a b L, Bidwell a b L := by
  have cross {a : ℝ} {l r : ℚ} (h : l ≤ r) (hl : 0 < first a l) (hr : 0 < -first a r) :
      ∃ b ∈ Icc (l : ℝ) r, first a b = 0 :=
    intermediate_value_Icc' (by exact_mod_cast h) (by unfold first; fun_prop) ⟨by linarith, hl.le⟩
  -- the points of the curve at both ends
  obtain ⟨b₀, h₀, e₀⟩ := cross (a := (0.3620438933143 : ℚ)) (l := 0.33094867472392) (r := 0.33094867472393)
    (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
  obtain ⟨b₁, h₁, e₁⟩ := cross (a := (0.3620438933144 : ℚ)) (l := 0.33094867471884) (r := 0.33094867471885)
    (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
  have := mem_ends h₀
  have := mem_ends h₁
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, h1⟩, h2⟩ := zero_on_curve (q := fun x => second x.1 x.2) (x := (_, b₁)) (y := (_, b₀))
    (K := Icc ((0.3620438933143 : ℚ) : ℝ) (0.3620438933144 : ℚ) ×ˢ
      Icc ((0.3309486747 : ℚ) : ℝ) (0.3309486748 : ℚ) ∩ {x | first x.1 x.2 = 0})
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (by unfold first; fun_prop) continuous_const))
    isPreconnected_Icc (fun x h => h.1.1)
    (fun a h => have := mem_ends h
      have ⟨b, hb, e⟩ := cross (by norm_num) (pos (by unfold first; enclose)) (pos (by unfold first; enclose))
      ⟨(a, b), ⟨⟨h, hb⟩, e⟩, rfl⟩)
    (by
      rintro ⟨a, b⟩ ⟨⟨h, hb⟩, e⟩ ⟨_, b'⟩ ⟨⟨-, hb'⟩, e'⟩ rfl
      have := mem_ends h; have := mem_ends hb; have := mem_ends hb'
      have e : (b - b') * ((b + b') * (2 * a * (1 - a) + a * (1 + a) * (1 + a * a))
          - (1 - a) * (1 - a) * (1 + a) * (1 + a * a)) = 0 := by
        simp only [Set.mem_ofPred_eq, first] at e e'; linear_combination e' - e
      rw [sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (pos (by enclose)).ne')])
    (by unfold second; fun_prop) ⟨⟨by norm_num, by norm_num at h₁ ⊢; constructor <;> linarith⟩, e₁⟩
    ⟨⟨by norm_num, by norm_num at h₀ ⊢; constructor <;> linarith⟩, e₀⟩
    ⟨(neg_pos.1 (pos (by unfold second; enclose))).le, (pos (by unfold second; enclose)).le⟩
  norm_num at ha hb
  have a0 : 0 < a := by linarith [ha.1]
  have a1 : 0 < 1 - a := by linarith [ha.2]
  have a2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  refine ⟨a, b, _, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, ?_, rfl⟩
  · rw [← sub_eq_zero, ← zero_div (a * (1 + a) * (1 + a ^ 2) * (1 + b ^ 2)), ← h1]
    simp only [first]; field_simp; ring
  · rw [← sub_eq_zero, ← zero_div ((1 + a ^ 2) ^ 2 * (1 + a) * (1 + b ^ 2) ^ 2 / 2), ← h2]
    simp only [second]; field_simp; ring
end Upper

/-- Bidwell's packing exists. -/
theorem upper : ∃ a b L, Bidwell a b L ∧ Packs 17 L :=
  let ⟨a, b, L, h⟩ := Upper.exists_bidwell
  ⟨a, b, L, h, Upper.packs h⟩
