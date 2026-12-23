import Seventeen.Cells.Cells
import Seventeen.Cells.TableBalls

/-! From impossible groups of cells to the table. No cell holds two of the 17 centres, so four of the 21 cells are
empty. A group is a set of cells, written as a number whose bit `c` stands for the cell `c`. The finite test `covers`
says that for any four cells some image of a group under the eight symmetries of the box avoids them all; so one of the
eight images of the packing has squares in all cells of that group. The only group that is possible is Bidwell's. -/
open Real Set

/-! ### Moving a packing -/

section
variable {n : ℕ} {S S' : ℝ} {z z' : Fin n → ℝ × ℝ} {θ θ' : Fin n → ℝ}

/-- If `φ` moves the box into the new box and the squares, with other numbers, to the new squares, these are a packing. -/
theorem IsPacking.map (h : IsPacking S z θ) (φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (hb : Icc 0 S ×ˢ Icc 0 S ⊆ φ ⁻¹' Icc 0 S' ×ˢ Icc 0 S') (e : Fin n ↪ Fin n)
    (hs : ∀ i, φ ⁻¹' square (z' i) (θ' i) = square (z (e i)) (θ (e i))) : IsPacking S' z' θ' := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [← φ.surjective.preimage_subset_preimage_iff, hs]; exact (h.1 _).trans hb
  · rw [← disjoint_preimage_iff φ.surjective, φ.preimage_interior, φ.preimage_interior, hs, hs]; exact h.2 _ _ (e.injective.ne hij)

/-- A packing stays one in the middle of a larger box. -/
theorem IsPacking.widen (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (hS : S ≤ S') :
    IsPacking S' (fun i => z i + (S' / 2, S' / 2)) θ := by
  refine h.map (.addRight ((S' - S) / 2, (S' - S) / 2)) (fun p hp => ?_) (.refl _) fun i => ?_
  · simp [-Icc_prod_Icc] at hp ⊢
    constructor <;> constructor <;> linarith
  · ext p
    simp only [square, mem_preimage, mem_ofPred_eq, Homeomorph.coe_addRight, Prod.fst_add, Prod.snd_add, Function.Embedding.refl_apply]
    ring_nf
end

/-! ### The eight symmetries of the box -/

/-- The mirrors `(x, y) ↦ (y, x)` and `(x, y) ↦ (L - x, y)` of the box `[0, L] × [0, L]`, for even and for odd `n`. -/
noncomputable def mirror (L : ℝ) (n : ℕ) : ℝ × ℝ ≃ₜ ℝ × ℝ := if n % 2 = 0 then .prodComm ℝ ℝ else (Homeomorph.subLeft L).prodCongr (.refl ℝ)
/-- The two mirrors by turns, `n` times: for `n < 8` these are all symmetries. With `L = 0` they act on points measured from the middle. -/
noncomputable def move (L : ℝ) : ℕ → ℝ × ℝ ≃ₜ ℝ × ℝ
  | 0 => .refl _
  | n + 1 => (move L n).trans (mirror L n)

theorem move_box (L : ℝ) : ∀ n, Icc 0 L ×ˢ Icc 0 L ⊆ move L n ⁻¹' Icc 0 L ×ˢ Icc 0 L
  | 0 => subset_rfl
  | n + 1 => (move_box L n).trans fun p hp => by
    simp only [move, mirror, mem_preimage, Homeomorph.trans_apply] at hp ⊢
    generalize move L n p = q at *
    split_ifs <;> simp [-Icc_prod_Icc] at hp ⊢ <;> constructor <;> constructor <;> linarith

theorem move_middle (L : ℝ) (p : ℝ × ℝ) : ∀ n, move L n (p + (L / 2, L / 2)) = move 0 n p + (L / 2, L / 2)
  | 0 => rfl
  | n + 1 => by
    simp only [move, mirror, Homeomorph.trans_apply, move_middle L p n]
    split_ifs <;> ext <;> simp; ring

/-- Each mirror changes the sign of the angles. -/
theorem move_square (L : ℝ) (x : ℝ × ℝ) (θ : ℝ) : ∀ n, move L n ⁻¹' square (move L n x) ((-1) ^ n * θ) = square x θ
  | 0 => by simp [move]
  | n + 1 => by
    rw [← move_square L x θ n]
    ext p
    simp only [move, mirror, mem_preimage, Homeomorph.trans_apply, square, mem_ofPred_eq, pow_succ, mul_neg_one, neg_mul, cos_neg, sin_neg]
    split_ifs
    · simp only [Homeomorph.coe_prodComm, Prod.fst_swap, Prod.snd_swap]
      rw [and_comm]; ring_nf
    · simp only [Homeomorph.coe_prodCongr, Prod.map, Homeomorph.coe_subLeft, Homeomorph.refl_apply, id]
      rw [← abs_neg]; ring_nf

theorem IsPacking.moved {n : ℕ} {L : ℝ} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (h : IsPacking L (fun i => z i + (L / 2, L / 2)) θ) (k : ℕ) :
    IsPacking L (fun i => move 0 k (z i) + (L / 2, L / 2)) fun i => (-1) ^ k * θ i :=
  h.map (move L k) (move_box L k) (.refl _) fun i => by rw [← move_middle, move_square]; rfl

namespace Cover
open Cells

/-- `z` are the centres of a packing in the box of side `S`, measured from the middle of the box. -/
def Centres (S : ℝ) (z : Fin 17 → ℝ × ℝ) : Prop := ∃ θ, IsPacking S (fun i => z i + (S / 2, S / 2)) θ

/-- `z` has a square `f c` in each cell `c` of `g`, always a different one. The cell `c` is the bit `c` of `g`. -/
def Has (g : ℕ) (z : Fin 17 → ℝ × ℝ) : Prop := ∃ f : ℕ → Fin 17, (∀ c < 21, g.testBit c → At c (z (f c))) ∧
  ∀ c < 21, g.testBit c → ∀ c' < 21, g.testBit c' → f c = f c' → c = c'

/-- What the symmetries do to a cell. -/
def walk : ℕ → Fin 21 → Fin 21
  | 0, c => c
  | n + 1, c => if n % 2 = 0 then swap (walk n c) else flip (walk n c)

theorem at_walk {c : Fin 21} {p : ℝ × ℝ} (h : At c p) : ∀ n, At (walk n c) (move 0 n p)
  | 0 => h
  | n + 1 => by
    simp only [walk, move, mirror, Homeomorph.trans_apply]; split_ifs
    exacts [(at_walk h n).swap, by simpa [Prod.map] using (at_walk h n).flip]

variable {S : ℝ} {z : Fin 17 → ℝ × ℝ}

theorem Centres.moved (h : Centres S z) (n : ℕ) : Centres S fun i => move 0 n (z i) := let ⟨_, h⟩ := h; ⟨_, h.moved n⟩

theorem Centres.le (h : Centres S z) (i : Fin 17) :
    |(z i).1| ≤ (S - 1) / 2 ∧ |(z i).2| ≤ (S - 1) / 2 := by
  obtain ⟨θ, h, -⟩ := h
  have h1 : 1 ≤ |cos (θ i)| + |sin (θ i)| := by
    nlinarith [abs_nonneg (cos (θ i)), abs_nonneg (sin (θ i)), sq_abs (cos (θ i)), sq_abs (sin (θ i)),
      cos_sq_add_sin_sq (θ i)]
  have hw := wall (h i)
  simp only [mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add] at hw
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### The finite test -/

/-- A pair `(g, n)` stands for an image of the group `g`: the cells that the symmetry `n` moves into `g`. Of the images
in `l` those that avoid the cell `c`: -/
def avoid (c : Fin 21) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.filter fun (g, n) => !g.testBit (walk n c)

/-- For any four cells some image of a group avoids them all. -/
def covers (gs : List ℕ) : Prop := ∀ a b, a < b → ∀ c, b < c → ∀ d, c < d →
  avoid d (avoid c (avoid b (avoid a (gs ×ˢ List.range 8)))) ≠ []
instance (gs : List ℕ) : Decidable (covers gs) := by unfold covers; infer_instance

/-! ### What the certificates have to show -/

/-- The cell `c` never holds two squares. -/
def Single (c : ℕ) : Prop := ∀ z, Centres 4.6756 z → ∀ i j, At c (z i) → At c (z j) → i = j
/-- No packing has squares in all cells of the group `g`. -/
def Impossible (g : ℕ) : Prop := ∀ z, Centres 4.6756 z → ¬ Has g z
/-- Bidwell's cells -/
def bidwell : ℕ := 1998842
/-- A packing with squares in Bidwell's cells is in the table, with suitable names `e` for its squares and other angles for the same squares. -/
def Captured : Prop := ∀ S ≤ 4.6756, ∀ z θ, IsPacking S (fun i => z i + (S / 2, S / 2)) θ → Has bidwell z →
  ∃ (e : Equiv.Perm (Fin 17)) (θ' : Fin 17 → ℝ), Fits middle (z ∘ e) θ' ∧ ∀ i x, square x (θ (e i)) = square x (θ' i)

/-- **The search is complete.** A symmetry moves every packing, with other numbers, to one in the table. -/
theorem search {groups : List ℕ} (single : ∀ c ∈ [0, 1, 9, 13, 17], Single c) (impossible : ∀ g ∈ groups, Impossible g)
    (captured : Captured) (test : covers (bidwell :: groups)) (hS : S ≤ 4.6756) {θ : Fin 17 → ℝ} (h : IsPacking S z θ) :
    ∃ n < 8, ∃ (e : Equiv.Perm (Fin 17)) (z' : Fin 17 → ℝ × ℝ) (θ' : Fin 17 → ℝ), IsPacking S (fun i => z' i + (S / 2, S / 2)) θ' ∧
      Fits middle z' θ' ∧ ∀ i, move S n ⁻¹' square (z' i + (S / 2, S / 2)) (θ' i) = square (z (e i)) (θ (e i)) := by
  obtain ⟨z, rfl⟩ : ∃ y : Fin 17 → ℝ × ℝ, z = fun i => y i + (S / 2, S / 2) := ⟨fun i => z i - (S / 2, S / 2), by simp⟩
  have hz : Centres S z := ⟨θ, h⟩
  have big : Centres 4.6756 z := ⟨θ, h.widen hS⟩
  -- a cell for each square, and no cell twice
  have : ∀ i, ∃ c : Fin 21, At c (z i) := fun i => cover ⟨by linarith [(hz.le i).1], by linarith [(hz.le i).2]⟩
  choose a ha using this
  have inj : a.Injective := fun i j e => by
    obtain ⟨n, hn⟩ := (by decide +kernel : ∀ c, ∃ n : Fin 8, (walk n c : ℕ) ∈ [0, 1, 9, 13, 17]) (a i)
    exact single _ hn _ (big.moved n) i j (at_walk (ha i) n) (e ▸ at_walk (ha j) n)
  -- the four empty cells
  have four : (Finset.univ.image a)ᶜ.card = 4 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ inj]; rfl
  let e := (Finset.univ.image a)ᶜ.orderEmbOfFin four
  obtain ⟨⟨g, n⟩, h⟩ := List.exists_mem_of_ne_nil _ (test (e 0) (e 1) (by simp) (e 2) (by simp) (e 3) (by simp))
  simp only [avoid, List.mem_filter, List.mem_product, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hg, hn⟩, h0⟩, h1⟩, h2⟩, h3⟩ := h
  have empty : ∀ m, ¬ g.testBit (walk n (e m)) := by simp [Fin.forall_fin_succ, *]
  -- so the image under this symmetry has squares in all cells of the group
  have : ∀ c < 21, g.testBit c → ∃ i, (walk n (a i) : ℕ) = c := fun c hc hb => by
    lift c to Fin 21 using hc
    obtain ⟨d, rfl⟩ := (by decide +kernel : ∀ n < 8, ∀ c, ∃ d, walk n d = c) n hn c
    by_contra! H
    obtain ⟨m, rfl⟩ : d ∈ range e := by simpa [e] using fun i hi => H i (by rw [hi])
    exact empty m hb
  choose! f hf using this
  have has : Has g fun i => move 0 n (z i) := ⟨f, fun c hc hb => by simpa only [hf c hc hb] using at_walk (ha (f c)) n,
    fun c hc hb c' hc' hb' e => by rw [← hf c hc hb, e, hf c' hc' hb']⟩
  obtain rfl | hg := List.mem_cons.1 hg
  · obtain ⟨e, θ', fits, same⟩ := captured S hS _ _ (h.moved n) has
    have back (i) : move S n ⁻¹' square (move 0 n (z (e i)) + (S / 2, S / 2)) (θ' i) = square (z (e i) + (S / 2, S / 2)) (θ (e i)) := by
      rw [← same, ← move_middle, move_square]
    exact ⟨n, hn, e, _, θ', h.map (move S n) (move_box S n) e.toEmbedding back, fits, back⟩
  · exact absurd has (impossible g hg _ (big.moved n))
end Cover
