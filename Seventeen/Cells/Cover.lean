import Seventeen.Cells.Cells
import Seventeen.Cells.TableBalls

/-! From impossible groups of cells to the table. No cell holds two of the 17 centres, so four of the 21 cells are
empty. A group is a set of cells, written as a number whose bit `c` stands for the cell `c`. The finite test `covers`
says that for any four cells some image of a group under the eight symmetries of the box avoids them all; so one of the
eight images of the packing has squares in all cells of that group. The only group that is possible is Bidwell's. -/
open Real Set

/-! ### Moving a packing -/

section
variable {n : ℕ} {S S' : ℝ} {z z' : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}

/-- If `φ` moves the box and all squares, whose angles it multiplies by `s`, it moves the packing. -/
theorem IsPacking.map (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (s : ℝ) (φ : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hs : ∀ i, square (z' i + (S' / 2, S' / 2)) (s * θ i) = φ ⁻¹' square (z i + (S / 2, S / 2)) (θ i))
    (hb : φ ⁻¹' Icc 0 S ×ˢ Icc 0 S ⊆ Icc 0 S' ×ˢ Icc 0 S') :
    IsPacking S' (fun i => z' i + (S' / 2, S' / 2)) fun i => s * θ i := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [hs]; exact (preimage_mono (h.1 i)).trans hb
  · rw [hs, hs, ← φ.preimage_interior, ← φ.preimage_interior]; exact (h.2 i j hij).preimage φ

/-- A packing stays one in the middle of a larger box. -/
theorem IsPacking.widen (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (hS : S ≤ S') :
    IsPacking S' (fun i => z i + (S' / 2, S' / 2)) θ := by
  have := h.map (z' := z) (S' := S') 1 (.addRight ((S - S') / 2, (S - S') / 2)) (fun i => ?_) fun p hp => ?_
  · simpa only [one_mul] using this
  · ext p
    simp only [square, mem_preimage, mem_ofPred_eq, Homeomorph.coe_addRight, Prod.fst_add, Prod.snd_add, one_mul]
    ring_nf
  · simp [-Icc_prod_Icc] at hp ⊢
    constructor <;> constructor <;> linarith
end

namespace Cover
open Cells

/-- `z` are the centres of a packing in the box of side `S`, measured from the middle of the box. -/
def Centres (S : ℝ) (z : Fin 17 → ℝ × ℝ) : Prop := ∃ θ, IsPacking S (fun i => z i + (S / 2, S / 2)) θ

/-- `z` has a square `f c` in each cell `c` of `g`, always a different one. The cell `c` is the bit `c` of `g`. -/
def Has (g : ℕ) (z : Fin 17 → ℝ × ℝ) : Prop := ∃ f : ℕ → Fin 17, (∀ c < 21, g.testBit c → At c (z (f c))) ∧
  ∀ c < 21, g.testBit c → ∀ c' < 21, g.testBit c' → f c = f c' → c = c'

/-! ### The eight symmetries of the box -/

variable {S : ℝ} {z : Fin 17 → ℝ × ℝ}

theorem Centres.swap : Centres S z → Centres S fun i => ((z i).2, (z i).1) := fun ⟨θ, h⟩ => by
  refine ⟨_, h.map (-1) (Homeomorph.prodComm ℝ ℝ) (fun i => ?_) fun p hp => ?_⟩
  · ext p
    simp only [square, mem_preimage, mem_ofPred_eq, Homeomorph.coe_prodComm, Prod.fst_swap, Prod.snd_swap, Prod.fst_add,
      Prod.snd_add, neg_one_mul, cos_neg, sin_neg]
    rw [and_comm]; ring_nf
  · simp at hp ⊢; tauto

theorem Centres.flip : Centres S z → Centres S fun i => (-(z i).1, (z i).2) := fun ⟨θ, h⟩ => by
  refine ⟨_, h.map (-1) ((Homeomorph.subLeft S).prodCongr (.refl ℝ)) (fun i => ?_) fun p hp => ?_⟩
  · ext p
    simp only [square, mem_preimage, mem_ofPred_eq, Homeomorph.coe_prodCongr, Prod.map, Homeomorph.coe_subLeft,
      Homeomorph.refl_apply, Prod.fst_add, Prod.snd_add, neg_one_mul, cos_neg, sin_neg, id]
    rw [← abs_neg]; ring_nf
  · simp [-Icc_prod_Icc] at hp ⊢; constructor <;> constructor <;> linarith

/-- The two mirrors by turns, `n` times: for `n < 8` these are all symmetries. This is what they do to a point … -/
def move : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | n + 1, p => let (x, y) := move n p; if n % 2 = 0 then (y, x) else (-x, y)
/-- … and to a cell. -/
def walk : ℕ → Fin 21 → Fin 21
  | 0, c => c
  | n + 1, c => if n % 2 = 0 then swap (walk n c) else flip (walk n c)

theorem at_walk {c : Fin 21} {p : ℝ × ℝ} (h : At c p) : ∀ n, At (walk n c) (move n p)
  | 0 => h
  | n + 1 => by simp only [walk, move]; split_ifs; exacts [(at_walk h n).swap, (at_walk h n).flip]

theorem Centres.move (h : Centres S z) : ∀ n, Centres S fun i => move n (z i)
  | 0 => h
  | n + 1 => by simp only [Cover.move]; split_ifs; exacts [(h.move n).swap, (h.move n).flip]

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
/-- A packing with squares in Bidwell's cells is in the table, with suitable names for its squares and angles. -/
def Captured : Prop := ∀ S ≤ 4.6756, ∀ z, Centres S z → Has bidwell z →
  ∃ z' θ, IsPacking S (fun i => z' i + (S / 2, S / 2)) θ ∧ Fits middle z' θ

/-- **The search is complete.** -/
theorem search {groups : List ℕ} (single : ∀ c ∈ [0, 1, 9, 13, 17], Single c) (impossible : ∀ g ∈ groups, Impossible g)
    (captured : Captured) (test : covers (bidwell :: groups)) (hS : S ≤ 4.6756) (h : Packs 17 S) :
    ∃ z θ, IsPacking S (fun i => z i + (S / 2, S / 2)) θ ∧ Fits middle z θ := by
  obtain ⟨z, θ, h⟩ := h
  have hz : Centres S fun i => z i - (S / 2, S / 2) := ⟨θ, by simpa using h⟩
  generalize (fun i => z i - (S / 2, S / 2)) = z at hz
  have big : Centres 4.6756 z := hz.imp fun _ h => h.widen hS
  -- a cell for each square, and no cell twice
  have : ∀ i, ∃ c : Fin 21, At c (z i) := fun i => cover ⟨by linarith [(hz.le i).1], by linarith [(hz.le i).2]⟩
  choose a ha using this
  have inj : a.Injective := fun i j e => by
    obtain ⟨n, hn⟩ := (by decide +kernel : ∀ c, ∃ n : Fin 8, (walk n c : ℕ) ∈ [0, 1, 9, 13, 17]) (a i)
    exact single _ hn _ (big.move n) i j (at_walk (ha i) n) (e ▸ at_walk (ha j) n)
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
  have has : Has g fun i => move n (z i) := ⟨f, fun c hc hb => by simpa only [hf c hc hb] using at_walk (ha (f c)) n,
    fun c hc hb c' hc' hb' e => by rw [← hf c hc hb, e, hf c' hc' hb']⟩
  obtain rfl | hg := List.mem_cons.1 hg
  exacts [captured S hS _ (hz.move n) has, absurd has (impossible g hg _ (big.move n))]
end Cover
