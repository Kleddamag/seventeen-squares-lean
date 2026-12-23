import Seventeen.Cells.Cover
import Seventeen.Chain.End
import Seventeen.Certificates.CellPlaces

/-! From accepted certificates to the three hypotheses of `Cover.search`. A certificate is accepted for a grid `G` whose tests have passed. -/
open Real Set Cells

/-! ### Cells and places -/

variable {G : Grid} {P : ℕ → Place} {cells : List Bins} {cuts : ℕ → List Caps} {g n : ℕ}

theorem Hull.has {l l' : List (ℤ × ℤ)} {x : ℝ × ℝ} {θ : ℝ} (h : Hull l (20000 * x.1, 20000 * x.2)) (hl : l ⊆ l') : (hullPlace l').Has x θ := by
  refine ⟨fun a b c H => ?_, _, List.mem_singleton_self _, OnArc.all θ⟩
  have := h (25 * a) (25 * b) c fun v hv => by have := H _ (List.mem_map_of_mem (hl hv)); push_cast at this; linarith
  simp only [scale]; linarith

theorem Cells.At.has {c : ℕ} {x : ℝ × ℝ} {θ : ℝ} : At c x → (places c).Has x θ :=
  fun ⟨l, hl, h⟩ => h.has fun _ hv => List.mem_flatten.2 ⟨l, hl, hv⟩

/-! ### Two cases -/

/-- If the square in place `c` is in `A` or in `B`, the squares are in one of two lists of places. -/
theorem Placed.cases {P : ℕ → Place} {mask n : ℕ} {f : ℕ → Fin n} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (H : Placed P mask f z θ) {c : ℕ}
    (hc : c < 21 ∧ mask.testBit c) {A B : Place} (h : ∀ x θ, (P c).Has x θ → A.Has x θ ∨ B.Has x θ) :
    Placed (put P c A) mask f z θ ∨ Placed (put P c B) mask f z θ := by
  have key {C : Place} (hC : C.Has (z (f c)) (θ (f c))) : Placed (put P c C) mask f z θ := fun j hj hb => by
    unfold put; split_ifs with e; exacts [e ▸ hC, H j hj hb]
  exact (h _ _ (H c hc.1 hc.2)).imp key key

/-- A place whose corners lie in the box from `u` to `v'`, and this box cut into two, from left to right or from below to above. -/
theorem Place.two_boxes {P : Place} {u v u' v' : ℤ × ℤ} (h : ∀ w ∈ P.corners, (u.1 ≤ w.1 ∧ w.1 ≤ v'.1) ∧ u.2 ≤ w.2 ∧ w.2 ≤ v'.2)
    (size : (u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧ u'.1 ≤ v'.1 ∧ u'.2 ≤ v'.2)
    (cut : u' = (v.1, u.2) ∧ v.2 = v'.2 ∨ u' = (u.1, v.2) ∧ v.1 = v'.1) (x : ℝ × ℝ) (θ : ℝ) (hx : P.Has x θ) :
    (⟨rect u v, P.arcs⟩ : Place).Has x θ ∨ (⟨rect u' v', P.arcs⟩ : Place).Has x θ := by
  obtain ⟨hc, w⟩ := hx
  have box {p : ℝ × ℝ} := hull_rect (u := u) (v := v') (p := p) (by grind) (by grind)
  obtain ⟨hx, hy⟩ := box.1 fun a b c H => hc a b c fun w hw => (box (p := (w.1, w.2))).2 (by dsimp only; exact_mod_cast h w hw) a b c H
  simp only [Has, hull_rect size.1.1 size.1.2, hull_rect size.2.1 size.2.2, w, and_true]
  rcases cut with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
  · exact (le_total _ _).imp (fun k => ⟨⟨hx.1, k⟩, hy⟩) fun k => ⟨⟨k, hx.2⟩, hy⟩
  · exact (le_total _ _).imp (fun k => ⟨hx, hy.1, k⟩) fun k => ⟨hx, k, hy.2⟩

namespace Cover
/-! ### No two squares in one cell -/

/-- the pairs of places in `twins` that stand for one cell -/
def pairs : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (8, 10)]

theorem single (hG : G.Ok) (hP : G.Start cells twins cuts) (h : ∀ p ∈ pairs, Leads G (2 ^ p.1 + 2 ^ p.2) (fun _ => false) cells) :
    ∀ c ∈ [0, 1, 9, 13, 17], Single c := by
  rintro c hc z ⟨θ, hz⟩ i j ⟨l, hl, hi⟩ ⟨l', hl', hj⟩
  wlog hw : kinds.idxOf l ≤ kinds.idxOf l' generalizing i j l l'
  · exact (this j i l' hl' hj l hl hi (le_of_not_ge hw)).symm
  obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := (by decide +kernel : ∀ c ∈ [0, 1, 9, 13, 17], ∀ l ∈ polys c, ∀ l' ∈ polys c, kinds.idxOf l ≤ kinds.idxOf l' →
    ∃ p ∈ pairs, kinds[p.1 / 2]? = some l ∧ kinds[p.2 / 2]? = some l') c hc l hl l' hl' hw
  obtain ⟨ne, bit⟩ := (by decide +kernel : ∀ p ∈ pairs, p.2 ≠ p.1 ∧ ∀ c < 21, (2 ^ p.1 + 2 ^ p.2).testBit c → c = p.1 ∨ c = p.2) _ hp
  by_contra hij
  refine (h _ hp).never hG hP hz (f := fun c => if c = a then i else j) ?_ ?_
  · intro c hc h c' hc' h' e
    rcases bit c hc h with rfl | rfl <;> rcases bit c' hc' h' with rfl | rfl <;> simp [ne, hij, Ne.symm hij] at e ⊢
  · intro c hc h
    by_cases e : c = a
    · subst e; simpa [twins, ha] using hi.has (List.Subset.refl _)
    · obtain rfl := (bit c hc h).resolve_left e
      simpa [twins, hb, e] using hj.has (List.Subset.refl _)

/-! ### From the cells of a group to other places -/

/-- Every packing with squares in the cells of the group `g` has them in the places `P`. -/
def Reach (g : ℕ) (P : ℕ → Place) : Prop := ∀ ⦃z : Fin 17 → ℝ × ℝ⦄ ⦃θ⦄, IsPacking 4.6756 (fun i => z i + (4.6756 / 2, 4.6756 / 2)) θ → ∀ ⦃f : ℕ → Fin 17⦄,
  (∀ c < 21, g.testBit c → At c (z (f c))) → (∀ c < 21, g.testBit c → ∀ c' < 21, g.testBit c' → f c = f c' → c = c') → Placed P g f z θ

theorem Reach.start : Reach g places := fun _ _ _ _ hf _ c hc hb => (hf c hc hb).has

/-- One stage: a certificate leads from the places `P` to the places `Q`. -/
theorem Reach.next {Q : ℕ → Place} (H : Reach g P) (hG : G.Ok) (hP : G.Start cells P cuts) (h : Leads G g (G.inside Q) cells) : Reach g Q :=
  fun _ _ hz _ hf inj => h.placed hG hP hz inj (H hz hf inj)

/-- The square in place `c` is in `A` or in `B`, and a certificate excludes `A`. -/
theorem Reach.cases {c : ℕ} {A B : Place} (H : Reach g P) (hc : c < 21 ∧ g.testBit c)
    (h : ∀ x θ, (P c).Has x θ → A.Has x θ ∨ B.Has x θ) (hG : G.Ok) (hA : G.Start cells (put P c A) cuts)
    (a : Leads G g (fun _ => false) cells) : Reach g (put P c B) :=
  fun _ _ hz _ hf inj => ((H hz hf inj).cases hc h).resolve_left (a.never hG hA hz inj)

/-- A certificate excludes the places `P`, so the group is impossible. -/
theorem Reach.never (H : Reach g P) (hG : G.Ok) (hP : G.Start cells P cuts) (h : Leads G g (fun _ => false) cells) : Impossible g :=
  fun _ ⟨_, hz⟩ ⟨_, hf, inj⟩ => h.never hG hP hz inj (H hz hf inj)

/-- The last places are the table. -/
theorem Reach.captured (H : Reach bidwell lastPlaces) : Captured := by
  rintro S hS z ⟨θ, hz⟩ ⟨f, hf, inj⟩
  have hp := H (hz.widen hS) hf inj
  have bit : ∀ i, bidwell.testBit (home i) := by decide +kernel
  have last : ∀ i, (List.finRange 17).find? (fun j => (home j : ℕ) = home i) = some i := by decide +kernel
  have one : home.Injective := by decide +kernel
  have key (i : Fin 17) := in_table (i := i) (by have := hp _ (home i).2 (bit i); rwa [lastPlaces, last] at this)
  choose φ h1 h2 h3 using key
  refine ⟨fun i => z (f (home i)), φ, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ⟨h2 i, h3 i⟩⟩
  · rw [← h1 i]; exact hz.1 _
  · rw [← h1 i, ← h1 j]
    exact hz.2 _ _ fun e => hij (one (Fin.ext (inj _ (home i).2 (bit i) _ (home j).2 (bit j) e)))
end Cover
