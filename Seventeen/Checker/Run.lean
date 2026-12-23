import Seventeen.Checker.Step

/-! From one step to a whole certificate, by one invariant: every square lies in the region of its own angle bin, and that bin is live. -/
/-- the live bins `t` hold bin `a` with the bounds `N` -/
def Bins.Has (a N : ℕ) : Bins → Prop | .nil => False | .cons a' N' t => (a = a' ∧ N = N') ∨ t.Has a N

theorem when (b x : Bool) : (Bool.rec false x b : Bool) = (b && x) := by cases b <;> rfl

namespace Grid
/-- the bins `r` are right for a square at `x` with its angle in bin `b`: its bin is live, all numbers are in range, and those of `b` hold -/
def Good (G : Grid) (r : Bins) (b : ℕ) (x : ℝ × ℝ) : Prop := (∃ N, r.Has b N) ∧ ∀ a N, r.Has a N → a < G.K ∧ G.Allows (a = b) N x
/-- the state `s` is right for squares at `p j` with angles in the bins `b j`, in the occupied places -/
def Right (G : Grid) (occ : ℕ → Prop) (b : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (s : St) : Prop :=
  ∀ j, (occ j ∧ ∃ r, s j = G.sq r ∧ G.Good r (b j) (p j)) ∨ ¬ occ j ∧ s j = none

namespace Ok
variable {G : Grid} (h : G.Ok) {a b : ℕ} {x y : ℝ × ℝ}
include h

/-! ### Partners -/
/-- **How far a square reaches**: its own bin is one of those over which `edge` takes the smallest bound. -/
theorem edge {r : Bins} (hr : G.Good r b y) :
    ∃ o, G.Lanes (G.edge r) o ∧ ∀ l < G.W, o l ≤ 2 * G.M + 1 ∧ o l + dot (G.U l) y ≤ G.M + G.radius b l := by
  have key (r : Bins) : (∀ a N, r.Has a N → a < G.K ∧ G.Allows (a = b) N y) → ∃ o, G.Lanes (G.edge r) o ∧
      ∀ l < G.W, o l ≤ 2 * G.M + 1 ∧ ((∃ N, r.Has b N) → o l + dot (G.U l) y ≤ G.M + G.radius b l) := by
    induction r with
    | nil => exact fun _ => ⟨_, const _, fun l _ => ⟨le_rfl, fun ⟨_, h⟩ => h.elim⟩⟩
    | cons a N t ih =>
      intro hr
      obtain ⟨o, ho, H⟩ := ih fun a N h => hr a N (.inr h)
      obtain ⟨ha, n, hn, rn⟩ := hr a N (.inl ⟨rfl, rfl⟩)
      have room := h.room
      refine ⟨_, ho.lower (hn.add (radii_lanes (h.rows a ha) h.K0)) all_marks fun l hl => ?_, fun l hl => ⟨?_, ?_⟩⟩
      · have := H l hl; have := rn l hl; have := h.radius_le ha l; constructor <;> omega
      · have := (H l hl).1; simp only [ite_true]; omega
      · simp only [ite_true]; push_cast
        rintro ⟨N', ⟨rfl, -⟩ | hN⟩
        · linarith [(rn l hl).2 rfl, min_le_right (o l : ℝ) (n l + G.radius b l)]
        · linarith [(H l hl).2 ⟨N', hN⟩, min_le_left (o l : ℝ) (n l + G.radius a l)]
  obtain ⟨o, ho, H⟩ := key r hr.2
  exact ⟨o, ho, fun l hl => ⟨(H l hl).1, (H l hl).2 hr.1⟩⟩
theorem in_zone {q : Sq} {o : ℕ → ℕ} (ho : G.Lanes q.edge o) (hr : ∀ l < G.W, o l ≤ 2 * G.M + 1) (ha : a < G.K) {P : ℕ} (hP : G.zone q a P = true)
    {l : ℕ} (hl : l < G.W) : G.M < o l + G.radius a l + dot (G.U l) (G.pt P) := by
  obtain ⟨p, hp, rp⟩ := h.row P
  have := ((ho.add (radii_lanes (h.rows a ha) h.K0)).beyond hp all_marks fun l hl => by
    have := hr l hl; have := rp l hl; have := h.radius_le ha l; have := h.room; constructor <;> omega).1 hP l hl trivial
  have : (p l : ℝ) < o l + G.radius a l := by exact_mod_cast this
  linarith [(rp l hl).2]

/-- **What a partner forbids** lies on the far side of `x`, in the direction in which the squares are apart. -/
theorem foe {r : Bins} (ha : a < G.K) (hr : G.Good r b y) (hd : G.Apart a b x y) : G.Foe (G.sq r) a x := by
  obtain ⟨o, ho, H⟩ := h.edge hr
  obtain ⟨l, hl, hd⟩ := hd
  exact ⟨G.U l, fun P hP => by linarith [h.in_zone ho (fun l hl => (H l hl).1) ha hP hl, (H l hl).2]⟩
theorem foe_none (ha : a < G.K) : G.Foe none a x := ⟨0, fun P hP => by
  have z {l} := h.in_zone (o := fun _ => 0) (l := l) (by simp [Lanes, none]) (fun _ _ => Nat.zero_le _) ha hP
  have h0 := z h.W0; have h1 := z (Nat.mod_lt (0 + 2 * G.K) h.W0); rw [show (0 + 2 * G.K) % G.W = G.lane 0 (2 * G.K) from rfl, h.U_opp] at h1
  have r (l) : (G.radius a l : ℝ) ≤ G.M := by exact_mod_cast h.radius_le ha l
  simp only [dot, Prod.fst_neg, Prod.snd_neg] at h0 h1; push_cast at h0 h1; linarith [r 0, r (G.lane 0 (2 * G.K))]⟩

/-! ### Bins of one square -/
/-- One bin goes on with bounds that hold, or it is empty and not the square's own. -/
theorem caps {s : St} {k d} (hs : ∀ j, G.Foe (s j) b x) (t : Caps) : ∀ N, G.Allows (a = b) N x → G.caps s a k d t N = true →
    (∃ N', G.Allows (a = b) N' x ∧ k N' = true) ∨ a ≠ b ∧ d = true := by
  have hs (j) (e : a = b) : G.Foe (s j) a x := e ▸ hs j
  induction t with
  | keep => exact fun N hN h => .inl ⟨N, hN, h⟩
  | dead l =>
    intro N hN h'; simp only [Grid.caps, when, Bool.and_eq_true] at h'
    exact .inr ⟨h.empty hN h'.1, h'.2⟩
  | cap j m l A S B t ih =>
    intro N hN h'; simp only [Grid.caps, when, Bool.and_eq_true] at h' ih
    exact ih _ (h.cap (hs j) hN h'.1 h'.2.1) h'.2.2

/-- **One square.** Whatever `k` asks of the remaining bins, they are right again. -/
theorem bins {s : St} {k} (hs : ∀ j, G.Foe (s j) b x) (cs : List Caps) : ∀ o r, (∃ N, o.Has b N ∨ r.Has b N) →
    (∀ a N, o.Has a N ∨ r.Has a N → a < G.K ∧ G.Allows (a = b) N x) → G.bins s k cs o r = true → ∃ r', k r' = true ∧ G.Good r' b x := by
  induction cs with
  | nil =>
    rintro (_ | ⟨a, N, o⟩) r ⟨N', h1⟩ h2 h'
    · exact ⟨r, h', ⟨N', h1.resolve_left id⟩, fun a N h => h2 a N (.inr h)⟩
    · simp [Grid.bins] at h'
  | cons c cs ih =>
    rintro (_ | ⟨a, N, o⟩) r ⟨N₀, h1⟩ h2 h'
    · simp [Grid.bins] at h'
    change G.caps s a _ _ c N = true at h'
    have h3 := h2 a N (.inl (.inl ⟨rfl, rfl⟩))
    rcases h.caps hs c N h3.2 h' with ⟨N', hN, h'⟩ | ⟨hne, h'⟩
    · refine ih _ _ ?_ (fun a' N'' => ?_) h'
      · rcases h1 with (⟨rfl, -⟩ | h1) | h1
        exacts [⟨N', .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨N₀, .inl h1⟩, ⟨N₀, .inr (.inr h1)⟩]
      · rintro (h | ⟨rfl, rfl⟩ | h)
        exacts [h2 _ _ (.inl (.inr h)), ⟨h3.1, hN⟩, h2 _ _ (.inr h)]
    · refine ih _ _ ⟨N₀, ?_⟩ (fun a' N'' h => h2 a' N'' (h.imp_left .inr)) h'
      rcases h1 with (⟨rfl, -⟩ | h1) | h1
      exacts [absurd rfl hne, .inl h1, .inr h1]

/-! ### The certificate -/
section
variable {occ : ℕ → Prop} {b : ℕ → ℕ} {p : ℕ → ℝ × ℝ}

/-- **The whole certificate** leads from a right state to a right state that passes the end test. -/
theorem run {e : St → Bool} (hb : ∀ j, occ j → b j < G.K) (hp : ∀ i j, occ i → occ j → j ≠ i → G.Apart (b i) (b j) (p i) (p j)) (t : Cert) :
    ∀ s : St, G.Right occ b p s → G.run e t s = true → ∃ s', e s' = true ∧ G.Right occ b p s' := by
  have other {i j : ℕ} (h : j ≠ i) (s : St) (q : Sq) : Grid.set s i q j = s j := by simp [Grid.set, h]
  have same (i : ℕ) (s : St) (q : Sq) : Grid.set s i q i = q := by simp [Grid.set]
  induction t with
  | nil => exact fun s hs h => ⟨s, h, hs⟩
  | cons c t ih =>
    obtain ⟨i, cs⟩ := c
    intro s hs h'
    simp only [Grid.run, when, Bool.and_eq_true] at h' ih
    obtain ⟨ho, hr⟩ : occ i ∧ G.Good (s i).bins (b i) (p i) := by
      have hi := h'.1
      rcases hs i with ⟨ho, r, e, hr⟩ | ⟨-, e⟩ <;> rw [e] at hi ⊢
      exacts [⟨ho, hr⟩, absurd hi (by decide)]
    have foes (j) : G.Foe (Grid.set s i none j) (b i) (p i) := by
      rcases eq_or_ne j i with rfl | e
      · rw [same]; exact h.foe_none (hb _ ho)
      · rw [other e]; rcases hs j with ⟨hj, r, e', hr⟩ | ⟨-, e'⟩ <;> rw [e']
        exacts [h.foe (hb _ ho) hr (hp _ _ ho hj e), h.foe_none (hb _ ho)]
    obtain ⟨r', h3, h4⟩ := h.bins foes cs _ .nil (hr.1.imp fun _ => .inl) (fun a N h => hr.2 a N (h.resolve_right id)) h'.2
    cases r' with
    | nil => exact h4.1.elim fun _ h => h.elim
    | cons a N r =>
      refine ih _ (fun j => ?_) h3
      rcases eq_or_ne j i with rfl | e
      exacts [.inl ⟨ho, _, same .., h4⟩, other e s _ ▸ hs j]

/-- the same for a certificate in pieces -/
theorem leads {e : St → Bool} {mask : ℕ} (hb : ∀ j, j < maxPlaces ∧ mask.testBit j → b j < G.K)
    (hp : ∀ i j, i < maxPlaces ∧ mask.testBit i → j < maxPlaces ∧ mask.testBit j → j ≠ i → G.Apart (b i) (b j) (p i) (p j)) {cells : List Bins}
    (H : Leads G mask e cells) : (∀ j, j < maxPlaces ∧ mask.testBit j → G.Good (nth .nil cells j) (b j) (p j)) →
      ∃ s, e s = true ∧ G.Right (fun j => j < maxPlaces ∧ mask.testBit j) b p s := by
  have go {e : St → Bool} {cells c} (h1 : G.run e c (G.start cells mask) = true) (hs : ∀ j, j < maxPlaces ∧ mask.testBit j → G.Good (nth .nil cells j) (b j) (p j)) :=
    h.run hb hp c _ (fun j => by
      by_cases hj : j < maxPlaces ∧ mask.testBit j
      · exact .inl ⟨hj, _, by simp [Grid.start, hj], hs j hj⟩
      · exact .inr ⟨hj, by
        have e : (Nat.blt j maxPlaces && Nat.testBit mask j) = false := Bool.eq_false_iff.2 fun h => hj (by simpa using h)
        rw [Grid.start, e]; rfl⟩) h1
  induction H with
  | last c h1 => exact go h1
  | next t c h1 _ ih =>
    intro hs
    obtain ⟨s, h2, h3⟩ := go h1 hs
    refine ih fun j hj => ?_
    obtain ⟨r, e, hr⟩ := ((h3 j).resolve_right fun h => h.1 hj).2
    simp only [reaches, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rw [← (h2 j (List.mem_range.2 (by omega))).resolve_left (by simp [hj.2]), e]; exact hr
end
end Ok
end Grid
