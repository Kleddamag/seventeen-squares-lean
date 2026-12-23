import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.Real

/-! What is claimed: `minSide 17` is the side of Bidwell's packing. Nothing here needs a proof to be believed. -/
open Real Set

/-- The closed unit square with centre `z`, turned by the angle `θ`. -/
def square (z : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - z.1) * cos θ + (p.2 - z.2) * sin θ| ≤ 1 / 2 ∧
       |(p.2 - z.2) * cos θ - (p.1 - z.1) * sin θ| ≤ 1 / 2}

/-- Unit squares with centres `z` and angles `θ` lie in `[0, S] × [0, S]`, their interiors are pairwise disjoint. -/
def IsPacking {n : ℕ} (S : ℝ) (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  (∀ i, square (z i) (θ i) ⊆ Icc 0 S ×ˢ Icc 0 S) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (z i) (θ i))) (interior (square (z j) (θ j)))

/-- `n` unit squares with pairwise disjoint interiors fit into the square `[0, S] × [0, S]`. -/
def Packs (n : ℕ) (S : ℝ) : Prop := ∃ (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ), IsPacking S z θ

/-- The side of the smallest square that holds `n` unit squares. -/
noncomputable def minSide (n : ℕ) : ℝ := sInf {S | Packs n S}

/-- `L` is the side 4.67553009360455… of Bidwell's packing of 1998; `a` and `b` are the tangents
of half its two angles, `(c, s)` and `(d, e)` the directions of its tilted squares. -/
def Bidwell (a b L : ℝ) : Prop :=
  a ∈ Icc (0.3620438933 : ℝ) 0.3620438934 ∧ b ∈ Icc (0.3309486747 : ℝ) 0.3309486748 ∧
    let c := (1 - a ^ 2) / (1 + a ^ 2); let s := 2 * a / (1 + a ^ 2)
    let d := (1 - b ^ 2) / (1 + b ^ 2); let e := 2 * b / (1 + b ^ 2)
    let P := (1 - s) / s; let Q := (1 - s) * (1 + c) / c
    e * P + d * Q = 1 ∧ 1 + c - s - s * d - c * e = d * Q * (c * d - s * e) ∧
      L = (6 + 4 * a) / (1 + 2 * a - a ^ 2)

/-- The theorem to be proved: seventeen unit squares fit at Bidwell's side and at no smaller one. -/
def Goal : Prop := ∃ a b L, Bidwell a b L ∧ IsLeast {S | Packs 17 S} L

theorem Goal.minSide_eq (h : Goal) : ∃ a b, Bidwell a b (minSide 17) := by
  obtain ⟨a, b, L, hL, h⟩ := h
  exact ⟨a, b, by rwa [minSide, h.csInf_eq]⟩
