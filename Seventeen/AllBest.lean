import Seventeen.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! What is claimed about *all* best packings: at Bidwell's side thirteen squares have fixed places. Two tilted squares slide, one square
slides along a wall, and one moves and turns a little. The description is DrTorkal's. This file only says what is claimed; it contains no proof. -/
open Real Set

/-- The free choices: how far `C` and `E` slide, how far the square `SE` in the corner slides up the wall, and the centre and the angle of
the loose square `O`. -/
structure Choice where
  (l m t x y φ : ℝ)

/-- What is allowed, for squares turned by `θ` in a box of side `L`. -/
def Choice.Ok (w : Choice) (θ L : ℝ) : Prop :=
  -- half the width of `O`, which stays in the box and above height 1
  let h := (cos w.φ + |sin w.φ|) / 2
  |w.φ| ≤ π / 4 ∧ h ≤ w.x ∧ 1 + h ≤ w.y ∧ 0 ≤ w.l ∧ 0 ≤ w.m ∧
  -- `C`, `E` and `O` share the room behind `A`
  w.l + w.m + cos θ * w.x + sin θ * w.y + (cos (θ - w.φ) + |sin (θ - w.φ)|) / 2 ≤
    2 * cos θ + sin θ * L + cos (2 * θ) / 2 - 5 / 2 ∧
  -- the corner square stays below `O`, whose lowest corner may lie beyond it
  0 ≤ w.t ∧ w.t ≤ w.y - 1 - h + max 0 (tan (-w.φ)) * max 0 (w.x - h + cos w.φ - 1)

/-- The angles: ten upright squares (the last of them is `O`, which may turn a little), six squares turned by `θ` and one by `-φ`. -/
def Choice.angle (w : Choice) (θ φ : ℝ) : Fin 17 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, w.φ, θ, θ, θ, θ, θ, θ, -φ]

/-- The centres of `SE`, `W`, `Q`, `NE`, `P`, `NW`, `V`, `SW`, `U` along the walls, of `O`, of `A`, `B`, `D`, `C`, `E`, `F` and of `G`, the last
seven in the frame that is turned with the square. -/
noncomputable def Choice.centre (w : Choice) (θ φ L : ℝ) : Fin 17 → ℝ × ℝ :=
  let c := cos θ; let s := sin θ; let d := cos φ; let e := sin φ
  let P := (1 - s) / s; let Q := (1 - s) * (1 + c) / c
  let turned (α u v : ℝ) := (u * cos α - v * sin α, u * sin α + v * cos α)
  ![(1 / 2, 1 / 2 + w.t), (3 / 2, 1 / 2), (L - 3 / 2 - P, 1 / 2), (L - 1 / 2, 1 / 2), (L - 1 / 2, 3 / 2 + Q), (L - 1 / 2, L - 1 / 2),
    (3 / 2, L - 1 / 2), (1 / 2, L - 1 / 2), (1 / 2, L - 3 / 2), (w.x, w.y),
    turned θ (2 * c + s * L + cos (2 * θ) / 2) (c * L - 2 * s - c * s - 1 / 2),
    turned θ (2 * c + s + 5 / 2) (c * L - 2 * s - c * s - 3 / 2),
    turned θ (2 * c + s + 3 / 2) (c * (L - 1) - 2 * s - 3 / 2),
    turned θ (2 * c + s * L + cos (2 * θ) / 2 - 1 - w.l) (c * (L - 1) - 2 * s - 1 / 2),
    turned θ (2 * c + s * L + cos (2 * θ) / 2 - 2 - w.l - w.m) (c * (L - 2) - s - 1 / 2),
    turned θ (2 * c + s + 1 / 2) (c * (L - 2) - s - 3 / 2),
    turned (-φ) (d * (L - 1) - e - 1 / 2) (e * (L - 1) + d * (1 + Q) - 1 / 2)]

/-- The eight symmetries of the box `[0, L] × [0, L]`. -/
def symmetries (L : ℝ) : Set (ℝ × ℝ → ℝ × ℝ) :=
  {fun p => p, fun p => (L - p.1, p.2), fun p => (p.1, L - p.2), fun p => (L - p.1, L - p.2),
    fun p => (p.2, p.1), fun p => (L - p.2, p.1), fun p => (p.2, L - p.1), fun p => (L - p.2, L - p.1)}

/-- **All best packings of seventeen unit squares.** The packings at Bidwell's side are exactly the ones that arise from an allowed choice by
a symmetry of the box and a renumbering of the squares. -/
def AllBest : Prop := ∀ a b L, Bidwell a b L → ∀ z θ, IsPacking L z θ ↔
  let α := 2 * arctan a; let β := 2 * arctan b
  ∃ w : Choice, w.Ok α L ∧ ∃ g ∈ symmetries L, ∃ e : Equiv.Perm (Fin 17),
    ∀ i, square (z i) (θ i) = g '' square (w.centre α β L (e i)) (w.angle α β (e i))
