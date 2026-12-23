import Seventeen.Checker.Check
/-! What is tested for a grid, for the first regions and for the last ones, by plain evaluation. Nothing here is trusted:
`Checker/Sound.lean` proves what the tests mean. -/

/-- What is known of a unit square: its centre lies in the convex hull of some corners, measured from the middle of the box in units of
`1 / unitSide`, and its angle on one of some arcs, each from one direction to another. -/
structure Place where (corners : List (Int × Int)) (arcs : List ((Int × Int) × Int × Int))
/-- the corners of the box with the lower left corner `u` and the upper right corner `v` -/
def rect (u v : Int × Int) : List (Int × Int) := [v, (u.1, v.2), u, (v.1, u.2)]

/-- the entries of the tables -/
def entry (n i : Nat) : Nat := Nat.mod (Nat.shiftRight n (Nat.mul 40 i)) 1099511627776
/-- `k` quarter turns -/
def quart : Nat → Int × Int → Int × Int | 0, v => v | k + 1, v => (-(quart k v).2, (quart k v).1)
/-- the sum of the numbers `n i * 2 ^ (w * i)` -/
def packed (w : Nat) (n : Nat → Int) : Nat → Int | 0 => 0 | i + 1 => packed w n i + n i * 2 ^ (w * i)
/-- `f a` for all `a < n` -/
noncomputable def every (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun a ih => f a && ih) n
/-- `v` is the same direction as `u` or comes after it, counterclockwise -/
def before (u v : Int × Int) : Bool := decide (0 < u.1 + u.2 ∧ 0 < v.1 + v.2 ∧ 0 ≤ u.1 * v.2 - u.2 * v.1)

namespace Grid
variable (G : Grid)
/-! ### The grid -/
/-- where bin `j` begins -/
def ray (j : Nat) : Int × Int := (entry G.xs j, entry G.ys j)
/-- the direction of lane `l`; lane 0 points up -/
def vec (l : Nat) : Int × Int := quart (l / G.K + 1) (G.ray (l % G.K))
/-- the half-width of bin `a` in direction `l` -/
def radius (a l : Nat) : Nat := Nat.mod (Nat.div (nth 0 G.radii a) (Nat.pow 2 (Nat.mul G.w (Nat.mod l G.K)))) (Nat.pow 2 G.w)

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:70 (priority := high) " * " => Nat.mul
/-- twice the half-width of bin `b` in direction `l` is at most `|u · v| + |u × v|` for both ends `v` of the bin -/
def radiusOk (b l : Nat) : Bool :=
  let x := entry G.xs; let y := entry G.ys; let r := G.radius b l
  Nat.ble r G.M && [0, 1].all fun f =>
    let p := x l * y (b + f); let n := y l * x (b + f)
    Nat.ble (2 * r * entry G.hs (b + f) + unitSide * (bif Nat.ble l b then n else p))
      (unitSide * (x l * x (b + f) + y l * y (b + f) + (bif Nat.ble l b then p else n)))
end

/-- a point as one number, as in the certificates -/
def code (v : Int × Int) : Nat := (v.1 + 2 ^ G.t).toNat + (v.2 + 2 ^ G.t).toNat * 2 ^ (G.t + 1)
/-- the corners are in range: they can be read back from their numbers -/
def fine (V : List (Int × Int)) : Bool := V.all fun v =>
  decide ((G.code v % 2 ^ (G.t + 1) : Nat) = v.1 + 2 ^ G.t ∧ (G.code v / 2 ^ (G.t + 1) % 2 ^ (G.t + 1) : Nat) = v.2 + 2 ^ G.t)
/-- the bounds of the region with these corners -/
def hull (V : List (Int × Int)) : Nat :=
  V.foldr (fun v => G.lower G.all (G.row (G.code v))) G.top
/-- how far from the middle the walls let a square with its angle in bin `a` go -/
def reach (a : Nat) : Nat :=
  let r (j : Nat) := unitSide * (entry G.xs j + entry G.ys j) / (2 * entry G.hs j)
  halfBox - min (r a) (r (a + 1))
/-- the walls for bin `a` -/
def walls (a : Nat) : List (Int × Int) := rect (-G.reach a, -G.reach a) (G.reach a, G.reach a)

/-- the finite test of a grid; `radii` comes in five parts to save memory, see `one_by_one` -/
structure Ok : Prop where
  K : 1 < G.K
  room : 3 * G.M + 1 < 2 ^ G.g
  size : ∀ l < G.W, 2 ^ G.t * ((G.vec l).1.natAbs + (G.vec l).2.natAbs) ≤ G.M
  ux : (G.ux : Int) = packed G.w (fun l => (G.vec l).1) G.W
  uy : (G.uy : Int) = packed G.w (fun l => (G.vec l).2) G.W
  first : G.ray 0 = (1, 0)
  last : G.ray G.K = (0, 1)
  unit : ∀ j < G.K + 1, entry G.xs j ^ 2 + entry G.ys j ^ 2 ≤ entry G.hs j ^ 2 ∧ 0 < entry G.hs j
  next : ∀ a < G.K, entry G.ys a * entry G.xs (a + 1) < entry G.xs a * entry G.ys (a + 1)
  fine : ∀ a < G.K, G.fine (G.walls a) = true
  mean : ∀ a < G.K, entry G.gx a ^ 2 + entry G.gy a ^ 2 ≤ (10 ^ 12) ^ 2
  rows : ∀ a < G.K, nth 0 G.radii a < 2 ^ (G.w * G.K)
  own : ∀ a < G.K, ∀ e < 2, 2 * G.radius a (a + e) * 10 ^ 12 ≤ unitSide * (entry G.xs (a + e) * entry G.gx a + entry G.ys (a + e) * entry G.gy a)
  radii : ∀ r < 5, every (fun i => Nat.ble G.K (5 * i + r) || every (G.radiusOk (5 * i + r)) (G.K + 1)) G.K = true

/-! ### The first regions -/
/-- the bins below `n` that have more in common with an arc of `P` than an end, with the bounds from `P` and from the walls -/
def live (P : Place) : Nat → Bins
  | 0 => .nil
  | a + 1 => bif P.arcs.any fun w => !before w.2 (G.ray a) && !before (G.ray (a + 1)) w.1 then
      .cons a (G.raise G.all (G.hull (G.walls a)) (G.hull P.corners)) (live P a) else live P a
/-- the regions `b` are right for all squares of `P`: the steps `cs`, without partners, cut them out of the first ones -/
noncomputable def starts (P : Place) (b : Bins) (cs : List Caps) : Bool := P.arcs.isEmpty ||
  (P.arcs.all (fun w => before (1, 0) w.1 && !before w.2 w.1 && before w.2 (0, 1)) && G.fine P.corners) &&
    G.bins (fun _ => none) (fun r => decide (r = b)) cs (G.live P G.K) .nil
/-- the finite test of the first regions -/
def Start (cells : List Bins) (P : Nat → Place) (cuts : Nat → List Caps) : Prop := ∀ j < maxPlaces, G.starts (P j) (nth .nil cells j) (cuts j) = true

/-! ### The last regions -/
/-- bin `a` lies on an arc of `P`, which is a box, and the bounds `N` in the four directions of the walls are at least as tight as its sides -/
def keeps (P : Place) (a N : Nat) : Bool := (P.arcs.any fun w => before w.1 (G.ray a) && before (G.ray (a + 1)) w.2) &&
  let v := nth (0, 0) P.corners 0; let u := nth (0, 0) P.corners 2
  decide (P.corners = rect u v ∧ u.1 ≤ v.1 ∧ u.2 ≤ v.2) && [v.2, -u.1, -u.2, v.1].zipIdx.all fun (c, j) => decide (G.M ≤ G.num N (j * G.K) + c)
/-- `f` holds for every bin -/
def _root_.Bins.all (f : Nat → Nat → Bool) : Bins → Bool | .nil => true | .cons a N t => f a N && t.all f
/-- the end test: what is left lies in the places `P` -/
def inside (P : Nat → Place) (s : St) : Bool := (List.range maxPlaces).all fun j => (s j).bins.all (G.keeps (P j))
end Grid

/-- One theorem for each `j`, because Lean's kernel remembers all it computes for one theorem. -/
macro "one_by_one" : tactic => `(tactic| (intro j hj; repeat first | omega | (rcases j with _ | j; focus decide +kernel)))
macro "test_grid" : tactic => `(tactic| (constructor; (case radii => one_by_one); all_goals decide +kernel))
macro "test_start" : tactic => `(tactic| (unfold Grid.Start maxPlaces; one_by_one))
