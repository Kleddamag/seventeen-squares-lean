import Seventeen.Checker.Load
import Seventeen.Checker.Grid
/-! `angle_grid Name P "p/q ..."` calculates an angle grid from the ends of its bins, the angles `θ` with `tan (θ / 2) = p / q`, and the
first regions of squares in the places `P`. It defines `Name.grid`, `Name.cells` (these regions, not the 21 cells) and `Name.cuts` (the steps
that lead to them). Nothing here is trusted: `test_grid` and `test_start` test every number. -/
open Lean

/-- the integer part of the square root -/
partial def root (n : Nat) (x : Nat := n + 1) : Nat := let y := (x + n / x) / 2; if y < x then root n y else x

namespace Grid
/-- the half-width of bin `b` in direction `l`: from both ends of the bin, and in its own directions also from the middle -/
def halfWidth (G : Grid) (b l : Nat) : Nat :=
  let u := G.ray l
  let far := [b, b + 1].map fun j => let v := G.ray j; ((u.1 * v.1 + u.2 * v.2).natAbs + (u.1 * v.2 - u.2 * v.1).natAbs : Nat) / (entry G.hs j : Rat)
  let own := ([b, b + 1].filter (· % G.K == l)).map fun j => (entry G.xs j * entry G.gx b + entry G.ys j * entry G.gy b : Nat) / (10 ^ 12 : Rat)
  (unitSide / 2 * ((far ++ own).min?.getD 0)).floor.toNat

/-- the grid with these bins -/
def make (ends : List (Nat × Nat)) : Grid :=
  let v := ends.map fun (p, q) =>
    let (x, y, h) := (q * q - p * p, 2 * p * q, q * q + p * p); let g := (x.gcd y).gcd h; (x / g, y / g, h / g)
  let gs := (v.zip v.tail).map fun ((x, y, h), x', y', h') =>
    let (x, y) := (x * h' + x' * h, y * h' + y' * h); let r := root ((x * x + y * y) * 10 ^ 24); (x * 10 ^ 24 / (r + 1), y * 10 ^ 24 / (r + 1))
  let pack (w : Nat) (l : List Nat) := l.foldr (fun x n => n <<< w + x) 0
  let K := ends.length - 1; let t := Nat.log2 halfBox + 1; let M := 2 ^ t * v.foldl (fun m (x, y, _) => max m (x + y)) 0
  let G : Grid := ⟨K, 0, t, M, pack 40 (v.map (·.1)), pack 40 (v.map (·.2.1)), pack 40 (v.map (·.2.2)), pack 40 (gs.map (·.1)), pack 40 (gs.map (·.2)), 0, 0, []⟩
  let G := { G with g := (3 * M + 1).log2 + 1 }
  { G with ux := (packed G.w (fun l => (G.vec l).1) G.W).toNat, uy := (packed G.w (fun l => (G.vec l).2) G.W).toNat
           radii := (List.range K).map fun b => pack G.w ((List.range K).map (G.halfWidth b)) }

/-- the side `a x + b y ≤ c` of a region in lane `l`, as `(l, a, b, c)` -/
abbrev Side := Nat × Int × Int × Int
def side (G : Grid) (N l : Nat) : Side := let (a, b) := G.vec (l % G.W); (l, a, b, G.M - G.num N (l % G.W))
/-- the point `(x / d, y / d)` where two sides meet -/
def corner : Side → Side → Int × Int × Int | (_, a, b, c), (_, a', b', c') => (c * b' - c' * b, a * c' - a' * c, a * b' - a' * b)
/-- between `r` and `t`, the side `s` cuts nothing off -/
def idle (r s t : Side) : Bool := let (x, y, d) := corner r t; let (_, a, b, c) := s; 0 < d ∧ a * x + b * y ≤ c * d
/-- one more side, in the order of the angles; the ones that are idle now go -/
def add : List Side → Side → List Side
  | s :: r :: S, t => if idle r s t then add (r :: S) t else t :: s :: r :: S
  | S, t => t :: S

/-- The steps that cut off what lies beyond two of the bounds `N`: for each two neighbouring sides of the region an integer point just beyond both;
and the bounds after that. If a wall leaves no room at all, the bin is dead. Without the walls the bounds are `H`, and these are as tight as
they can be. Only the `lanes` can hold a side. -/
def tips (G : Grid) (H : Nat) (lanes : List Nat) (N : Nat) : Caps × Option Nat :=
  let axes := [0, G.K, 2 * G.K, 3 * G.K]; if let some l := axes.find? (G.empty N) then (.dead l, .none) else
  match axes.find? fun l => G.num H l < G.num N l with
  | .none => (.keep, some N)
  | some w => -- the walk goes from a wall, which is a side, back to it
    let S := (lanes.filter (w ≤ ·) ++ (lanes.filter (· ≤ w)).map (· + G.W)).foldl (fun S l => add S (G.side N l)) []
    Prod.map id some <| (S.tail.zip S).foldl (init := (.keep, N)) fun (t, N') (r, s) =>
      let (x, y, d) := corner r s; let m := r.1 % G.W; let l := s.1 - r.1
      let beyond : Side → Int × Int → Bool := fun (_, a, b, c) p => c < a * p.1 + b * p.2
      let far (p : Int × Int) := max (d * p.1 - x).natAbs (d * p.2 - y).natAbs
      let ps := (List.range 64).map fun k => (x / d - 3 + (k / 8 : Nat), y / d - 3 + (k % 8 : Nat))
      match ps.filter fun p => beyond r p && beyond s p with
      | [] => (t, N')
      | p :: ps =>
        let P := G.code (ps.foldl (fun p p' => if far p' < far p then p' else p) p); let cut := G.raise (G.window m l) (G.row P)
        if cut N == N then (t, N') else (.cap 0 m l P P P t, cut N')

/-- the steps for all bins, and the bins that stay, put before `r` -/
def trim (G : Grid) (H : Nat) (lanes : List Nat) : Bins → Bins → List Caps × Bins
  | .nil, r => ([], r)
  | .cons a N t, r => let (c, N) := G.tips H lanes N; (G.trim H lanes t ((N.map (.cons a · r)).getD r)).map (c :: ·) id

local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
deriving instance ToExpr for Grid
/-- the first regions of squares in the places `P`, on the grid `G`, for which `g` stands -/
def regions (n : Name) (G : Grid) (g : Expr) (P : Nat → Place) : CoreM Unit := do
  let (cuts, cells) := ((List.range maxPlaces).map fun j =>
    let H := G.hull (P j).corners; let s := G.side H
    G.trim H ((List.range G.W).filter fun l => l % G.K == 0 || !idle (s (l + G.W - 1)) (s l) (s (l + 1))) (G.live (P j) G.K) .nil).unzip
  let add (s : Name) (type value : Expr) := addAndCompile <| .defnDecl
    { name := n ++ s, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  withTheReader Core.Context ({ · with maxRecDepth := 100000 }) do
    add `grid (toTypeExpr Grid) g; add `cells (toTypeExpr (List Bins)) (toExpr cells); add `cuts (toTypeExpr (List (List Caps))) (toExpr cuts)
def define (n : Name) (P : Nat → Place) (ends : String) : CoreM Unit :=
  let G := make <| (ends.split Char.isWhitespace).toList.filterMap fun s => match s.toString.splitOn "/" with
    | [p, q] => some (p.toNat!, q.toNat!) | _ => .none
  regions n G (toExpr G) P
end Grid

macro "angle_grid " n:ident P:ident ends:str : command =>
  `(run_cmd Lean.Elab.Command.liftCoreM <| Grid.define $(quote n.getId) $P $ends)
/-- `same_grid Name Other P`: the bins of `Other`, and the first regions of squares in the places `P` -/
macro "same_grid " n:ident g:ident P:ident : command => let G := g.getId ++ `grid
  `(run_cmd Lean.Elab.Command.liftCoreM <| Grid.regions $(quote n.getId) $(mkIdent G) (mkConst $(quote G)) $P)
