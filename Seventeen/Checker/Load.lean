import Lean
import Seventeen.Checker.Grid
/-! `leads name Grid test "file"` reads a certificate and proves `name : Leads Grid.grid mask test Grid.cells`; `exclude_all name Grid "dir"` does it
for every certificate `mask.txt` in a folder, with the test that nothing passes. Nothing here is trusted: Lean checks the finished term, and
mask and test are part of the statement. A long certificate is cut into pieces with a theorem each.

A file has one line for each step. It names bounds, and the corners of the triangles are calculated from them.
* `M mask`: the occupied places. `R i`: a round for the square `i`. For each of its bins there follow `C` and `I` lines and then `K` or `D`.
* `C j m l a b`: a triangle in the zone that the square `j` forbids gives new bounds for the lanes between `m` and `m + l`. One corner is where
  these two bounds meet; the others are where they meet the sides `m + a` and `m + l - b` of the zone. `I m l`: only the first corner.
* `K`: the bin stays. `D l`: the bounds in lane `l` and in the opposite one leave no room, so the bin is dead. -/
open Lean Elab Command
deriving instance Inhabited for Bins
deriving instance Inhabited for Caps
deriving instance Inhabited for Sq

/-! ### Reading -/
/-- the integer point just beyond the bounds of `N` in lane `l` and of `N'` in lane `l'`, less than a half turn further; both first move out so
far that rounding does not cross them -/
def Grid.meet (G : Grid) (N l N' l' : Nat) : Nat :=
  let side (N l : Nat) : Int × Int × Int := let (a, b) := G.vec l; (a, b, 2 * (G.M - G.num N l : Int) + a.natAbs + b.natAbs + 1)
  let (a, b, c) := side N l; let (a', b', c') := side N' l'; let d := a * b' - b * a'
  let near (x : Int) := (x + d) / (2 * d)
  G.code (near (c * b' - c' * b), near (a * c' - a' * c))
/-- the square with these bins -/
def Bins.sq (G : Grid) (b : Bins) : Sq :=
  let rec edge : Bins → Nat | .nil => G.top | .cons a N t => G.lower G.all (N + G.radiiOf a) (edge t)
  ⟨edge b, b⟩

section
variable (G : Grid) (ls : Array (Char × Array Nat)) (s : Array Sq)
/-- the steps from line `i` on for the bin `a` with the bounds `N`, its bounds after them if it stays, and the next line -/
partial def readCaps (a N i : Nat) : Caps × Option Nat × Nat :=
  let (k, f) := ls.getD i ('D', #[0]); if k == 'K' then (.keep, some N, i + 1) else if k == 'D' then (.dead f[0]!, none, i + 1) else
    let (j, m, l) := if k == 'I' then (maxPlaces, f[0]!, f[1]!) else (f[0]!, f[1]!, f[2]!)
    let m' := G.lane m l; let S := G.meet N m N m'
    let (A, B) := if k == 'I' then (S, S) else let Z := s[j]!.edge + G.radiiOf a; (G.meet N m Z (G.lane m f[3]!), G.meet Z (G.lane m' (G.W - f[4]!)) N m')
    let (c, N, i) := readCaps a (G.raise (G.window m l) (G.lower G.all (G.row B) (G.row A)) N) (i + 1)
    (.cap j m l A S B c, N, i)
/-- the same for all bins of a square; `r` are the bins that stayed so far -/
def readRound : Bins → Bins → Nat → List Caps × Bins × Nat
  | .nil, r, i => ([], r, i)
  | .cons a N t, r, i =>
    let (c, N, i) := readCaps G ls s a N i; (readRound t ((N.map (.cons a · r)).getD r) i).map (c :: ·) id
/-- the certificate from line `i` to about line `n`, and the regions and the line where it goes on -/
partial def readCert (n i : Nat) (s : Array Sq) : Cert × Option (Array Sq × Nat) :=
  if ls.size == i then ([], none) else if min n ls.size ≤ i then ([], some (s, i)) else
    let j := ls[i]!.2[0]!; let (b, r, i) := readRound G ls s s[j]!.bins .nil (i + 1)
    (readCert n i (s.set! j (r.sq G))).map ((j, b) :: ·) id
end

/-! ### Proving -/
section
local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
deriving instance ToExpr for Bins
deriving instance ToExpr for Caps
/-- The theorem `n`: the certificate from line `i` on leads from the regions `s`, which are the constant `S`. One piece has so many steps that
Lean needs about 1 GB. -/
partial def prove (G : Grid) (ls : Array (Char × Array Nat)) (args : Array Expr) (n S : Name) (s : Array Sq) (i : Nat) : CoreM Unit := do
  if ls.size < i then throwError "the file ends in the middle of a round"
  let (c, rest) := readCert G ls (i + 150000000 / (G.W * G.w)) i s
  let holds := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let value ← match rest with
    | none => pure (mkAppN (mkConst ``Leads.last) (args ++ #[mkConst S, toExpr c, holds]))
    | some (s, i) =>
      let m := n.str "next"; let S' := m.str "regions"
      addDecl <| .defnDecl { name := S', levelParams := [], type := toTypeExpr (List Bins), value := toExpr (s.toList.map (·.bins)), hints := .abbrev, safety := .safe }
      prove G ls args m S' s i
      pure (mkAppN (mkConst ``Leads.next) (args ++ #[mkConst S, mkConst S', toExpr c, holds, mkConst m]))
  addDecl <| .thmDecl { name := n, levelParams := [], type := mkAppN (mkConst ``Leads) (args.push (mkConst S)), value }
end
def proveFile (n g : Name) (G : Grid) (cells : List Bins) (test : Expr) (path : System.FilePath) : CoreM Unit := do
  let ls := (← IO.FS.lines path).map fun l => (l.front, (((l.splitOn " ").drop 1).filterMap String.toNat?).toArray)
  let mask := ls[0]!.2[0]!
  withOptions (Elab.async.set · false) <| prove G ls #[mkConst (g ++ `grid), mkRawNatLit mask, test] n (g ++ `cells)
    (cells.toArray.mapIdx fun j b => (if mask.testBit j then b else .nil).sq G) 1

macro "leads " n:ident g:ident t:ident f:str : command =>
  `(run_cmd liftCoreM <| proveFile $(quote n.getId) $(quote g.getId) $(mkIdent (g.getId ++ `grid)) $(mkIdent (g.getId ++ `cells)) (mkConst $(quote t.getId)) $f)

/-- no regions pass -/
def never : St → Bool := fun _ => false

elab "exclude_all " n:ident g:ident dir:str : command => do
  let files ← System.FilePath.readDir dir.getString
  let groups := (files.filterMap (·.path.fileStem.bind String.toNat?)).qsort (· < ·)
  let (thm, list) := (fun m : Nat => mkIdent (n.getId.str s!"g{m}"), mkIdent (n.getId.str "groups"))
  for m in groups do elabCommand (← `(leads $(thm m) $g $(mkIdent ``never) $(quote s!"{dir.getString}/{m}.txt")))
  let all ← groups.foldrM (fun m t => `(List.forall_mem_cons.2 ⟨$(thm m), $t⟩)) (← `(List.forall_mem_nil _))
  elabCommand (← `(def $list : List Nat := $(quote groups.toList)))
  elabCommand (← `(theorem $n : ∀ m ∈ $list, Leads $(mkIdent (g.getId ++ `grid)) m never $(mkIdent (g.getId ++ `cells)) := $all))
