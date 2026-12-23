import Seventeen.Checker.Grid
import Seventeen.Cells.Shapes
/-! The cells as places for the checker. -/

/-- a square with its centre in the convex hull of these points, which are given in units of 1/20000, and with any angle -/
def hullPlace (l : List (Int × Int)) : Place := ⟨l.map fun v => (25 * v.1, 25 * v.2), [((1, 0), (0, 1))]⟩
def noPlace : Place := ⟨[], []⟩

/-- The 21 cells; for the corner cells their convex hull. -/
def places (c : Nat) : Place := hullPlace (polys c).flatten

/-- One cell of each kind, the corner cell in its two parts: wall 0, side 1, diagonal 2, centre 3, corner 4 and 5. -/
def kinds : List (List (Int × Int)) := [1, 9, 13, 0, 17].flatMap polys
/-- Each of them twice, for the proof that no cell holds two squares. -/
def twins (c : Nat) : Place := (kinds[c / 2]?).elim noPlace hullPlace

/-- the places `P`, but the square in place `c` is in `A` -/
def put (P : Nat → Place) (c : Nat) (A : Place) (j : Nat) : Place := if j = c then A else P j
/-- the two cases of group 1982462: the square of cell 6 lies below or above a line -/
def lowCase : Nat → Place := put places 6 ⟨rect (0, 500000) (472500, 845000), (places 6).arcs⟩
def highCase : Nat → Place := put places 6 ⟨rect (0, 845000) (472500, 918900), (places 6).arcs⟩
