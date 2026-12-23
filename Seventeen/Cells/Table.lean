/-! The table in which the certificates end and from which the last step (`LastStep/Angles.lean`, `LastStep/NoSmaller.lean`) starts: the seventeen squares by
name, in the order of their cells, and roughly their centres and angles.

    NW       P       NE
        B        G
    A        D       Q
        C       F
    V        E       W
    SW   U      O    SE
-/

namespace Sq
abbrev Q : Fin 17 := 0
abbrev V : Fin 17 := 1
abbrev O : Fin 17 := 2
abbrev W : Fin 17 := 3
abbrev P : Fin 17 := 4
abbrev A : Fin 17 := 5
abbrev U : Fin 17 := 6
abbrev F : Fin 17 := 7
abbrev D : Fin 17 := 8
abbrev C : Fin 17 := 9
abbrev E : Fin 17 := 10
abbrev G : Fin 17 := 11
abbrev B : Fin 17 := 12
abbrev NE : Fin 17 := 13
abbrev NW : Fin 17 := 14
abbrev SW : Fin 17 := 15
abbrev SE : Fin 17 := 16
end Sq

/-- The cells of these squares: Bidwell's packing leaves the cells 0, 2, 15 and 16 empty. -/
def home (i : Fin 17) : Fin 21 := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20].get i

/-- Smallest and largest `x`, `y` (in units of 1/500000, from the middle of the box) and `tan (θ/2)` (in units of 1/32768). -/
def rows (i : Fin 17) : Int × Int × Int × Int × Int × Int :=
  [
  (917700, 918900, 136600, 139400, -119, 118), (-918900, -895450, -419450, -415950, -319, 169),
  (358150, 419450, -918900, -865150, -3214, 4451), (908400, 918900, -419450, -410400, -619, 416),
  (3850, 6100, 917500, 918900, -119, 118), (-817650, -815100, 182250, 185100, 11512, 12484),
  (-419450, -416800, -918900, -916350, -119, 169), (341000, 345900, -116350, -111250, 11731, 12137),
  (-26900, -8700, 227450, 248450, 11731, 12823), (-392350, -352100, -141150, -94800, 9512, 13704),
  (-24550, 3000, -483850, -453250, 11662, 12172), (443700, 455900, 506650, 520800, -12172, -10600),
  (-452500, -446950, 521200, 527400, 11662, 12512), (888700, 918900, 893000, 918900, -1599, 1215),
  (-918900, -907350, 908600, 918900, -619, 619), (-918900, -916700, -918900, -916350, -119, 169),
  (858150, 918900, -918900, -910350, -619, 416)].get i
