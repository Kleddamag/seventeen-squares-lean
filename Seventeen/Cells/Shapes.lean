import Seventeen.Checker.Grid

/-! The 21 cells for the centres of the squares: convex polygons, given by their corners counterclockwise, measured from
the middle of the box in units of 1/20000. -/

/-- Five cells: at the right wall above and below the axis, next to the middle, on the diagonal, and in the upper right
corner. The last one is not convex, it has an outer and an inner part. No cell holds two centres of a packing, but the
hull of these two parts can: `twins` takes the parts one by one, and only `places` takes the hull. -/
def base : Nat → List (List (Int × Int))
  | 0 => [[(36756, 0), (36756, 18160), (31400, 18900), (23760, 17440), (20000, 8400), (26620, 0)]]
  | 1 => [[(36756, 0), (26620, 0), (20000, -8400), (23760, -17440), (31400, -18900), (36756, -18160)]]
  | 2 => [[(7700, -6340), (20000, -8400), (26620, 0), (20000, 8400), (7700, 6340)]]
  | 3 => [[(7700, 6340), (20000, 8400), (23760, 17440), (17440, 23760), (8400, 20000), (6340, 7700)]]
  | _ => [[(36756, 36756), (18160, 36756), (18900, 31400), (31400, 18900), (36756, 18160)],
      [(31400, 18900), (18900, 31400), (17440, 23760), (23760, 17440)]]

/-- Cell 0 is in the middle; then come the cells of `base`, each in its four positions. -/
def polys (c : Nat) : List (List (Int × Int)) :=
  if c = 0 then [[(7700, -6340), (7700, 6340), (6340, 7700), (-6340, 7700), (-7700, 6340), (-7700, -6340),
    (-6340, -7700), (6340, -7700)]]
  else (base ((c - 1) / 4)).map (·.map (quart ((c - 1) % 4)))
