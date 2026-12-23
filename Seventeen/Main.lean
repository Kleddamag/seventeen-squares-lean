import Seventeen.Bidwell.Packing
import Seventeen.Meaning.Groups
import Seventeen.Meaning.Captured
import Seventeen.Best.Found
import Seventeen.Best.Rigid
import Seventeen.Best.Loose

/-! # The smallest square that holds seventeen unit squares is Bidwell's, and all packings in it

- `Bidwell/Family.lean`, `Bidwell/Packing.lean`: the packings of `AllBest.lean` exist.
- `Cells/Cover.lean`, `Meaning/Groups.lean`, `Meaning/Captured.lean`: every packing in a box of side at most 4.6756 has an image in the table of `Cells/Table.lean`.
- `LastStep/NoSmaller.lean`: no box smaller than Bidwell's has a packing in this table.
- `Best/Rigid.lean`, `Best/Loose.lean`, `Best/Found.lean`: in Bidwell's box the packings in this table are those of `AllBest.lean`. -/
open Set

/-- **Bidwell's side is the smallest side of a square that holds seventeen unit squares.** A packing with a smaller side
would have a place in the table, and there the last step excludes it. -/
theorem goal : Goal := by
  obtain ⟨a, b, L, hL, hp⟩ := upper
  refine ⟨a, b, L, hL, hp, fun S ⟨z, θ, h1, h2⟩ => not_lt.1 fun hlt => ?_⟩
  obtain ⟨⟨l1, l2⟩, no⟩ := lower hL
  -- a small box fits into one of side 4.6755
  have hS : max S 4.6755 ∈ Ico (4.6755 : ℝ) L := ⟨le_max_right .., max_lt hlt l1⟩
  have hS' := hS.2.trans l2
  have big : Icc 0 S ⊆ Icc 0 (max S 4.6755) := Icc_subset_Icc_right (le_max_left ..)
  obtain ⟨_, _, _, z, θ, h3, h4, _⟩ := Cover.search Cover.all_single Cover.all_impossible Cover.captured Cover.groups_cover hS'.le
    (z := z) (θ := θ) ⟨fun i => (h1 i).trans (prod_mono big big), h2⟩
  exact no _ hS h3 (fits_table ⟨hS.1, hS'.le⟩ h4)

/-- **All best packings.** The packings at Bidwell's side are exactly those of the family in `AllBest`, up to a symmetry of the box and a
renumbering. -/
theorem allBest : AllBest :=
  allBest_of_parts (found Cover.all_single Cover.all_impossible Cover.captured Cover.groups_cover) rigid loose (fun _ _ _ => family) same

/-- The first theorem for `minSide 17`, the infimum of all sides. -/
theorem minSide_17 : ∃ a b, Bidwell a b (minSide 17) := goal.minSide_eq
