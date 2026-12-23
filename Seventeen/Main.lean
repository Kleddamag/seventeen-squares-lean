import Seventeen.Bidwell.Packing
import Seventeen.LastStep.NoSmaller
import Seventeen.Meaning.Groups
import Seventeen.Meaning.Captured

/-! # The smallest square that holds seventeen unit squares is Bidwell's

`Upper`: the packing exists. `Cover`, `Groups`, `Captured`: every packing in a box of side at most 4.6756 has an image in the table of `Rows`.
`Lower`: no box smaller than Bidwell's has a packing in this table. -/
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
  obtain ⟨z, θ, h3, h4⟩ := Cover.search Cover.all_single Cover.all_impossible Cover.captured Cover.groups_cover hS'.le
    ⟨z, θ, fun i => (h1 i).trans (prod_mono big big), h2⟩
  exact no _ hS h3 (fits_table ⟨hS.1, hS'.le⟩ h4)

/-- The same for `minSide 17`, the infimum of all sides. -/
theorem minSide_17 : ∃ a b, Bidwell a b (minSide 17) := goal.minSide_eq
