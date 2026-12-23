import Seventeen.Meaning.Bridge
import Seventeen.Certificates.TwinsTests
import Seventeen.Certificates.Grid48Tests
import Seventeen.Certificates.Grid116Tests
import Seventeen.Certificates.Groups48_1
import Seventeen.Certificates.Groups48_2
import Seventeen.Certificates.Groups48_3
import Seventeen.Certificates.Groups48_4
import Seventeen.Certificates.Group1982462

/-! What the certificates show. -/
namespace Cover

/-- No cell holds two squares. -/
theorem all_single : ∀ c ∈ [0, 1, 9, 13, 17], Single c := single Twins.ok Twins.start fun p hp =>
  twin_groups _ ((by decide +kernel : ∀ p ∈ pairs, 2 ^ p.1 + 2 ^ p.2 ∈ twin_groups.groups) p hp)

/-- The impossible groups: 73 on the grid of 48 bins, and one on the fine grid. -/
def groups : List ℕ := 1982462 :: (groups48_1.groups ++ groups48_2.groups ++ groups48_3.groups ++ groups48_4.groups)

theorem coarse {g : ℕ} : Leads Grid48.grid g never Grid48.cells → Impossible g := Reach.start.never Grid48.ok Grid48.start
theorem fine : Impossible 1982462 :=
  (Reach.start.cases (by decide) (Place.two_boxes (by decide) (by decide) (by decide)) Grid116.ok Grid116.start Low.leads).never Grid116.ok High.start High.leads

theorem all_impossible : ∀ g ∈ groups, Impossible g := by
  simp only [groups, List.forall_mem_cons, List.forall_mem_append]
  exact ⟨fine, ⟨⟨fun g h => coarse (groups48_1 g h), fun g h => coarse (groups48_2 g h)⟩, fun g h => coarse (groups48_3 g h)⟩, fun g h => coarse (groups48_4 g h)⟩

/-- These groups are enough. -/
theorem groups_cover : covers (bidwell :: groups) := by intro a; fin_cases a <;> decide +kernel
end Cover
