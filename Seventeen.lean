-- What is claimed
import Seventeen.Statement
import Seventeen.AllBest
-- Geometry: when two squares are apart, when a point lies in a polygon, how to calculate with real numbers
import Seventeen.Geometry.Separation
import Seventeen.Geometry.Polygon
import Seventeen.Geometry.Ball
-- Bidwell's packing exists, and with it a whole family
import Seventeen.Bidwell.Numbers
import Seventeen.Bidwell.Family
import Seventeen.Bidwell.Packing
-- The checker for certificates, and the proof that it is right
import Seventeen.Checker.Check
import Seventeen.Checker.Grid
import Seventeen.Checker.Load
import Seventeen.Checker.MakeGrid
import Seventeen.Checker.Normals
import Seventeen.Checker.Lanes
import Seventeen.Checker.Step
import Seventeen.Checker.Run
import Seventeen.Checker.Sound
-- The box is divided into 21 cells: which groups of cells have to be excluded
import Seventeen.Cells.Shapes
import Seventeen.Cells.Cells
import Seventeen.Cells.Table
import Seventeen.Cells.TableBalls
import Seventeen.Cells.Cover
-- The certificates: no two squares in one cell, and 74 impossible groups of cells
import Seventeen.Certificates.CellPlaces
import Seventeen.Certificates.Twins
import Seventeen.Certificates.TwinsTests
import Seventeen.Certificates.Grid48
import Seventeen.Certificates.Grid48Tests
import Seventeen.Certificates.Groups48_1
import Seventeen.Certificates.Groups48_2
import Seventeen.Certificates.Groups48_3
import Seventeen.Certificates.Groups48_4
import Seventeen.Certificates.Grid116
import Seventeen.Certificates.Grid116Tests
import Seventeen.Certificates.Group1982462
-- The one group that remains, Bidwell's: three stages lead its squares into a small table
import Seventeen.Chain.After
import Seventeen.Chain.Stage1
import Seventeen.Chain.Stage2
import Seventeen.Chain.Stage2Tests
import Seventeen.Chain.Stage3
import Seventeen.Chain.Stage3Tests
import Seventeen.Chain.End
-- What the certificates mean for packings
import Seventeen.Meaning.Bridge
import Seventeen.Meaning.Groups
import Seventeen.Meaning.Captured
-- The last step: near Bidwell's packing there is no smaller one
import Seventeen.LastStep.Contacts
import Seventeen.LastStep.Angles
import Seventeen.LastStep.NoSmaller
-- All best packings: in Bidwell's box thirteen squares can't move, and four only as `AllBest.lean` says
import Seventeen.Best.Parts
import Seventeen.Best.Rigid
import Seventeen.Best.Loose
import Seventeen.Best.Found
-- Everything together
import Seventeen.Main

/-! # The smallest square that holds seventeen unit squares is Bidwell's, and all packings in it

`Goal` is stated in `Seventeen/Statement.lean`, `AllBest` in `Seventeen/AllBest.lean`. The build stops here if one of them is not proved, or if a
proof needs more than the three standard axioms of Lean. -/
example : Goal := goal
/-- info: 'goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goal
example : AllBest := allBest
/-- info: 'allBest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allBest
