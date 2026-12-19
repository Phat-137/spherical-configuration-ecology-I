import SphereTasks.Part3
import SphereWork.M341.Assembly
import SphereWork.M341.Batches.R05
import SphereWork.M341.Batches.R06
import SphereWork.M341.Batches.R07
import SphereWork.M341.Batches.R08
import SphereWork.M341.Batches.R09
import SphereWork.M341.Batches.R10
import SphereWork.M341.Batches.R11
import SphereWork.M341.Batches.R12
import SphereWork.M341.Batches.R13
import SphereWork.M341.Batches.R14
import SphereWork.M341.Batches.R15
import SphereWork.M341.Batches.R16
import SphereWork.M341.Batches.R17
import SphereWork.M341.Batches.R18
import SphereWork.M341.Batches.R19
import SphereWork.M341.Batches.R20
import SphereWork.M341.Batches.R21
import SphereWork.M341.Batches.R22
import SphereWork.M341.Batches.R23
import SphereWork.M341.Batches.R24

/-!
# Exclusion far from equality for the maximum four-point sum

The twenty adjacent intervals cover 1/20 ≤ d ≤ 1/4, including both
boundary values. Each batch certifies an exact finite split tree.
The geometry and the soundness proof are independent of the tree search.
-/

namespace Sphere.Proofs

open Sphere.Tasks
open Sphere.Work.M341.Far

theorem verifiedM341
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340) : M341 := by
  apply exclusion hM336 hM337 hM338 hM339 hM340
  intro i
  fin_cases i
  · exact Fast.Witness.root05
  · exact Fast.Witness.root06
  · exact Fast.Witness.root07
  · exact Fast.Witness.root08
  · exact Fast.Witness.root09
  · exact Fast.Witness.root10
  · exact Fast.Witness.root11
  · exact Fast.Witness.root12
  · exact Fast.Witness.root13
  · exact Fast.Witness.root14
  · exact Fast.Witness.root15
  · exact Fast.Witness.root16
  · exact Fast.Witness.root17
  · exact Fast.Witness.root18
  · exact Fast.Witness.root19
  · exact Fast.Witness.root20
  · exact Fast.Witness.root21
  · exact Fast.Witness.root22
  · exact Fast.Witness.root23
  · exact Fast.Witness.root24

end Sphere.Proofs
