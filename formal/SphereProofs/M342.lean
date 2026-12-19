import SphereTasks.Part3
import SphereWork.M342.Audit.FinalAssembly
import SphereWork.M342.CanonToCheckTree

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM342
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340) : M342 :=
  Sphere.Work.M342.Audit.verifiedM342_of_checkTree
    hM336 hM337 hM338 hM339 hM340
    Sphere.Work.M342.CanonBridge.greedyCTrees_checkTree_canon

end Sphere.Proofs
