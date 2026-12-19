import SphereTasks.Part6
import SphereWork.M617.Conclusion

/-!
## M617. The half-turn branch

The six input propositions are used through their original parameters.
Base and Local specialize coordinate, slice and variation calculations
from the same repository, with sources identified in the individual
modules. No auxiliary result from a different delivery is imported.

The reduced minimum is on the boundary v = -s^5. Its ten preimages
are congruent. A quadratic lower estimate on the plane and the
strictly positive stable Hessian give positivity on the slice. Finally,
localization at the bipyramid gives global uniqueness up to isometry.
-/
namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM617 (hM606 : M606) (hM611 : M611) (hM612 : M612) (hM613 : M613)
    (hM614 : M614) (hM616 : M616) : M617 := by
  obtain ⟨W,P,h⟩ := Sphere.M617.Local.branch_model hM606 hM612
  exact Sphere.M617.Local.branch_exists hM611 h hM613 hM614 hM616

end Sphere.Proofs
