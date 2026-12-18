import SphereTasks.Part6
import SphereWork.M614.Differences

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM614 (hM610 : M610) (hM612 : M612) : M614 := by
  constructor
  · intro W P hr
    rw [M614Work.inverse_difference hM610 hr]
    norm_num
  · obtain ⟨W,P,hr⟩ := M614Work.log_branch hM612
    refine ⟨W,P,hr,?_⟩
    rw [M614Work.log_difference hM610 hr]
    norm_num

end Sphere.Proofs
