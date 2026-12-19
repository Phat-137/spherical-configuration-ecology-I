import SphereTasks.Part5
import SphereWork.M528.M102Aux

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks

/-- `HasType` depends only on the congruence class `shape`. -/
lemma hasType_of_shape_eq {n : ℕ} {X Y : Points n} (h : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) : HasType X G L ↔ HasType Y G L :=
  (Sphere.Proofs.verifiedM102).1 n X Y h G L

end M528Work
end Sphere.Proofs
