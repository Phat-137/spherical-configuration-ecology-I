import SphereWork.M528.CPV.FinalFromLocalRigidity
import SphereWork.M528.M8Audit.CapMinNearVertex

/-!
# Final assembly from vertex-regime rigidity

Combines `M8Audit.capMin_shape_eq_vertexZ_of_near` (local rigidity of
cap-minimizers near the mirror vertex, assuming `CapMinVertexRegimeRigid`)
with `CPV.verifiedM528_of_local_rigidity` to obtain `M528`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.CPV

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work

theorem verifiedM528_of_vertexRegimeRigid
    (hvert : ∀ (hM523 : M523) (hM524 : M524),
      Sphere.Proofs.M528Work.M8Audit.CapMinVertexRegimeRigid hM523 hM524)
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 := by
  refine verifiedM528_of_local_rigidity ?_ hM507 hM509 hM512 hM518 hM520 hM521
    hM523 hM524 hM525 hM526 hM527
  intro hM523' hM524'
  obtain ⟨κg, hκg, δr, hδr, hclose⟩ :=
    Sphere.Proofs.M528Work.M8Audit.capMin_shape_eq_vertexZ_of_near
      hM518 hM520 hM521 hM523' hM524' hM525 (hvert hM523' hM524')
  refine ⟨κg / 2, by linarith, δr, hδr, ?_⟩
  intro δ hδ hδlt s hs X hX hdist
  apply hclose δ hδ hδlt s hs X hX
  have hlt : (κg / 2) * δ < κg * δ := by nlinarith [hδ, hκg]
  linarith

end Sphere.Proofs.M528Work.CPV
