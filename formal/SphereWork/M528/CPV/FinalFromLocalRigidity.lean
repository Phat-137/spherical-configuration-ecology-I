import SphereWork.M528.CPV.VertexLocalTypeReduction
import SphereWork.M528.M8.GapCClosed
import SphereWork.M528.M8.CenterFromGapC
import SphereWork.M528.M8.BranchReduction
import SphereWork.M528.Support.M501
import SphereWork.M528.Support.M110
import SphereWork.M528.Support.M129
import SphereWork.M528.Support.M130
import SphereWork.M528.M101Aux
import SphereWork.M528.M102Aux

/-!
# Final assembly from local rigidity of vertex cap-minimizers

The centre branch local type is already closed from `GapC`
(`M8.centerLocalType_of_gapC` + `M8.gapC_proved`).  Combining it with
`CPV.vertexLocalType_of_local_rigidity` and `M8.verifiedM528_of_branches`
gives `M528` from a single uniform local rigidity statement for cap-minimizers
near the mirror vertex.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.CPV

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work

/-- Uniform local rigidity of cap-minimizers near the mirror vertex on the
critical window. -/
def VertexLocalRigidity (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κr > 0, ∃ δr > 0, ∀ δ, 0 < δ → δ < δr →
    ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
    ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
      dist (shape X) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) < κr * δ →
      shape X = shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))

/-- `M528` from uniform local rigidity of vertex cap-minimizers. -/
theorem verifiedM528_of_local_rigidity
    (hrigid : ∀ (hM523 : M523) (hM524 : M524), VertexLocalRigidity hM523 hM524)
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 := by
  have hM501 : M501 := verifiedM501 verifiedM101 verifiedM102
    (verifiedM110 verifiedM101 verifiedM102) (verifiedM130 verifiedM129)
  refine Sphere.Proofs.M528Work.M8.verifiedM528_of_branches
    (fun hM523' hM524' {c} hc =>
      Sphere.Proofs.M528Work.M8.centerLocalType_of_gapC hM501 hM521
        hM523' hM524' hc
        (Sphere.Proofs.M528Work.M8.gapC_proved hM521 hM523' hM524' c hc))
    (fun hM523' hM524' {c} hc =>
      Sphere.Proofs.M528Work.CPV.vertexLocalType_of_local_rigidity
        hM501 hM521 hM523' hM524' hc (hrigid hM523' hM524'))
    hM507 hM509 hM512 hM518 hM520 hM521 hM523 hM524 hM525 hM526 hM527

end Sphere.Proofs.M528Work.CPV
