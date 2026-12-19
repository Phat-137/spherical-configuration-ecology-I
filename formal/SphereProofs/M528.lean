import SphereTasks.Part5
import SphereWork.M528.CPV.VertexRegimeFinal

/-!
# M528：七点两个不同极小类在有限指数处共存

Reduced to `Sphere.Proofs.M528Work.CPV.verifiedM528_cpv`, which combines the
centre branch (`M8.GapCClosed.gapC_proved`) with the mirror-vertex branch
(`CPV.vertexLocalType_of_local_rigidity`, fed by vertex-regime rigidity
`M5D5.capMin_vertex_regime_eq` and branch separation
`M8Audit.center_vertex_shape_sep_of_gapC`).
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs

open Sphere Sphere.Tasks

theorem verifiedM528 (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 :=
  Sphere.Proofs.M528Work.CPV.verifiedM528_cpv
    hM507 hM509 hM512 hM518 hM520 hM521 hM523 hM524 hM525 hM526 hM527

end Sphere.Proofs
