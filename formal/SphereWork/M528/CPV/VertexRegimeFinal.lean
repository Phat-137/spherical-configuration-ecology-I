import SphereWork.M528.CPV.FinalAssembly
import SphereWork.M528.CPV.VertexRegime2Copy

/-!
# Final assembly of `M528`

Instantiates `M8Audit.CapMinVertexRegimeRigid` with the vertex-regime rigidity
`M5D5.capMin_vertex_regime_eq`, then applies
`CPV.verifiedM528_of_vertexRegimeRigid`.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.CPV

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work

/-- Vertex-regime rigidity for every code parameter, packaged in the form
consumed by `M8Audit.capMin_shape_eq_vertexZ_of_near`. -/
theorem vertexRegimeRigid_all :
    ∀ (hM523 : M523) (hM524 : M524),
      Sphere.Proofs.M528Work.M8Audit.CapMinVertexRegimeRigid hM523 hM524 :=
  fun hM523 hM524 =>
    Sphere.Proofs.M528Work.M5D5.capMin_vertex_regime_eq hM523 hM524

/-- Final `M528` theorem. -/
theorem verifiedM528_cpv
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 :=
  verifiedM528_of_vertexRegimeRigid vertexRegimeRigid_all
    hM507 hM509 hM512 hM518 hM520 hM521 hM523 hM524 hM525 hM526 hM527

end Sphere.Proofs.M528Work.CPV
