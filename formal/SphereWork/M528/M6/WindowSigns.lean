import SphereWork.M528.M6.NumericWindow
import SphereWork.M528.M6.VertexPlusWindow
import SphereWork.M528.M3Win.WindowVertexContact
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M3Win.VertexSigns

/-!
# Uniform signs on the critical window

Combines the numeric window bounds with the sequence compactness argument for
the plus vertex curve, producing the window-uniform positive contact package
for the mirror-vertex branch.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M6

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

theorem firstVar_vertex_plus_window_rho0 (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ ρ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1) (sevenRho0 hM523 hM524 + 1),
        firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
          (cvel (vCurvePlus δ)) < 0 := by
  refine firstVar_vertex_plus_window hM523 ?_
  exact vertex_plus_window_hU2 hM523 hM524

theorem positiveContact7_vertex_window_proved
    (hM521 : M521) (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ ρ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1) (sevenRho0 hM523 hM524 + 1),
        Sphere.Proofs.M528Work.M3P.positiveContact7 (vertexZ δ) (codeM + δ)
          (softExp (sevenThreshold + ρ * δ)) := by
  obtain ⟨δP, hδP, hsignP⟩ := firstVar_vertex_plus_window_rho0 hM523 hM524
  obtain ⟨δM, hδM, hsignM⟩ :=
    Sphere.Proofs.M528Work.M3Win.firstVar_vertex_minus_window (hM523 := hM523)
      (ρL := sevenRho0 hM523 hM524 - 1) (ρU := sevenRho0 hM523 hM524 + 1)
  obtain ⟨δ0, hδ0, hpc⟩ := Sphere.Proofs.M528Work.M3Win.positiveContact7_vertexZ_window
    hM521 hM523 ⟨δP, hδP, hsignP⟩ ⟨δM, hδM, hsignM⟩
  refine ⟨δ0, hδ0, fun δ hδ hlt ρ hρ => ?_⟩
  exact (Sphere.Proofs.M528Work.M3Win.positiveContact7_bridge (vertexZ δ) (codeM + δ)
    (softExp (sevenThreshold + ρ * δ))).mpr (hpc δ hδ hlt ρ hρ)

end Sphere.Proofs.M528Work.M6
