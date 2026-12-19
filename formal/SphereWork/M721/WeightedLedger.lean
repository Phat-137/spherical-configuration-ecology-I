import SphereWork.M721.PairedForceExact
import Mathlib.Tactic.Ring

/-! Every actual unordered spherical edge occurs exactly once in the
weighted sum. Reflection identifies both the inner product and the
directional derivative before the coefficients are combined. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped BigOperators

def cubeWeightedEdge (n : ℕ) (a b u v x y z omega sx sy sz db du dv : ℝ)
    (i j : Fin 8) : ℝ :=
  let X := fourFixed a b u v x y z
  let V := cubeVelocity b u v x y z omega sx sy sz db du dv a
  (1+dGram X i j)^n*edgeD X V i j

set_option maxHeartbeats 1100000 in
theorem cube_weighted_ledger (n : ℕ) (a b u v x y z omega sx sy sz db du dv : ℝ) :
    let X := fourFixed a b u v x y z
    let V := cubeVelocity b u v x y z omega sx sy sz db du dv a
    let F := cubeWeightedEdge n a b u v x y z omega sx sy sz db du dv
    edgePowerD X V n =
      2*(F 0 5+F 0 4)+2*(F 0 7+F 0 6)+2*(F 2 4+F 2 5)+2*(F 2 6+F 2 7)+
      (F 4 6+F 5 7)+(F 4 7+F 5 6)+2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7 := by
  let F := cubeWeightedEdge n a b u v x y z omega sx sy sz db du dv
  have h0 : F 1 4=F 0 4 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 4
  have h1 : F 1 5=F 0 5 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 5
  have h2 : F 1 6=F 0 6 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 6
  have h3 : F 1 7=F 0 7 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 7
  have h4 : F 3 4=F 2 4 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 2 4
  have h5 : F 3 5=F 2 5 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 2 5
  have h6 : F 3 6=F 2 6 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 2 6
  have h7 : F 3 7=F 2 7 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 2 7
  have h8 : F 1 2=F 0 3 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 3
  have h9 : F 1 3=F 0 2 :=
    cube_weighted_flip n a b u v x y z omega sx sy sz db du dv 0 2
  change (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j), F i j) =
    2*(F 0 5+F 0 4)+2*(F 0 7+F 0 6)+2*(F 2 4+F 2 5)+2*(F 2 6+F 2 7)+
      (F 4 6+F 5 7)+(F 4 7+F 5 6)+2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7
  rw [sum_pairs_eight]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  ring

end Sphere.Proofs.M721Work
