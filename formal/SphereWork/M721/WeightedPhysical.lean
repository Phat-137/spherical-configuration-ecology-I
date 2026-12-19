import SphereWork.M721.WeightedLedger
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Connect the signed arithmetic rows to the actual weighted
spherical derivatives. The order is fixed by the compiled edge ledger. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace

private lemma xyzInner (x y z x' y' z' : ℝ) :
    ⟪xyz x y z,xyz x' y' z'⟫=x*x'+y*y'+z*z' := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,xyz] <;> ring

def rowPosFrom : Fin 6 → Fin 8 := ![0,0,2,2,4,4]
def rowPosTo : Fin 6 → Fin 8 := ![5,7,4,6,6,7]
def rowNegFrom : Fin 6 → Fin 8 := ![0,0,2,2,5,5]
def rowNegTo : Fin 6 → Fin 8 := ![4,6,5,7,7,6]

set_option maxHeartbeats 1000000 in
lemma table_plus_dGram (a b u v x y z : ℝ) (i : Fin 6) :
    dGram (fourFixed a b u v x y z) (rowPosFrom i) (rowPosTo i)=tablePlus a b u v x y z i := by
  rw [dGram,fourFixed_explicit]
  fin_cases i <;>
    simp [explicitCube,xyzInner,rowPosFrom,rowPosTo,tablePlus,tableAngle,tableBase,tableAmp,
      Real.sin_sub,Real.cos_sub] <;> ring

set_option maxHeartbeats 1000000 in
lemma table_minus_dGram (a b u v x y z : ℝ) (i : Fin 6) :
    dGram (fourFixed a b u v x y z) (rowNegFrom i) (rowNegTo i)=tableMinus a b u v x y z i := by
  rw [dGram,fourFixed_explicit]
  fin_cases i <;>
    simp [explicitCube,xyzInner,rowNegFrom,rowNegTo,tableMinus,tableAngle,tableBase,tableAmp,
      Real.sin_sub,Real.cos_sub] <;> ring

lemma table_weighted_plus (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ) (i : Fin 6) :
    cubeWeightedEdge n a b u v x y z omega X Y Z db du dv (rowPosFrom i) (rowPosTo i) =
      (1+tablePlus a b u v x y z i)^n*tableEdgeSpeed a b u v x y z omega X Y Z db du dv 1 i := by
  dsimp only [cubeWeightedEdge]
  rw [table_plus_dGram]
  exact congrArg (fun t : ℝ => (1+tablePlus a b u v x y z i)^n*t)
    (table_edge_speed_plus a b u v x y z omega X Y Z db du dv i)

lemma table_weighted_minus (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ) (i : Fin 6) :
    cubeWeightedEdge n a b u v x y z omega X Y Z db du dv (rowNegFrom i) (rowNegTo i) =
      (1+tableMinus a b u v x y z i)^n*tableEdgeSpeed a b u v x y z omega X Y Z db du dv (-1) i := by
  dsimp only [cubeWeightedEdge]
  rw [table_minus_dGram]
  exact congrArg (fun t : ℝ => (1+tableMinus a b u v x y z i)^n*t)
    (table_edge_speed_minus a b u v x y z omega X Y Z db du dv i)

theorem actual_pair_force (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ) (i : Fin 6) :
    let theta := tableAngle x y z i
    let c := Real.cos theta
    let s := Real.sin theta
    let p := tableBase a b u v i
    let r := tableAmp a b u v i
    let t := 1+p*c
    let w := r*s
    let S := pairS t w n
    let L := pairL t w n
    let C := r^2*c*L-p*S
    let J := c*S-p*s^2*L
    let d := tableSlopeData a b u v db du dv i
    let k := tableAngleSpeed omega X Y Z i
    let F := cubeWeightedEdge n a b u v x y z omega X Y Z db du dv
    (F (rowPosFrom i) (rowPosTo i)+F (rowNegFrom i) (rowNegTo i))/2 =
      C*s*k+J*d.1+s^2*L*(p*d.1+r*d.2) := by
  dsimp only
  rw [table_weighted_plus,table_weighted_minus]
  simpa only [tablePlus,tableMinus,tableEdgeSpeed,add_assoc,sub_eq_add_neg,one_mul,neg_one_mul] using
    pair_force_contribution n (tableBase a b u v i) (tableAmp a b u v i)
      (Real.cos (tableAngle x y z i)) (Real.sin (tableAngle x y z i))
      (tableSlopeData a b u v db du dv i).1 (tableSlopeData a b u v db du dv i).2
      (tableAngleSpeed omega X Y Z i)

end Sphere.Proofs.M721Work
