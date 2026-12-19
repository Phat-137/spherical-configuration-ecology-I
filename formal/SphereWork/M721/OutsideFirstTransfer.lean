import SphereWork.M721.DegreeTransfer
import SphereWork.M721.ForceMatrixSound
import Mathlib.Tactic.Ring

/-! Real lower form for the middle and outer first-degree interval
matrices. The selected D² coefficient is lowered as a square term
before expansion, just as in the integer evaluator. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def outsideLowerMat (tau a b d E : ℝ)
    (k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3 : ℝ) : Mat6 :=
  let pen := 6*(1-tau)/tau
  let p1 := pen*((k1-mk1)^2+(j1-mj1)^2)+(3/2:ℝ)*r1^2
  let p2 := pen*((k2-mk2)^2+(j2-mj2)^2)+(3/2:ℝ)*r2^2
  let p3 := pen*((k3-mk3)^2+(j3-mj3)^2)+(3/2:ℝ)*r3^2
  (((Mat6.outer mk1 mk2 mk3).add (Mat6.outer mj1 mj2 mj3)).scale (2*(1-tau))).add
    ⟨a+E-p1,b+E-p2,d-p3,-E,0,0⟩

theorem outside_lower_matrix_le
    (k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3 X Y Z : ℝ)
    {tau a b d E0 E1 Q : ℝ} (ht : 0<tau) (ht1 : tau≤1) (hE : E0≤E1)
    (hQ : Q=2*(lin3 k1 k2 k3 X Y Z)^2+2*(lin3 j1 j2 j3 X Y Z)^2-
      (lin3 r1 r2 r3 X Y Z)^2/2+a*X^2+b*Y^2+d*Z^2+E1*(X-Y)^2) :
    (outsideLowerMat tau a b d E0 k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3).eval
      X Y Z≤Q := by
  have h := outside_Q1_two_squares X Y Z k1 k2 k3 j1 j2 j3 r1 r2 r3
    mk1 mk2 mk3 mj1 mj2 mj3 ht ht1 hE hQ
  refine (le_of_eq ?_).trans h
  unfold outsideLowerMat
  dsimp only
  rw [Mat6.eval_add,Mat6.eval_scale,Mat6.eval_add,Mat6.eval_outer,Mat6.eval_outer]
  simp only [Mat6.eval,quad3,lin3]
  ring

theorem outside_Q1_strict_of_enclosed
    (F : TickForce.Six)
    (k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3 X Y Z : ℝ)
    {tau a b d E0 E1 Q : ℝ} (ht : 0<tau) (ht1 : tau≤1) (hE : E0≤E1)
    (hQ : Q=2*(lin3 k1 k2 k3 X Y Z)^2+2*(lin3 j1 j2 j3 X Y Z)^2-
      (lin3 r1 r2 r3 X Y Z)^2/2+a*X^2+b*Y^2+d*Z^2+E1*(X-Y)^2)
    (hF : TickForce.strictlyPos F=true)
    (hM : (outsideLowerMat tau a b d E0 k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3).EnclosedBy
      (TickForce.asMat F)) (hn : X≠0 ∨ Y≠0 ∨ Z≠0) : 0<Q :=
  (TickForce.strict_matrix_sound hF hM hn).trans_le
    (outside_lower_matrix_le k1 k2 k3 j1 j2 j3 mk1 mk2 mk3 mj1 mj2 mj3 r1 r2 r3 X Y Z ht ht1 hE hQ)

end Sphere.Proofs.M721Work
