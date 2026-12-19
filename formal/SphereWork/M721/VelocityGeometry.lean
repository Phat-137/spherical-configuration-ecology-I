import SphereWork.M721.GeometryLedger
import SphereTasks.Part4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The numerical certificate's witness is a tangent speed, not an
arbitrary seven-parameter real vector. The following coordinates build it
directly, preserving the specified mirror on the eight labeled points.
Thus no appeal to a numerical differentiation step is needed. -/
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace
noncomputable section

private def rPoint (θ X Y Z : ℝ) : E :=
  xyz (X*Real.cos θ-Y*Real.sin θ) (X*Real.sin θ+Y*Real.cos θ) Z

private def rVelocity (θ X Y dX dY dZ k : ℝ) : E :=
  xyz (dX*Real.cos θ-dY*Real.sin θ-k*(X*Real.sin θ+Y*Real.cos θ))
      (dX*Real.sin θ+dY*Real.cos θ+k*(X*Real.cos θ-Y*Real.sin θ)) dZ

private lemma inner_3 (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    ⟪xyz x₀ x₁ x₂,xyz y₀ y₁ y₂⟫=x₀*y₀+x₁*y₁+x₂*y₂ := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,xyz] <;> ring

private lemma rotate_dot_speed (θ X Y Z dX dY dZ k : ℝ) :
    ⟪rPoint θ X Y Z,rVelocity θ X Y dX dY dZ k⟫ = X*dX+Y*dY+Z*dZ := by
  simp only [rPoint,rVelocity,inner_3]
  linear_combination (X*dX+Y*dY)*Real.sin_sq_add_cos_sq θ

/-- Derivative of an unordered Gram edge, with a signed angle difference.
The angular term is written in a form compatible with the two-state force
recurrence. The formula is purely polynomial after the sine/cosine-subtraction
identities; no differentiation of an interval enclosure is needed. -/
private lemma rotate_edge_speed (θ φ X Y Z A B C dX dY dZ dA dB dC k l : ℝ) :
    ⟪rVelocity θ X Y dX dY dZ k,rPoint φ A B C⟫ +
      ⟪rPoint θ X Y Z,rVelocity φ A B dA dB dC l⟫ =
      (dX*A+X*dA+dY*B+Y*dB)*Real.cos (θ-φ) +
      (dX*B+X*dB-dY*A-Y*dA)*Real.sin (θ-φ) +
      (k-l)*((X*B-Y*A)*Real.cos (θ-φ)-
        (X*A+Y*B)*Real.sin (θ-φ)) + dZ*C+Z*dC := by
  simp only [rPoint,rVelocity,inner_3,Real.sin_sub,Real.cos_sub]
  ring

private lemma mirror_xyz (X Y Z : ℝ) :
    reflection mirrorNormal (xyz X Y Z) = xyz X Y (-Z) := by
  unfold reflection mirrorNormal
  rw [inner_3]
  ext j
  fin_cases j <;> simp [xyz] <;> ring

def cubeSignSwap : Fin 8 → Fin 8 := ![1,0,3,2,4,5,6,7]

private def rotCube (a b u v x y z : ℝ) : Points 8 :=
  ![rPoint 0 a 0 (rimRadius a),rPoint 0 a 0 (-rimRadius a),
    rPoint z (-b) 0 (rimRadius b),rPoint z (-b) 0 (-rimRadius b),
    rPoint x u (rimRadius u) 0,rPoint x u (-rimRadius u) 0,
    rPoint y (-v) (rimRadius v) 0,rPoint y (-v) (-rimRadius v) 0]

private lemma cube_rot (a b u v x y z : ℝ) :
    fourFixed a b u v x y z=rotCube a b u v x y z := by
  rw [fourFixed_explicit]
  funext i
  fin_cases i <;> simp [explicitCube,rotCube,rPoint] <;>
    congr 1 <;> ring

def cubeVelocity (b u v x y z ω sx sy sz db du dv : ℝ) (a : ℝ) : Points 8 :=
  let dB := -(b*db/rimRadius b)
  let dU := -(u*du/rimRadius u)
  let dV := -(v*dv/rimRadius v)
  ![rVelocity 0 a 0 0 0 0 ω,rVelocity 0 a 0 0 0 0 ω,
    rVelocity z (-b) 0 (-db) 0 dB sz,rVelocity z (-b) 0 (-db) 0 (-dB) sz,
    rVelocity x u (rimRadius u) du dU 0 sx,rVelocity x u (-rimRadius u) du (-dU) 0 sx,
    rVelocity y (-v) (rimRadius v) (-dv) dV 0 sy,
    rVelocity y (-v) (-rimRadius v) (-dv) (-dV) 0 sy]

lemma cube_reflect_position (a b u v x y z : ℝ) (i : Fin 8) :
    reflection mirrorNormal (fourFixed a b u v x y z i) =
      fourFixed a b u v x y z (cubeSignSwap i) := by
  rw [cube_rot]
  fin_cases i <;> simp [rotCube,cubeSignSwap,rPoint,mirror_xyz]

lemma cube_reflect_velocity (b u v x y z ω sx sy sz db du dv a : ℝ) (i : Fin 8) :
    reflection mirrorNormal (cubeVelocity b u v x y z ω sx sy sz db du dv a i) =
      cubeVelocity b u v x y z ω sx sy sz db du dv a (cubeSignSwap i) := by
  fin_cases i <;> simp [cubeVelocity,cubeSignSwap,rVelocity,mirror_xyz]

lemma cubeVelocity_tangent (a b u v x y z ω sx sy sz db du dv : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1) :
    Tangent (fourFixed a b u v x y z) (cubeVelocity b u v x y z ω sx sy sz db du dv a) := by
  have hB : rimRadius b ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hb)).ne'
  have hU : rimRadius u ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hu)).ne'
  have hV : rimRadius v ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hv)).ne'
  intro i
  rw [cube_rot]
  fin_cases i <;> simp [rotCube,cubeVelocity,rotate_dot_speed] <;>
    field_simp [hB,hU,hV] <;> ring

lemma cubeVelocity_mirror {a b u v x y z : ℝ} (hX : Configuration (fourFixed a b u v x y z))
    (ω sx sy sz db du dv : ℝ) (i j : Fin 8)
    (hij : reflection mirrorNormal (fourFixed a b u v x y z i)=fourFixed a b u v x y z j) :
    reflection mirrorNormal (cubeVelocity b u v x y z ω sx sy sz db du dv a i) =
      cubeVelocity b u v x y z ω sx sy sz db du dv a j := by
  rw [cube_reflect_position] at hij
  rw [←hX.1 hij]
  exact cube_reflect_velocity b u v x y z ω sx sy sz db du dv a i


/- Signed row derivatives in exactly the order (P,L), (N,L), (P,R),
(N,R), (P,N same sign), (P,N opposite sign) of the numeric certificate. -/
def tableSlopeData (a b u v db du dv : ℝ) : Fin 6 → ℝ × ℝ :=
  let U := rimRadius u
  let V := rimRadius v
  let dU := -(u*du/U)
  let dV := -(v*dv/V)
  ![(a*du,a*dU),(-a*dv,a*dV),(-b*du-u*db,b*dU+U*db),
    (b*dv+v*db,b*dV+V*db),
    (dU*V+U*dV-du*v-u*dv,du*V+u*dV+dv*U+v*dU),
    (-dU*V-U*dV-du*v-u*dv,dv*U+v*dU-du*V-u*dV)]

def tableAngleSpeed (ω sx sy sz : ℝ) : Fin 6 → ℝ :=
  ![sx-ω,sy-ω,sx-sz,sy-sz,sx-sy,sx-sy]

def tableEdgeSpeed (a b u v x y z ω sx sy sz db du dv : ℝ)
    (sgn : ℝ) (i : Fin 6) : ℝ :=
  let θ := tableAngle x y z i
  let k := tableAngleSpeed ω sx sy sz i
  let p := tableBase a b u v i
  let r := tableAmp a b u v i
  let dp := (tableSlopeData a b u v db du dv i).1
  let dr := (tableSlopeData a b u v db du dv i).2
  dp*Real.cos θ-p*Real.sin θ*k+sgn*(dr*Real.sin θ+r*Real.cos θ*k)

private def plusFrom : Fin 6 → Fin 8 := ![0,0,2,2,4,4]
private def minusFrom : Fin 6 → Fin 8 := ![0,0,2,2,5,5]
private def plusTo : Fin 6 → Fin 8 := ![5,7,4,6,6,7]
private def minusTo : Fin 6 → Fin 8 := ![4,6,5,7,7,6]

set_option maxHeartbeats 1200000 in
theorem table_edge_speed_plus (a b u v x y z ω sx sy sz db du dv : ℝ) (i : Fin 6) :
    edgeD (fourFixed a b u v x y z) (cubeVelocity b u v x y z ω sx sy sz db du dv a)
      (plusFrom i) (plusTo i) = tableEdgeSpeed a b u v x y z ω sx sy sz db du dv 1 i := by
  rw [cube_rot]
  fin_cases i <;>
    simp [edgeD,rotCube,cubeVelocity,plusFrom,plusTo,rotate_edge_speed,
      tableEdgeSpeed,tableAngleSpeed,tableSlopeData,tableAngle,tableBase,tableAmp,
      Real.sin_sub,Real.cos_sub] <;> ring

set_option maxHeartbeats 1200000 in
theorem table_edge_speed_minus (a b u v x y z ω sx sy sz db du dv : ℝ) (i : Fin 6) :
    edgeD (fourFixed a b u v x y z) (cubeVelocity b u v x y z ω sx sy sz db du dv a)
      (minusFrom i) (minusTo i) = tableEdgeSpeed a b u v x y z ω sx sy sz db du dv (-1) i := by
  rw [cube_rot]
  fin_cases i <;>
    simp [edgeD,rotCube,cubeVelocity,minusFrom,minusTo,rotate_edge_speed,
      tableEdgeSpeed,tableAngleSpeed,tableSlopeData,tableAngle,tableBase,tableAmp,
      Real.sin_sub,Real.cos_sub] <;> ring

/-- The two signs of the R, L height edge: horizontal angular corrections
are common, and only the derivative of the height product changes sign. -/
private def mirrorEdgeSpeed (a b z aω rz db : ℝ) (ε : ℝ) : ℝ :=
  a*b*Real.sin z*(rz-aω) + (-a*Real.cos z-ε*(b*rimRadius a/rimRadius b))*db

lemma extreme_pair_speed (a b u v x y z ω sx sy sz db du dv : ℝ) :
    let X := fourFixed a b u v x y z
    let V := cubeVelocity b u v x y z ω sx sy sz db du dv a
    edgeD X V 0 2=mirrorEdgeSpeed a b z ω sz db 1 ∧
      edgeD X V 0 3=mirrorEdgeSpeed a b z ω sz db (-1) ∧
      edgeD X V 1 2=mirrorEdgeSpeed a b z ω sz db (-1) ∧
      edgeD X V 1 3=mirrorEdgeSpeed a b z ω sz db 1 := by
  dsimp only
  rw [cube_rot]
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp [edgeD,rotCube,cubeVelocity,rotate_edge_speed,mirrorEdgeSpeed,
    div_eq_mul_inv] <;> ring

lemma within_pair_speeds (a b u v x y z ω sx sy sz db du dv : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1) :
    let X := fourFixed a b u v x y z
    let V := cubeVelocity b u v x y z ω sx sy sz db du dv a
    edgeD X V 0 1=0 ∧ edgeD X V 2 3=4*b*db ∧
      edgeD X V 4 5=4*u*du ∧ edgeD X V 6 7=4*v*dv := by
  have hB : rimRadius b ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hb)).ne'
  have hU : rimRadius u ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hu)).ne'
  have hV : rimRadius v ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hv)).ne'
  dsimp only
  rw [cube_rot]
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp [edgeD,rotCube,cubeVelocity,rotate_edge_speed] <;>
    field_simp [hB,hU,hV] <;> ring


set_option maxHeartbeats 1500000 in
/-- Algebraic degree-zero force on the complete unordered 8-point ledger.
The diagonal drops out exactly because the constructed velocity is tangent. -/
theorem edgePower_zero_sum (X V : Points 8) (hV : Tangent X V) :
    edgePowerD X V 0 = ⟪(∑ i, X i),(∑ j, V j)⟫ := by
  have hs (i j : Fin 8) : ⟪V i,X j⟫=⟪X j,V i⟫ := real_inner_comm _ _
  unfold edgePowerD
  simp only [pow_zero,one_mul]
  rw [sum_pairs_eight]
  have hd (i : Fin 8) : ⟪X i,V i⟫ = 0 := hV i
  simp only [edgeD,hs,Fin.sum_univ_eight,inner_add_left,inner_add_right,hd]
  ring

lemma cube_sum_position (a b u v x y z : ℝ) :
    (∑ i, fourFixed a b u v x y z i) =
      xyz (2*(u*Real.cos x-v*Real.cos y+a-b*Real.cos z))
          (2*(u*Real.sin x-v*Real.sin y-b*Real.sin z)) 0 := by
  rw [fourFixed_explicit]
  ext j
  fin_cases j <;> simp [Fin.sum_univ_eight,explicitCube,xyz] <;> ring

lemma cube_sum_velocity (a b u v x y z ω sx sy sz db du dv : ℝ) :
    (∑ i, cubeVelocity b u v x y z ω sx sy sz db du dv a i) =
      xyz
        (2*(du*Real.cos x-dv*Real.cos y-db*Real.cos z-
          u*Real.sin x*sx+v*Real.sin y*sy+b*Real.sin z*sz))
        (2*(a*ω+du*Real.sin x-dv*Real.sin y-db*Real.sin z+
          u*Real.cos x*sx-v*Real.cos y*sy-b*Real.cos z*sz)) 0 := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_eight,cubeVelocity,rVelocity,xyz] <;> ring

theorem cube_force_constant_exact (a b u v x y z ω sx sy sz db du dv : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1) :
    let H := u*Real.cos x-v*Real.cos y+a-b*Real.cos z
    let K := u*Real.sin x-v*Real.sin y-b*Real.sin z
    let dH := du*Real.cos x-dv*Real.cos y-db*Real.cos z-
          u*Real.sin x*sx+v*Real.sin y*sy+b*Real.sin z*sz
    let dK := a*ω+du*Real.sin x-dv*Real.sin y-db*Real.sin z+
          u*Real.cos x*sx-v*Real.cos y*sy-b*Real.cos z*sz
    edgePowerD (fourFixed a b u v x y z) (cubeVelocity b u v x y z ω sx sy sz db du dv a) 0 =
      4*(H*dH+K*dK) := by
  dsimp only
  rw [edgePower_zero_sum _ _
      (cubeVelocity_tangent a b u v x y z ω sx sy sz db du dv hb hu hv),
      cube_sum_position,cube_sum_velocity,inner_3]
  ring


private lemma xyz_eta (x : E) : xyz (x 0) (x 1) (x 2) = x := by
  ext j
  fin_cases j <;> simp [xyz]

private lemma mirror_inner (x y : E) :
    ⟪reflection mirrorNormal x,reflection mirrorNormal y⟫=⟪x,y⟫ := by
  conv_lhs =>
    rw [←xyz_eta x,←xyz_eta y,mirror_xyz,mirror_xyz]
  conv_rhs =>
    rw [←xyz_eta x,←xyz_eta y]
  rw [inner_3,inner_3]
  ring

lemma cube_weighted_flip (n : ℕ) (a b u v x y z ω sx sy sz db du dv : ℝ)
    (i j : Fin 8) :
    let X := fourFixed a b u v x y z
    let V := cubeVelocity b u v x y z ω sx sy sz db du dv a
    (1+dGram X (cubeSignSwap i) (cubeSignSwap j))^n*
      edgeD X V (cubeSignSwap i) (cubeSignSwap j) =
    (1+dGram X i j)^n*edgeD X V i j := by
  dsimp only
  unfold dGram edgeD
  rw [←cube_reflect_position a b u v x y z i,←cube_reflect_position a b u v x y z j,
    ←cube_reflect_velocity b u v x y z ω sx sy sz db du dv a i,
    ←cube_reflect_velocity b u v x y z ω sx sy sz db du dv a j]
  simp only [mirror_inner]

end
end Sphere.Proofs.M721Work
