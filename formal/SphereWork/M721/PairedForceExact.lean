import SphereWork.M721.VelocityGeometry
import SphereWork.M721.PairedPowers
import SphereWork.M721.PrincipalAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The secant rule for both signs of one edge row. It is a polynomial
identity, so the numerical checker does not need to divide by a vanishing
sine or by an exactly repeated inner product. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

theorem pair_force_contribution (n : ℕ) (p r c s dp dr omega : ℝ) :
    let t := 1+p*c
    let w := r*s
    let S := pairS t w n
    let L := pairL t w n
    let C := r^2*c*L-p*S
    let J := c*S-p*s^2*L
    ((t+w)^n*(dp*c-p*s*omega+(dr*s+r*c*omega))+
      (t-w)^n*(dp*c-p*s*omega-(dr*s+r*c*omega)))/2 =
      C*s*omega+J*dp+s^2*L*(p*dp+r*dr) := by
  dsimp only
  rw [← pair_plus (1+p*c) (r*s) n,← pair_minus (1+p*c) (r*s) n]
  ring

lemma rim_slope_cancel {x dx : ℝ} (hr : rimRadius x≠0) :
    x*dx+rimRadius x*(-(x*dx/rimRadius x))=0 := by
  field_simp [hr] <;> ring

lemma norm_pair_product (u U v V du dU dv dV : ℝ)
    (hu : u*du+U*dU=0) (hv : v*dv+V*dV=0) :
    (U*V-u*v)*(dU*V+U*dV-du*v-u*dv)+
      (u*V+v*U)*(du*V+u*dV+dv*U+v*dU)=0 ∧
    (-U*V-u*v)*(-dU*V-U*dV-du*v-u*dv)+
      (v*U-u*V)*(dv*U+v*dU-du*V-u*dV)=0 := by
  have hp := congrArg (fun x : ℝ => x*(v^2+V^2)) hu
  have hq := congrArg (fun x : ℝ => x*(u^2+U^2)) hv
  simp only [zero_mul] at hp hq
  constructor
  · linear_combination hp+hq
  · linear_combination hp+hq

theorem table_radial_norm_derivative (a b u v db du dv : ℝ)
    (hu : rimRadius u≠0) (hv : rimRadius v≠0) (hu1 : u^2≤1) (hv1 : v^2≤1) (i : Fin 6) :
    (tableBase a b u v i)*(tableSlopeData a b u v db du dv i).1+
      (tableAmp a b u v i)*(tableSlopeData a b u v db du dv i).2 =
      if i=2 ∨ i=3 then b*db else 0 := by
  have hU := rim_slope_cancel (dx:=du) hu
  have hV := rim_slope_cancel (dx:=dv) hv
  have hn (w : ℝ) (hw : w^2≤1) : w^2+rimRadius w^2=1 := by
    unfold rimRadius
    rw [Real.sq_sqrt (sub_nonneg.mpr hw)]
    ring
  obtain ⟨hP,hN⟩ := norm_pair_product u (rimRadius u) v (rimRadius v) du
    (-(u*du/rimRadius u)) dv (-(v*dv/rimRadius v)) hU hV
  fin_cases i
  · simp [tableBase,tableAmp,tableSlopeData]
    linear_combination a^2*hU
  · simp [tableBase,tableAmp,tableSlopeData]
    linear_combination a^2*hV
  · simp [tableBase,tableAmp,tableSlopeData]
    linear_combination b^2*hU + b*db*(hn u hu1)
  · simp [tableBase,tableAmp,tableSlopeData]
    linear_combination b^2*hV + b*db*(hn v hv1)
  · simpa [tableBase,tableAmp,tableSlopeData] using hP
  · simpa [tableBase,tableAmp,tableSlopeData] using hN

lemma paired_high_row_dp (a b u v db du dv : ℝ) :
    (tableSlopeData a b u v db du dv 4).1 =
      -(v+u*rimRadius v/rimRadius u)*du-(u+v*rimRadius u/rimRadius v)*dv ∧
    (tableSlopeData a b u v db du dv 5).1 =
      (-v+u*rimRadius v/rimRadius u)*du+(-u+v*rimRadius u/rimRadius v)*dv := by
  constructor <;> simp [tableSlopeData] <;> ring

lemma sine_tangent_difference (x y : ℝ)
    (hc : Real.cos x≠0) (hd : Real.cos y≠0) :
    Real.sin (x-y) = Real.cos x*Real.cos y*
      (Real.sin x/Real.cos x-Real.sin y/Real.cos y) := by
  rw [Real.sin_sub]
  field_simp [hc,hd] <;> ring

end Sphere.Proofs.M721Work
