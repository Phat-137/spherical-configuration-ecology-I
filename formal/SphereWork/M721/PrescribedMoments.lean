import SphereWork.M721.FirstDegreeReduction
import SphereWork.M721.PrescribedForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The degree-one velocity moments in the exact variables used by the
near and middle/outer first-degree matrices. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

private lemma radius_mul_derivative {p dp : ℝ} (hp : p^2<1) :
    rimRadius p*(-(p*dp/rimRadius p))=-(p*dp) := by
  have h := rim_slope_cancel (dx:=dp) (Real.sqrt_pos.2 (sub_pos.mpr hp)).ne'
  linarith only [h]

private lemma radial_diagonal (r c s p : ℝ) (h : s^2+c^2=1) :
    r*(p/c)*c^2 + -(r*(p/c))*s^2=(r*(1-2*s^2)/c)*p := by
  have hc : c^2-s^2=1-2*s^2 := by linarith only [h]
  calc
    _ = r*(p/c)*(c^2-s^2) := by ring
    _ = _ := by rw [hc]; ring

theorem prescribed_moment_diagonal (a b u v x y z P N db : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1)
    (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2) :
    let Q := fourFixed a b u v x y z
    let S := prescribedSpeed a b u v x y z P N db
    let sx := Real.sin x
    let sy := Real.sin y
    let sz := Real.sin z
    let cx := Real.cos x
    let cy := Real.cos y
    let cz := Real.cos z
    let X := sx/cx
    let Y := sy/cy
    let Z := sz/cz
    let M := (1-2*u^2)*cx^2*X^2+(1-2*v^2)*cy^2*Y^2-(b*cz)^2*Z^2+
        (u*(1-2*sx^2)/cx)*P+(v*(1-2*sy^2)/cy)*N+b*cz^2*db
    momentSpeedEntry Q S 0 0/4=M ∧ momentSpeedEntry Q S 2 2=-4*b*db := by
  dsimp only [prescribedSpeed]
  obtain ⟨h0,h2,_,_,_⟩ := cube_moment_speeds_raw a b u v x y z
    ((N*(Real.sin y/Real.cos y)-P*(Real.sin x/Real.cos x)+db*Real.sin z)/a)
    (Real.sin x/Real.cos x) (Real.sin y/Real.cos y) (Real.sin z/Real.cos z)
    db (P/Real.cos x) (N/Real.cos y)
  rw [h0,h2]
  have hbD := radius_mul_derivative (dp:=db) hb
  have huD := radius_mul_derivative (dp:=P/Real.cos x) hu
  have hvD := radius_mul_derivative (dp:=N/Real.cos y) hv
  constructor
  · have hxP := radial_diagonal u (Real.cos x) (Real.sin x) P (Real.sin_sq_add_cos_sq x)
    have hyP := radial_diagonal v (Real.cos y) (Real.sin y) N (Real.sin_sq_add_cos_sq y)
    have hxS : Real.sin x=Real.cos x*(Real.sin x/Real.cos x) := by
      rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hx).ne']
    have hyS : Real.sin y=Real.cos y*(Real.sin y/Real.cos y) := by
      rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hy).ne']
    have hzS : Real.sin z=Real.cos z*(Real.sin z/Real.cos z) := by
      rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hz).ne']
    have hXu : rimRadius u^2-u^2=1-2*u^2 := by
      rw [show rimRadius u^2=1-u^2 from Real.sq_sqrt (sub_nonneg.mpr hu.le)]
      ring
    have hYv : rimRadius v^2-v^2=1-2*v^2 := by
      rw [show rimRadius v^2=1-v^2 from Real.sq_sqrt (sub_nonneg.mpr hv.le)]
      ring
    rw [huD,hvD,hXu,hYv]
    have hAng (r c s t : ℝ) (h : s=c*t) : r*c*s*t=r*c^2*t^2 := by rw [h]; ring
    rw [hAng _ _ _ _ hxS,hAng _ _ _ _ hyS,hAng _ _ _ _ hzS]
    norm_num
    linear_combination hxP+hyP
  · linear_combination 4*hbD

end Sphere.Proofs.M721Work
