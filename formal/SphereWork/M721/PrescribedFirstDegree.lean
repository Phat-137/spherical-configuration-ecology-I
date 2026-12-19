import SphereWork.M721.PrescribedMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The exact f(x)-independent Q1 decomposition used by the certificate.
The error term is expanded to the signed, individually bounded terms. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

def firstCrossError (a b u v x y z X Y Z P N db : ℝ) : ℝ :=
  let sx := Real.sin x
  let sy := Real.sin y
  let sz := Real.sin z
  let cx := Real.cos x
  let cy := Real.cos y
  let cz := Real.cos z
  (1-2*u^2)*sx^2*X+(1-2*v^2)*sy^2*Y-b^2*sz^2*Z+
    (4*u-a/cx)*sx*P+(4*v+a/cy)*sy*N+(2*b*cz+a)*sz*db

theorem prescribed_moment_cross (a b u v x y z P N db : ℝ)
    (ha : a≠0) (hb : b^2<1) (hu : u^2<1) (hv : v^2<1)
    (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2) :
    let Q := fourFixed a b u v x y z
    let S := prescribedSpeed a b u v x y z P N db
    let X := Real.sin x/Real.cos x
    let Y := Real.sin y/Real.cos y
    let Z := Real.sin z/Real.cos z
    let J := -(1-2*u^2)*Real.cos x*Real.sin x-(1-2*v^2)*Real.cos y*Real.sin y+
      b^2*Real.cos z*Real.sin z
    momentSpeedEntry Q S 0 1/2=J+firstCrossError a b u v x y z X Y Z P N db := by
  dsimp only [prescribedSpeed]
  let X := Real.sin x/Real.cos x
  let Y := Real.sin y/Real.cos y
  let Z := Real.sin z/Real.cos z
  let omega := (N*Y-P*X+db*Real.sin z)/a
  obtain ⟨_,_,hJ,_,_⟩ := cube_moment_speeds_raw a b u v x y z omega X Y Z db
    (P/Real.cos x) (N/Real.cos y)
  have hcX := (principal_cos_pos hx).ne'
  have hcY := (principal_cos_pos hy).ne'
  have hcZ := (principal_cos_pos hz).ne'
  have hUx : rimRadius u*(-(u*(P/Real.cos x)/rimRadius u))=-(u*(P/Real.cos x)) := by
    have h0 := rim_slope_cancel (dx:=P/Real.cos x) (Real.sqrt_pos.2 (sub_pos.mpr hu)).ne'
    linarith only [h0]
  have hVy : rimRadius v*(-(v*(N/Real.cos y)/rimRadius v))=-(v*(N/Real.cos y)) := by
    have h0 := rim_slope_cancel (dx:=N/Real.cos y) (Real.sqrt_pos.2 (sub_pos.mpr hv)).ne'
    linarith only [h0]
  have uR : rimRadius u^2=1-u^2 := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have vR : rimRadius v^2=1-v^2 := Real.sq_sqrt (sub_nonneg.mpr hv.le)
  have hw : a^2*omega=a*(N*Y-P*X+db*Real.sin z) := by
    unfold omega
    field_simp [ha] <;> ring
  change momentSpeedEntry (fourFixed a b u v x y z) (cubeVelocity b u v x y z omega X Y Z db
    (P/Real.cos x) (N/Real.cos y) a) 0 1/2= _
  rw [hJ,hUx,hVy,uR,vR,hw]
  simp only [firstCrossError]
  dsimp only [X,Y,Z]
  field_simp [hcX,hcY,hcZ] <;> ring

theorem prescribed_first_degree_formula (a b u v x y z P N db : ℝ)
    (ha : a^2≤1) (ha' : a≠0) (hb : b^2<1) (hu : u^2<1) (hv : v^2<1)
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
    let G := nearMomentG a b u v sx sy sz
    let Gz := 2*(u^2+v^2-a^2-b^2+(1-2*u^2)*sx^2+(1-2*v^2)*sy^2-b^2*sz^2)
    let J := -(1-2*u^2)*cx*sx-(1-2*v^2)*cy*sy+b^2*cz*sz
    let M := (1-2*u^2)*cx^2*X^2+(1-2*v^2)*cy^2*Y^2-(b*cz)^2*Z^2+
        (u*(1-2*sx^2)/cx)*P+(v*(1-2*sy^2)/cy)*N+b*cz^2*db
    edgePowerD Q S 1/2=edgePowerD Q S 0/2+G*M-Gz*b*db+
      2*J*(J+firstCrossError a b u v x y z X Y Z P N db) := by
  dsimp only
  obtain ⟨_,_,_,_,h02,h12⟩ := cube_moment_entries_raw a b u v x y z
  obtain ⟨hG,hGz,hJ⟩ := cube_moment_entries_main a b u v x y z ha hb.le hu.le hv.le
  obtain ⟨hM,h22⟩ := prescribed_moment_diagonal a b u v x y z P N db hb hu hv hx hy hz
  have hJd := prescribed_moment_cross a b u v x y z P N db ha' hb hu hv hx hy hz
  have ht : Tangent (fourFixed a b u v x y z) (prescribedSpeed a b u v x y z P N db) := by
    unfold prescribedSpeed
    exact cubeVelocity_tangent _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hu hv
  have hF := firstDegree_mirror_formula _ _ ht h02 h12 h22
  dsimp only at hF hG hGz hJ hM hJd
  rwa [hG,hGz,hJ,hM,hJd] at hF

end Sphere.Proofs.M721Work
