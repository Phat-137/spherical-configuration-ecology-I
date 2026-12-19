import SphereWork.M721.Reduction
import SphereWork.M721.PrincipalAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The prescribed angular choice makes the imaginary first-moment
derivative equal its initial value. This is the exact low-degree force
bridge for the numeric branch-specific compensation coefficients. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

lemma prescribed_force_zero (a b u v x y z P N db : ℝ)
    (ha : a≠0) (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1) :
    let X := Real.sin x/Real.cos x
    let Y := Real.sin y/Real.cos y
    let Z := Real.sin z/Real.cos z
    let H := u*Real.cos x-v*Real.cos y+a-b*Real.cos z
    let K := u*Real.sin x-v*Real.sin y-b*Real.sin z
    let dH := P-N-db*Real.cos z-(u*Real.cos x)*X^2+
      (v*Real.cos y)*Y^2+(b*Real.cos z)*Z^2
    edgePowerD (fourFixed a b u v x y z) (prescribedSpeed a b u v x y z P N db) 0 =
      4*(H*dH+K^2) := by
  dsimp only [prescribedSpeed]
  rw [cube_force_constant_exact a b u v x y z
    ((N*(Real.sin y/Real.cos y)-P*(Real.sin x/Real.cos x)+db*Real.sin z)/a)
    (Real.sin x/Real.cos x) (Real.sin y/Real.cos y) (Real.sin z/Real.cos z)
    db (P/Real.cos x) (N/Real.cos y) hb hu hv]
  have cx := (principal_cos_pos hx).ne'
  have cy := (principal_cos_pos hy).ne'
  have cz := (principal_cos_pos hz).ne'
  field_simp [ha,cx,cy,cz] <;> ring

end Sphere.Proofs.M721Work
