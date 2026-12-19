import SphereWork.M721.ForceRealTerms
import SphereWork.M721.Reduction
import SphereWork.M721.PrincipalAngles

/-! The six-entry numerical form gives precisely half of each genuine
force coefficient of the one prescribed tangent. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

theorem prescribed_force_matrix_exact (n : ℕ) (a b u v x y z : ℝ) (P N B : Mat6)
    (ha : a≠0) (hb : b^2<1) (hu : u^2<1) (hv : v^2<1)
    (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2) :
    let X := Real.sin x/Real.cos x
    let Y := Real.sin y/Real.cos y
    let Z := Real.sin z/Real.cos z
    let W := Y-Z
    let D := X-Y
    let p := P.eval X W D
    let q := N.eval X W D
    let db := B.eval X W D
    let T := actualForceTerms n a b u v x y z
    edgePowerD (fourFixed a b u v x y z) (prescribedSpeed a b u v x y z p q db) n =
      2*(T.fullForceMat P N B).eval X W D := by
  let X := Real.sin x/Real.cos x
  let Y := Real.sin y/Real.cos y
  let Z := Real.sin z/Real.cos z
  let T := actualForceTerms n a b u v x y z
  let p := P.eval X (Y-Z) (X-Y)
  let q := N.eval X (Y-Z) (X-Y)
  let db := B.eval X (Y-Z) (X-Y)
  let omega := (q*Y-p*X+db*T.sz)/a
  have hsx : Real.sin x=Real.cos x*X := by
    dsimp only [X]
    rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hx).ne']
  have hsy : Real.sin y=Real.cos y*Y := by
    dsimp only [Y]
    rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hy).ne']
  have hsz : Real.sin z=Real.cos z*Z := by
    dsimp only [Z]
    rw [mul_comm,div_mul_cancel₀ _ (principal_cos_pos hz).ne']
  change edgePowerD (fourFixed a b u v x y z)
    (cubeVelocity b u v x y z omega X Y Z db (p/T.cx) (q/T.cy) a) n=
      2*(T.fullForceMat P N B).eval X (Y-Z) (X-Y)
  rw [actual_table_raw_force n a b u v x y z omega X Y Z db (p/T.cx) (q/T.cy) hb hu hv hsx hsy hsz]
  have ha' : T.a≠0 := ha
  have hform := rawTableForce_eq_checked_form T P N B (X:=X) (Y:=Y) (Z:=Z)
    ha' (principal_cos_pos hx).ne' (principal_cos_pos hy).ne' hsx hsy hsz
  change rawTableForce T X Y Z omega (p/T.cx) (q/T.cy) db=
    (T.fullForceMat P N B).eval X (Y-Z) (X-Y) at hform
  rw [hform]

end Sphere.Proofs.M721Work
