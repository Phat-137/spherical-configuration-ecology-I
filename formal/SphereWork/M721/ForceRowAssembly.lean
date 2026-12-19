import SphereWork.M721.ForceMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Collect the six actual row forces, plus the two mirror-height and
three moving singleton contributions. The common rotation cancels via
the prescribed speed before any radial interval is bounded. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def rawTableForce (T : ForceTerms) (X Y Z omega du dv db : ℝ) : ℝ :=
  2*(T.C 0*T.sx*(X-omega)+T.J 0*T.a*du+
      T.C 1*T.sy*(Y-omega)-T.J 1*T.a*dv+
      T.C 2*T.cx*T.cz*(X-Z)^2+T.J 2*(-T.b*du-T.u*db)+T.lat2*T.b*db+
      T.C 3*T.cy*T.cz*(Y-Z)^2+T.J 3*(T.b*dv+T.v*db)+T.lat3*T.b*db)+
    (T.C 4+T.C 5)*T.cx*T.cy*(X-Y)^2+
    T.J 4*(-(T.v+T.u*T.V/T.U)*du-(T.u+T.v*T.U/T.V)*dv)+
    T.J 5*((-T.v+T.u*T.V/T.U)*du+(-T.u+T.v*T.U/T.V)*dv)+
    (T.S 6+T.S 7)*(T.a*T.b*T.sz*(Z-omega)-T.a*T.cz*db)-
    (T.S 6-T.S 7)*(T.b*T.A/T.B)*db+2*T.b*T.S 10*db+2*T.u*T.S 8*du+2*T.v*T.S 9*dv

lemma rotate_rawTableForce (T : ForceTerms) (X Y Z omega du dv db : ℝ) (ha : T.a≠0) :
    rawTableForce T X Y Z omega du dv db=
      rawTableForce T X Y Z 0 du dv db-(T.a*omega)*T.angularH := by
  have h : T.a*T.angularH=
      2*(T.C 0*T.sx+T.C 1*T.sy)+T.a*T.b*T.sz*(T.S 6+T.S 7) := by
    rw [ForceTerms.angularH,mul_add,mul_comm T.a (_/T.a),div_mul_cancel₀ _ ha]
    ring
  rw [show T.a*omega*T.angularH=omega*(T.a*T.angularH) by ring,h]
  unfold rawTableForce
  ring

theorem rawTableForce_eq_checked_form (T : ForceTerms) (P N B : Mat6) {X Y Z : ℝ}
    (ha : T.a≠0) (hcx : T.cx≠0) (hcy : T.cy≠0) (hsx : T.sx=T.cx*X) (hsy : T.sy=T.cy*Y) (hsz : T.sz=T.cz*Z) :
    let W := Y-Z
    let D := X-Y
    let p := P.eval X W D
    let n := N.eval X W D
    let db := B.eval X W D
    let omega := (n*Y-p*X+db*T.sz)/T.a
    rawTableForce T X Y Z omega (p/T.cx) (n/T.cy) db = (T.fullForceMat P N B).eval X W D := by
  let p := P.eval X (Y-Z) (X-Y)
  let n := N.eval X (Y-Z) (X-Y)
  let db := B.eval X (Y-Z) (X-Y)
  let omega := (n*Y-p*X+db*T.sz)/T.a
  change rawTableForce T X Y Z omega (p/T.cx) (n/T.cy) db=
    (T.fullForceMat P N B).eval X (Y-Z) (X-Y)
  have h : T.a*omega=n*Y-p*X+db*T.sz := by
    dsimp only [omega]
    rw [mul_comm T.a (_/T.a),div_mul_cancel₀ _ ha]
  rw [rotate_rawTableForce _ _ _ _ _ _ _ _ ha,h,ForceTerms.full_force_matrix_exact]
  change rawTableForce T X Y Z 0 (p/T.cx) (n/T.cy) db-(n*Y-p*X+db*T.sz)*T.angularH =
    2*T.C 0*T.cx*X^2+2*T.C 1*T.cy*(X-(X-Y))^2+
      2*T.C 2*T.cx*T.cz*(X-(X-(Y-Z)-(X-Y)))^2+2*T.C 3*T.cy*T.cz*(Y-Z)^2+
      (T.C 4+T.C 5)*T.cx*T.cy*(X-Y)^2+
      T.a*T.b*T.cz*(T.S 6+T.S 7)*(X-(Y-Z)-(X-Y))^2+
      (T.radialP-((T.v+T.u*T.V/T.U)/T.cx)*T.J 4)*p+
      (T.radialN-((T.u+T.v*T.U/T.V)/T.cy)*T.J 4)*n+T.radialB*db
  simp only [rawTableForce,ForceTerms.radialP,ForceTerms.radialN,ForceTerms.radialB,
    hsx,hsy,hsz,sub_zero]
  have hx' : T.cx*T.cx⁻¹=1 := mul_inv_cancel₀ hcx
  have hy' : T.cy*T.cy⁻¹=1 := mul_inv_cancel₀ hcy
  linear_combination (-(p*X*T.angularH))*hx'+(n*Y*T.angularH)*hy'

end Sphere.Proofs.M721Work
