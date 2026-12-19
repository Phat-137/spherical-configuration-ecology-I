import SphereWork.M721.ForceMatrix
import SphereWork.M721.PairedPowers
import SphereWork.M721.QuadraticTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise transfer of both matrix tightenings from the paper. Here
selected endpoints lower whole square terms, not unrelated off-diagonal
entries. The two bounds used for row 4 hold for the same real S and L. -/
noncomputable section
namespace Sphere.Proofs.M721Work

theorem force_row_combo_lower {r c rho p S L cx cy d : ℝ}
    (hr : 0≤c) (hcx : 0≤cx) (hcy : 0≤cy) (hp : 0≤p) (hd : 0≤d)
    (hL : 0≤L) (hsl : rho*S≤L) (sinSq : ℝ) (hsin : 0≤sinSq) :
    ((r^2*c*rho-p)*cx*cy-d*c)*S ≤
      (r^2*c*L-p*S)*cx*cy-d*(c*S-p*sinSq*L) := by
  have h : 0≤r^2*c*cx*cy := mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg r) hr) hcx) hcy
  have hm := mul_le_mul_of_nonneg_left hsl h
  have hJ := mul_nonneg (mul_nonneg (mul_nonneg hd hp) hsin) hL
  calc
    _ = (r^2*c*cx*cy)*(rho*S)-p*S*cx*cy-d*(c*S) := by ring
    _ ≤ (r^2*c*cx*cy)*L-p*S*cx*cy-d*(c*S) := sub_le_sub_right (sub_le_sub_right hm _) _
    _ ≤ _ := by nlinarith only [hJ]

theorem selected_force_lower (X W D : ℝ)
    {a b d Y0 Y1 Z0 Z1 T0 T1 E0 E1 Q : ℝ}
    (hy : Y0≤Y1) (hz : Z0≤Z1) (ht : T0≤T1) (he : E0≤E1)
    (hQ : a*X^2+b*W^2+d*D^2+Y1*(X-D)^2+Z1*(X-W-D)^2+T1*(W+D)^2+E1*D^2≤Q) :
    quad3 (a+Y0+Z0) (b+Z0+T0) (d+E0+Y0+Z0+T0)
      (-Z0) (-Y0-Z0) (Z0+T0) X W D≤Q := by
  have hY := mul_le_mul_of_nonneg_right hy (sq_nonneg (X-D))
  have hZ := mul_le_mul_of_nonneg_right hz (sq_nonneg (X-W-D))
  have hT := mul_le_mul_of_nonneg_right ht (sq_nonneg (W+D))
  have hE := mul_le_mul_of_nonneg_right he (sq_nonneg D)
  have hh : quad3 (a+Y0+Z0) (b+Z0+T0) (d+E0+Y0+Z0+T0)
      (-Z0) (-Y0-Z0) (Z0+T0) X W D=
      a*X^2+b*W^2+d*D^2+Y0*(X-D)^2+Z0*(X-W-D)^2+T0*(W+D)^2+E0*D^2 := by
    unfold quad3
    ring
  rw [hh]
  linarith only [hY,hZ,hT,hE,hQ]

theorem outside_Q1_two_squares (X Y Z : ℝ)
    (k1 k2 k3 j1 j2 j3 r1 r2 r3 mk1 mk2 mk3 mj1 mj2 mj3 : ℝ)
    {tau a b d D0 D1 Q : ℝ} (ht : 0<tau) (ht1 : tau≤1) (hD : D0≤D1)
    (hQ : Q=2*(lin3 k1 k2 k3 X Y Z)^2+
      2*(lin3 j1 j2 j3 X Y Z)^2-(lin3 r1 r2 r3 X Y Z)^2/2+
      a*X^2+b*Y^2+d*Z^2+D1*(X-Y)^2) :
    2*(1-tau)*((lin3 mk1 mk2 mk3 X Y Z)^2+(lin3 mj1 mj2 mj3 X Y Z)^2)-
      (6*(1-tau)/tau)*
        (((k1-mk1)^2+(j1-mj1)^2)*X^2+((k2-mk2)^2+(j2-mj2)^2)*Y^2+
          ((k3-mk3)^2+(j3-mj3)^2)*Z^2)-
      3/2*(r1^2*X^2+r2^2*Y^2+r3^2*Z^2)+
      a*X^2+b*Y^2+d*Z^2+D0*(X-Y)^2≤Q := by
  have hk := midpoint_form_bound ht ht1 k1 k2 k3 mk1 mk2 mk3 X Y Z
  have hj := midpoint_form_bound ht ht1 j1 j2 j3 mj1 mj2 mj3 X Y Z
  have hr : (lin3 r1 r2 r3 X Y Z)^2 ≤ 3*(r1^2*X^2+r2^2*Y^2+r3^2*Z^2) := by
    simpa only [lin3,mul_pow] using three_square_bound (r1*X) (r2*Y) (r3*Z)
  have hd := mul_le_mul_of_nonneg_right hD (sq_nonneg (X-Y))
  rw [hQ]
  ring_nf at hk hj hr hd ⊢
  linarith only [hk,hj,hr,hd]

end Sphere.Proofs.M721Work
