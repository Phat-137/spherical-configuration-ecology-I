import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The small-d proof never divides by the lower endpoint of a dyadic
root.  The real deficit is strictly positive by the original theorem
hypotheses.  The uniform ratio lower bound uses only the upper endpoint
of d², as in the numerical check. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def nearMomentG (a b u v sx sy sz : ℝ) : ℝ :=
  2*(a^2+b^2*(1-2*sz^2)-(1-2*u^2)*(1-2*sx^2)-(1-2*v^2)*(1-2*sy^2))

lemma nearMomentG_lower {a b u v sx sy sz d c : ℝ}
    (hb : b^2≤1/2) (hu : u^2≤1) (hv : v^2≤1)
    (hsx : sx^2≤(c*d^2)^2) (hsy : sy^2≤(c*d^2)^2) (hsz : sz^2≤(c*d^2)^2)
    (hdef : (3:ℝ)/5*d^2≤a^2+b^2+2*u^2+2*v^2-2) :
    2*((3:ℝ)/5*d^2-5*(c*d^2)^2) ≤ nearMomentG a b u v sx sy sz := by
  have hbx := mul_le_mul_of_nonneg_right hb (sq_nonneg sz)
  have hux := mul_le_mul_of_nonneg_right hu (sq_nonneg sx)
  have hvx := mul_le_mul_of_nonneg_right hv (sq_nonneg sy)
  unfold nearMomentG
  nlinarith only [hbx,hux,hvx,hsx,hsy,hsz,hdef]

theorem nearMoment_ratio_lower {G d D c : ℝ}
    (hd : 0<d) (hc : 0<c) (hdu : d^2≤D)
    (hG : 2*((3:ℝ)/5*d^2-5*(c*d^2)^2)≤G) :
    2*((3:ℝ)/5-5*c^2*D)/(c^2*D) ≤ G/(c*d^2)^2 := by
  have hd2 := sq_pos_of_pos hd
  have hD : 0<D := hd2.trans_le hdu
  have hcd : 0<c^2*d^2 := mul_pos (sq_pos_of_pos hc) hd2
  have hcD : 0<c^2*D := mul_pos (sq_pos_of_pos hc) hD
  have hprod := mul_le_mul_of_nonneg_left hdu (sq_nonneg c)
  have inv : ((3:ℝ)/5)/(c^2*D)≤((3:ℝ)/5)/(c^2*d^2) := by
    apply (div_le_div_iff₀ hcD hcd).mpr
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  have factUpper : 2*((3:ℝ)/5-5*c^2*D)/(c^2*D) =
      2*(((3:ℝ)/5)/(c^2*D)-5) := by
    field_simp [hc.ne',hD.ne'] <;> ring
  have factActual : 2*((3:ℝ)/5*d^2-5*(c*d^2)^2)/(c*d^2)^2 =
      2*(((3:ℝ)/5)/(c^2*d^2)-5) := by
    field_simp [hc.ne',hd.ne'] <;> ring
  rw [factUpper]
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_right inv 5) (by norm_num : (0:ℝ)≤2)).trans
  rw [←factActual]
  exact div_le_div_of_nonneg_right hG (sq_nonneg (c*d^2))

end Sphere.Proofs.M721Work
