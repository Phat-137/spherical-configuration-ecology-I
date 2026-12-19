import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Soundness of the three-by-three interval positivity test in M721.
The certificate tests only corners of the three off-diagonal intervals.
For fixed lower diagonal entries, the determinant is concave in each
off-diagonal entry separately; no joint concavity is needed. -/
namespace Sphere.Proofs.M721Work

def det3 (a b c w f g : ℝ) : ℝ :=
  (a*b-w^2)*c + 2*w*f*g - a*g^2 - b*f^2

def quad3 (a b c w f g x y z : ℝ) : ℝ :=
  a*x^2+b*y^2+c*z^2+2*w*x*y+2*f*x*z+2*g*y*z

private lemma concaveQuad_pos {q L U x A B : ℝ} (hq : 0 ≤ q)
    (hL : L ≤ x) (hU : x ≤ U)
    (hl : 0 < -q*L^2+A*L+B) (hu : 0 < -q*U^2+A*U+B) :
    0 < -q*x^2+A*x+B := by
  rcases eq_or_lt_of_le (hL.trans hU) with h | h
  · have he : x=L := le_antisymm (hU.trans (le_of_eq h.symm)) hL
    simpa only [he] using hl
  · have hp := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hU) hl.le)
      (mul_pos (sub_pos.mpr h) (show (0:ℝ)<1 by norm_num))
    have hs : 0 < (U-L)*(-q*x^2+A*x+B) := by
      have hlin : 0 < (U-x)*(-q*L^2+A*L+B)+(x-L)*(-q*U^2+A*U+B) := by
        rcases eq_or_lt_of_le hL with rfl | h'
        · simpa only [sub_self,zero_mul,add_zero] using mul_pos (sub_pos.mpr h) hl
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr hU) hl.le) (mul_pos (sub_pos.mpr h') hu)
      have hj := mul_nonneg (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hU))
          (sub_nonneg.mpr hL)) (sub_nonneg.mpr h.le)
      have he :
          (U-L)*(-q*x^2+A*x+B) =
          (U-x)*(-q*L^2+A*L+B)+(x-L)*(-q*U^2+A*U+B)+q*(U-x)*(x-L)*(U-L) := by
        ring
      rw [he]
      nlinarith only [hlin,hj]
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) hn)) hs

private lemma quad3_strict {a b c w f g x y z : ℝ}
    (ha : 0 < a) (hp : 0 < a*b-w^2) (hd : 0 < det3 a b c w f g)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < quad3 a b c w f g x y z := by
  have hsum :
      a*(a*b-w^2)*quad3 a b c w f g x y z =
        (a*b-w^2)*(a*x+w*y+f*z)^2 +
        ((a*b-w^2)*y+(a*g-w*f)*z)^2 + a*det3 a b c w f g*z^2 := by
    unfold quad3 det3
    ring
  have hA := mul_nonneg hp.le (sq_nonneg (a*x+w*y+f*z))
  have hB := sq_nonneg ((a*b-w^2)*y+(a*g-w*f)*z)
  have hC := mul_nonneg (mul_nonneg ha.le hd.le) (sq_nonneg z)
  have hpositive : 0 < a*(a*b-w^2)*quad3 a b c w f g x y z := by
    rw [hsum]
    by_cases hz : z=0
    · by_cases hy : y=0
      · have hx : x ≠ 0 := by
          rcases hxyz with hx | hy' | hz'
          · exact hx
          · exact (hy' hy).elim
          · exact (hz' hz).elim
        have hs : 0 < (a*b-w^2)*(a*x+w*y+f*z)^2 := by
          simp only [hy,hz,mul_zero,add_zero]
          exact mul_pos hp (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
        linarith only [hs,hB,hC]
      · have hs : 0 < ((a*b-w^2)*y+(a*g-w*f)*z)^2 := by
          rw [hz,mul_zero,add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero hp.ne' hy)
        linarith only [hs,hA,hC]
    · have hs := mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hz)
      linarith only [hs,hA,hB]
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hp).le hn)) hpositive

private lemma det_middle {a b c w f g wl wu fl fu gl gu : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hwL : wl≤w) (hwU : w≤wu) (hfL : fl≤f) (hfU : f≤fu)
    (hgL : gl≤g) (hgU : g≤gu)
    (corners : ∀ W F G : ℝ, (W=wl ∨ W=wu) → (F=fl ∨ F=fu) → (G=gl ∨ G=gu) →
      0 < det3 a b c W F G) : 0 < det3 a b c w f g := by
  have stepG (W F : ℝ) (hW : W=wl ∨ W=wu) (hF : F=fl ∨ F=fu) :
      0 < det3 a b c W F g := by
    have same (t : ℝ) :
        det3 a b c W F t = -a*t^2+(2*W*F)*t+((a*b-W^2)*c-b*F^2) := by
      unfold det3
      ring
    rw [same]
    exact concaveQuad_pos ha hgL hgU
      (by rw [←same]; exact corners W F gl hW hF (Or.inl rfl))
      (by rw [←same]; exact corners W F gu hW hF (Or.inr rfl))
  have stepF (W : ℝ) (hW : W=wl ∨ W=wu) :
      0 < det3 a b c W f g := by
    have same (t : ℝ) :
        det3 a b c W t g = -b*t^2+(2*W*g)*t+((a*b-W^2)*c-a*g^2) := by
      unfold det3
      ring
    rw [same]
    exact concaveQuad_pos hb hfL hfU
      (by rw [←same]; exact stepG W fl hW (Or.inl rfl))
      (by rw [←same]; exact stepG W fu hW (Or.inr rfl))
  have same (t : ℝ) :
      det3 a b c t f g = -c*t^2+(2*f*g)*t+(a*b*c-a*g^2-b*f^2) := by
    unfold det3
    ring
  rw [same]
  exact concaveQuad_pos hc hwL hwU
    (by rw [←same]; exact stepF wl (Or.inl rfl))
    (by rw [←same]; exact stepF wu (Or.inr rfl))

theorem quad3_positive_from_corners
    {al bl cl a b c w f g wl wu fl fu gl gu : ℝ}
    (ha : 0 < al) (hb : 0 < bl) (hc : 0 < cl)
    (hda : al≤a) (hdb : bl≤b) (hdc : cl≤c)
    (hwL : wl≤w) (hwU : w≤wu) (hfL : fl≤f) (hfU : f≤fu)
    (hgL : gl≤g) (hgU : g≤gu)
    (minor : ∀ W : ℝ, (W=wl ∨ W=wu) → 0 < al*bl-W^2)
    (corners : ∀ W F G : ℝ, (W=wl ∨ W=wu) → (F=fl ∨ F=fu) → (G=gl ∨ G=gu) →
      0 < det3 al bl cl W F G)
    (x y z : ℝ) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < quad3 a b c w f g x y z := by
  have hminor : 0 < al*bl-w^2 := by
    have hlo : 0 < -(1:ℝ)*wl^2+0*wl+al*bl := by nlinarith only [minor wl (Or.inl rfl)]
    have hhi : 0 < -(1:ℝ)*wu^2+0*wu+al*bl := by nlinarith only [minor wu (Or.inr rfl)]
    nlinarith only [concaveQuad_pos (show (0:ℝ)≤1 by norm_num) hwL hwU hlo hhi]
  have hdet := det_middle ha.le hb.le hc.le hwL hwU hfL hfU hgL hgU corners
  have hp := quad3_strict ha hminor hdet hxyz
  unfold quad3 at hp ⊢
  nlinarith only [hp, mul_nonneg (sub_nonneg.mpr hda) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hdb) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hdc) (sq_nonneg z)]

end Sphere.Proofs.M721Work
