import SphereWork.M721.ForceTail
import SphereWork.M721.IntegerPosCert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real tail bounds and finite-degree strictness transfer. The retained
rows must be certified independently. All omitted terms in this module
are discarded only through explicit nonnegativity hypotheses. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma divided_tail_L_from_w {r s S L : ℝ} (hr : 0<r) (hS : 0<S)
    (hL : 0≤L) (hw : (r*|s|)*L≤S) :
    0≤s^2*(L/S) ∧ s^2*(L/S)≤|s|/r := by
  refine ⟨mul_nonneg (sq_nonneg _) (div_nonneg hL hS.le),?_⟩
  have h := mul_le_mul_of_nonneg_left hw (abs_nonneg s)
  apply (le_div_iff₀ hr).mpr
  have hEq : s^2*(L/S)*r*S= |s| * (r * |s| * L) := by
    rw [show s^2 = |s| ^ 2 by simp]
    field_simp [hS.ne'] <;> ring
  apply Dyadic.cancelRight hS
  rw [hEq]
  exact h

lemma tail_C_ratio_lower {t w r c p : ℝ} (ht : 0<t) (hw : 0≤w)
    (hwt : w≤t) (hc : 0≤c) {m n : ℕ} (hmn : m≤n) :
    (r^2*c*((m:ℝ)+1)/(t+(m:ℝ)*w)-p)*pairS t w (n+1) ≤
      r^2*c*pairL t w (n+1)-p*pairS t w (n+1) := by
  have h := mul_le_mul_of_nonneg_left (pair_L_tail_lower ht hw hwt hmn)
    (mul_nonneg (sq_nonneg r) hc)
  have h' := sub_le_sub_right h (p*pairS t w (n+1))
  convert h' using 1 <;> ring

lemma diagonal_ticks_nonnegative {M : IntervalSymmetric3}
    (ha : 0≤M.a.lo) (hb : 0≤M.b.lo) (hc : 0≤M.c.lo)
    (hw0 : M.w.lo=0 ∧ M.w.hi=0) (hf0 : M.f.lo=0 ∧ M.f.hi=0)
    (hg0 : M.g.lo=0 ∧ M.g.hi=0)
    {a b c w f g : ℝ}
    (ha' : M.a.encloses a) (hb' : M.b.encloses b) (hc' : M.c.encloses c)
    (hw' : M.w.encloses w) (hf' : M.f.encloses f) (hg' : M.g.encloses g)
    (x y z : ℝ) : 0≤quad3 a b c w f g x y z := by
  have hdiag {I : Dyadic} {v : ℝ} (hI : 0≤I.lo) (h : I.encloses v) : 0≤v := by
    apply Dyadic.cancelRight Dyadic.scale_pos
    rw [zero_mul,mul_comm]
    exact (show (0:ℝ)≤(I.lo:ℝ) by exact_mod_cast hI).trans h.1
  have hoff {I : Dyadic} {v : ℝ} (hI : I.lo=0 ∧ I.hi=0) (h : I.encloses v) : v=0 := by
    obtain ⟨hl,hu⟩ := h
    rw [hI.1,Int.cast_zero] at hl
    rw [hI.2,Int.cast_zero] at hu
    exact (mul_eq_zero.mp (le_antisymm hu hl)).resolve_left Dyadic.scale_pos.ne'
  rw [hoff hw0 hw',hoff hf0 hf',hoff hg0 hg']
  unfold quad3
  have H1 := mul_nonneg (hdiag ha ha') (sq_nonneg x)
  have H2 := mul_nonneg (hdiag hb hb') (sq_nonneg y)
  have H3 := mul_nonneg (hdiag hc hc') (sq_nonneg z)
  ring_nf at H1 H2 H3 ⊢
  linarith only [H1,H2,H3]

theorem retained_four_rows_nonnegative {S0 S3 S4 S6 F0 F3 F4 F6 Q : ℝ}
    (hS0 : 0≤S0) (hS3 : 0≤S3) (hS4 : 0≤S4) (hS6 : 0≤S6)
    (hF0 : 0≤F0) (hF3 : 0≤F3) (hF4 : 0≤F4) (hF6 : 0≤F6)
    (hQ : S0*F0+S3*F3+S4*F4+S6*F6≤Q) : 0≤Q :=
  (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hS0 hF0) (mul_nonneg hS3 hF3))
    (mul_nonneg hS4 hF4)) (mul_nonneg hS6 hF6)).trans hQ

end Sphere.Proofs.M721Work
