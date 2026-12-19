import SphereTasks.Part6
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! A uniform lower bound for the reduced energy, including its quadratic growth
at a representative of the ten minimizing angles. -/

namespace Sphere.M617
open Sphere.Tasks Filter Set
open scoped Topology
noncomputable section

namespace Radial

theorem lower {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x ∧ c ≤ deriv f x) :
    c * (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl | hl
  · simp
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hl
    (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
  exact (le_div_iff₀ (sub_pos.mpr hl)).mp ((h y (Ioo_subset_Icc_self hy)).2.trans_eq he)

private theorem lower' {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  apply sub_nonneg.mp
  rw [← zero_mul (b-a)]
  apply lower hab
  intro x hx
  obtain ⟨d,hd,hpos⟩ := h x hx
  exact ⟨hd.differentiableAt,hd.deriv.symm ▸ hpos⟩

theorem strong_min {c a : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ha : 0 < a)
    (hf : ∀ x ∈ Icc (0:ℝ) a, DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (deriv f) x ∧ 2*c ≤ deriv (deriv f) x)
    (hn : deriv f 0 < 0) (hb : -(c*a) < deriv f 0) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∀ x ∈ Icc (0:ℝ) a, c * (x-b)^2 ≤ f x - f b := by
  have hl {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ a) (huv : u ≤ v) :
      2*c*(v-u) ≤ deriv f v - deriv f u :=
    lower huv (fun y hy => (hf y ⟨hu.trans hy.1, hy.2.trans hv⟩).2)
  have hp : 0 < deriv f a := by
    linarith only [hl le_rfl le_rfl ha.le, hb, mul_pos hc ha]
  obtain ⟨b,hb',he⟩ := intermediate_value_Icc ha.le
    (f := deriv f) (fun y hy => (hf y hy).2.1.continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (deriv f 0) (deriv f a) from ⟨hn.le,hp.le⟩)
  refine ⟨b, lt_of_le_of_ne hb'.1 (fun h => hn.ne (h.symm ▸ he)),lt_of_le_of_ne hb'.2 (fun h => hp.ne' (h ▸ he)),?_⟩
  intro x hx
  let g := fun y : ℝ => f y - c*(y-b)^2
  have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) a) :
      HasDerivAt g (deriv f y - 2*c*(y-b)) y := by
    have hd := (((hasDerivAt_id' y).sub_const b).fun_pow 2).const_mul c
    convert (hf y hy).1.hasDerivAt.sub hd using 1
    norm_num
    ring
  have hi : g b ≤ g x := by
    rcases le_total b x with hbx|hxb
    · apply lower' hbx
      intro y hy
      have hy' : y ∈ Icc (0:ℝ) a := ⟨hb'.1.trans hy.1,hy.2.trans hx.2⟩
      refine ⟨_,hg y hy',?_⟩
      linarith only [hl hb'.1 hy'.2 hy.1, he]
    · apply neg_le_neg_iff.mp
      change (fun y => -(g y)) x ≤ (fun y => -(g y)) b
      apply lower' hxb
      intro y hy
      have hy' : y ∈ Icc (0:ℝ) a := ⟨hx.1.trans hy.1,hy.2.trans hb'.2⟩
      refine ⟨_,(hg y hy').neg,?_⟩
      linarith only [hl hy'.1 hb'.2 hy.2, he]
  simp only [g, sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, sub_zero] at hi
  linarith

private def xCoeff (r : ℝ) (z : ℝ × ℝ) :=
  z.1^2 + 2*(z.2^2-r^2) + 2*(z.1^4 - 10*z.1^2*z.2^2 + 5*z.2^4)^2

private def yCoeff (r : ℝ) (z : ℝ × ℝ) := (z.2+r)^2

def defect (r : ℝ) (z : ℝ × ℝ) :=
  ((pentInvariant z).1-r^2)^2 + ((pentInvariant z).2+(pentInvariant z).1^5)

/-- Completing the squares on the lower edge avoids polar coordinates. -/
private theorem defect_eq (r : ℝ) (z : ℝ × ℝ) :
    defect r z = xCoeff r z * z.1^2 + yCoeff r z * (z.2-r)^2 := by
  simp only [defect, pentInvariant, tenthHarmonic, xCoeff, yCoeff]
  ring

theorem defect_growth {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 (0,r), d * ‖z - (0,r)‖^2 ≤ defect r z := by
  have hx : 0 < xCoeff r (0,r) := by
    simp [xCoeff]
    positivity
  have hy : 0 < yCoeff r (0,r) := by
    simp [yCoeff]
    positivity
  obtain ⟨d,hd,hlt⟩ := exists_between (lt_min hx hy)
  have hxc : ContinuousAt (xCoeff r) (0,r) := by
    apply Continuous.continuousAt
    unfold xCoeff
    fun_prop
  have hyc : ContinuousAt (yCoeff r) (0,r) := by
    apply Continuous.continuousAt
    unfold yCoeff
    fun_prop
  refine ⟨d,hd,?_⟩
  filter_upwards [hxc.eventually (Ioi_mem_nhds (lt_min_iff.mp hlt).1),
    hyc.eventually (Ioi_mem_nhds (lt_min_iff.mp hlt).2)] with z hzx hzy
  have hx0 := hd.trans (show d < xCoeff r z from hzx)
  have hy0 := hd.trans (show d < yCoeff r z from hzy)
  rw [defect_eq]
  have hzx' := mul_le_mul_of_nonneg_right (show d ≤ xCoeff r z from le_of_lt hzx) (sq_nonneg z.1)
  have hzy' := mul_le_mul_of_nonneg_right (show d ≤ yCoeff r z from le_of_lt hzy) (sq_nonneg (z.2-r))
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
  rcases le_total |z.1| |z.2-r| with h|h
  · rw [max_eq_right h,sq_abs]
    exact hzy'.trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h,sq_abs]
    exact hzx'.trans (le_add_of_nonneg_right (by positivity))

theorem axis (r : ℝ) : pentInvariant (0,r) = (r^2, -(r^2)^5) := by
  simp [pentInvariant,tenthHarmonic]
  ring

end Radial

end
end Sphere.M617
