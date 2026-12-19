import SphereWork.M728.Interval
import Mathlib.Analysis.Real.Pi.Bounds

namespace Sphere.Proofs.M728Work

/-- The exact endpoints produced by the author's 32-term interval Machin calculation. -/
def piBounds : DInterval := ⟨3454217652032,3454217652692⟩

theorem pi_bounds_sound : Contains piBounds Real.pi := by
  have h₀ : (3454217652032 : ℝ) ≤ (1099511627776 : ℝ) * 3.14159265358979323846 := by norm_num
  have h₁ : (1099511627776 : ℝ) * 3.14159265358979323847 ≤ (3454217652692 : ℝ) := by norm_num
  change (3454217652032 : ℝ) ≤ (1099511627776 : ℝ)*Real.pi ∧
    (1099511627776 : ℝ)*Real.pi ≤ (3454217652692 : ℝ)
  exact ⟨h₀.trans (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num)),
    (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num)).trans h₁⟩

/-- If each endpoint has the angular Taylor bound coming from curvature at most
    sixteen, the signed slopes cancel in the chord and the unit-mesh factor is two. -/
theorem chord_error {a b x w fa fb fx d : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hx : x = (1-w)*a+w*b)
    (ha : |fa-fx-d*(a-x)| ≤ 8*(a-x)^2)
    (hb : |fb-fx-d*(b-x)| ≤ 8*(b-x)^2) :
    |(1-w)*fa+w*fb-fx| ≤ 2*(b-a)^2 := by
  have hw : 0 ≤ 1-w := sub_nonneg.mpr hw₁
  have he : (1-w)*fa+w*fb-fx =
      (1-w)*(fa-fx-d*(a-x))+w*(fb-fx-d*(b-x)) := by rw [hx]; ring
  rw [he]
  calc
    |(1-w)*(fa-fx-d*(a-x))+w*(fb-fx-d*(b-x))|
      ≤ |(1-w)*(fa-fx-d*(a-x))| + |w*(fb-fx-d*(b-x))| := abs_add_le _ _
    _ = (1-w)*|fa-fx-d*(a-x)| + w*|fb-fx-d*(b-x)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg hw₀]
    _ ≤ (1-w)*(8*(a-x)^2) + w*(8*(b-x)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hw) (mul_le_mul_of_nonneg_left hb hw₀)
    _ = (8*(w*(1-w)))*(b-a)^2 := by rw [hx]; ring
    _ ≤ 2*(b-a)^2 := mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (w-1/2)]) (sq_nonneg _)

end Sphere.Proofs.M728Work
