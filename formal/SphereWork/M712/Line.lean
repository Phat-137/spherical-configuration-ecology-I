import SphereWork.M712.Taylor
import SphereWork.M712.Edges
noncomputable section
namespace Sphere.M712Bridge.Taylor

/-- The six partials are summed over the edges before taking absolute values.
This preserves cancellation between edges. -/
theorem line (f value err lower t : Fin 12 → ℝ) (dt : Fin 12 → Fin 6 → ℝ)
    (r x : Fin 6 → ℝ) (c : ℝ) (hf : ∀ i, 0 ≤ f i) (hx : ∀ j, |x j| ≤ r j)
    (lo : ∀ i, lower i ≤ t i)
    (lin : ∀ i, value i + (∑ j, dt i j * x j) - err i ≤ t i) :
    max (c + (∑ i, f i * (value i-err i)) - ∑ j, |∑ i, f i * dt i j| * r j)
      (c + ∑ i, f i * lower i) ≤ c + ∑ i, f i * t i := by
  refine max_le ?_ (add_le_add_right (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (lo i) (hf i))) _)
  have bound : (∑ i, f i * (value i-err i + ∑ j, dt i j * x j)) ≤ ∑ i, f i*t i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by linarith only [lin i]) (hf i)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc] at bound
  rw [Finset.sum_comm (f := fun i j => f i * dt i j * x j)] at bound
  have sign : -(∑ j, |∑ i, f i * dt i j| * r j) ≤
      ∑ j, ∑ i, f i * dt i j * x j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
  linarith only [bound,sign]

/-- The affine slope in the degree minorant is the linear form tested
by the C++ program, including its constant term. -/
theorem slope (c t : Fin 12 → ℝ) (q : ℝ) :
    (∑ i, weight i * (c i * (q*(1+t i)-1))) =
      (∑ i, (weight i*c i*q-weight i*c i)) + ∑ i, weight i*c i*q*t i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem intercept (n : ℕ) (z : ℝ) :
    z^n * (1 - n*(z-1)) = z^n - n*(z^n*z-z^n) := by ring

end Sphere.M712Bridge.Taylor

