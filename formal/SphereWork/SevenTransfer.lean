import SphereWork.SevenSlope
import ReplayCore

noncomputable section
namespace Sphere.SevenSlope
open Sphere.Tasks Sphere.Numerics
variable {m : ℕ} {b t : Fin m → ℝ}

theorem viaIntegers (old : M404) {X W : Points 7}
    (paired : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ)
    (repr : ∀ n : ℕ, Sphere.M715.testPower X W n = ∑ i, b i*(1+t i)^n)
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1)
    {S : ℝ} (hs : 0 < S) {a c : ℤ} (ac : strict a c = true)
    (mass : (a:ℝ) ≤ S * ∑ i, b i)
    (moment : (c:ℝ) ≤ S * ∑ i, b i*t i)
    (rows : ∀ i, 0 < b i → t i ∈ Set.Ioo (-1 : ℝ) 1 →
      ∃ u v : ℤ, eitherSide u v = true ∧
        (u:ℝ) ≤ S * truncPower b t 1 (t i) ∧
        (v:ℝ) ≤ S * ((∑ j, b j*(t j-t i)) + truncPower b (-t) 1 (-t i))) :
    Sphere.M715.Direction X := by
  simp only [strict,decide_eq_true_eq] at ac
  apply direction old paired repr ht
  · exact nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast ac.1 : (0:ℝ) ≤ a) mass) hs
  · have h := lt_of_lt_of_le (by exact_mod_cast ac.2 : (0:ℝ) < (a:ℝ)+c) (add_le_add mass moment)
    rw [← mul_add, ← Finset.sum_add_distrib] at h
    simp only [mul_add, mul_one]
    exact pos_of_mul_pos_right h hs.le
  intro i hi jump
  obtain ⟨j,e,hpos⟩ : ∃ j, t j = t i ∧ 0 < b j := by
    by_contra! h
    exact jump.not_ge (Finset.sum_nonpos fun j hj => h j (Finset.mem_filter.mp hj).2)
  obtain ⟨u,v,h,hu,hv⟩ := rows j hpos (e.symm ▸ hi)
  rw [e] at hu hv
  simp only [eitherSide,decide_eq_true_eq] at h
  rcases h with h|h
  · exact Or.inl (nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast h : (0:ℝ) ≤ u) hu) hs)
  · exact Or.inr (nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast h : (0:ℝ) ≤ v) hv) hs)

theorem hinge_minorant {g z : ℤ} {B T S w : ℝ}
    (hs : 0 < S) (hg : (g:ℝ) ≤ S*B)
    (hz : if 0 ≤ g then (z:ℝ) ≤ S*T else S*T ≤ z) :
    (g:ℝ)*max 0 ((z:ℝ)-S*w) ≤ S^2 * (B*max 0 (T-w)) := by
  have e : S^2 * (B*max 0 (T-w)) = S*B * max 0 (S*T-S*w) := by
    rw [← mul_sub, show max 0 (S*(T-w)) = S*max 0 (T-w) by
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero]]
    ring
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (le_max_left _ _))
  split at hz
  · rename_i h
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hz _))
      (by exact_mod_cast h)
  · rename_i h
    exact mul_le_mul_of_nonpos_left (max_le_max le_rfl (sub_le_sub_right hz _))
      (by exact_mod_cast (le_of_not_ge h))

end Sphere.SevenSlope
