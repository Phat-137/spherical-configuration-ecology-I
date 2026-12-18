import SphereWork.M729.Reference

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Write the weights as powers of nonnegative numbers. A lower bound on the
a-th root of their a-th moment gives a rational upper bound for the dual
norm, even when several entries vanish.
-/

private lemma dual_bound {m a : ℕ} (p : Fin m → ℝ) (ha : 1 < a)
    (hp : ∀ i, 0 ≤ p i) {R N : ℝ} (hR : 0 < R) (hN : R ^ a ≤ N)
    (he : ∑ i, p i ^ a = N) :
    (∑ i, (p i ^ (a - 1)) ^ ((a : ℝ) / ((a : ℝ)-1))) ^
      (1 / ((a : ℝ) / ((a : ℝ)-1))) ≤ N / R := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hn : 0 < N := lt_of_lt_of_le (pow_pos hR _) hN
  have hsum : ∑ i, (p i ^ (a-1)) ^ ((a : ℝ) / ((a : ℝ)-1)) = N := by
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    rw [← Real.rpow_natCast_mul (hp i), Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one,
      mul_div_cancel₀ _ (by linarith : (a : ℝ)-1 ≠ 0), Real.rpow_natCast]
  have hroot : R ≤ N ^ (1 / (a : ℝ)) := by
    rw [one_div]
    apply le_of_pow_le_pow_left₀ (n := a) (by omega) (Real.rpow_nonneg hn.le _)
    rw [Real.rpow_inv_natCast_pow hn.le (by omega : a ≠ 0)]
    exact hN
  rw [hsum, one_div_div, sub_div, div_self (ne_of_gt ha0), Real.rpow_sub hn, Real.rpow_one]
  exact div_le_div_of_nonneg_left hn.le hR hroot

def matching (X : Points 8) (t : Fin 28 → ℝ) : Prop :=
  (∀ i, 0 ≤ 1 + t i) ∧ ∀ f, Energy (dot f) X = ∑ i, f (t i)

lemma power_ratio (v : ℝ) (k : ℕ) (hv : v ∈ Set.Icc (0.265 : ℝ) (1/3)) :
    squareEnergy (fun t => ((1+t)/(1+v)) ^ k) v =
      shiftSum (antiprism v) k / (1+v)^k := by
  rw [← antiprism_energy (by linarith [hv.1] : 0 ≤ v) (by linarith [hv.2] : v ≤ 1)]
  simp only [shiftSum, Energy, dot, div_pow, Finset.sum_div]

set_option maxHeartbeats 800000 in
theorem power_comparison (hM430 : M430)
    {X : Points 8} {t : Fin 28 → ℝ} (ht : matching X t)
    {a k : ℕ} (ha : 1 < a) (hak : a ≤ k) {v : ℝ} (hv : v ∈ Set.Icc (0.265 : ℝ) (1/3))
    (p : Fin 28 → ℝ) (hp : ∀ i, 0 ≤ p i) {R N S : ℝ}
    (hR : 0 < R) (hN : R ^ a ≤ N)
    (he : ∑ i, p i ^ a = N) (hs : ∑ i, p i ^ (a - 1) = S)
    (h : supportPower a S (N / R) v ((a : ℝ)/k) ≤ ∑ i, p i ^ (a - 1) * t i) :
    shiftSum (antiprism v) k ≤ shiftSum X k := by
  have hv' : 0 < 1 + v := by linarith [hv.1]
  have ha' : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let r := (a : ℝ) / k
  have hr : 0 < r := div_pos ha' hk'
  let z := fun i => (1 + t i) / (1 + v)
  let w := fun i => p i ^ (a - 1)
  have hz : ∀ i, 0 ≤ z i ∧ 0 ≤ w i := fun i =>
    ⟨div_nonneg (ht.1 i) hv'.le, pow_nonneg (hp i) _⟩
  have hsum : (∑ i, z i ^ k) = shiftSum X k / (1 + v)^k := by
    rw [shiftSum, ht.2]
    simp only [z, div_pow, Finset.sum_div]
  have hn : 0 < N := lt_of_lt_of_le (pow_pos hR _) hN
  have hβ := dual_bound p ha hp hR hN he
  have hzn : 0 ≤ ∑ i, z i ^ k :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hz i).1 _
  have hdual : (∑ i, w i * (z i - 1 + r)) ≤
      r * (N/R) * (∑ i, z i ^ k) ^ (1/(a : ℝ)) :=
    (hM430 28 a k z w ha hak hz).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hr.le)
        (Real.rpow_nonneg hzn _))
  have hlin : (∑ i, w i * (z i - 1 + r)) * (1 + v) =
      (∑ i, w i * t i) - S * (v - r * (1 + v)) := by
    rw [← hs, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z, w]
    field_simp
    ring
  unfold supportPower at h
  rw [ite_eq_right (ne_of_gt hr)] at h
  dsimp only at h
  rw [div_div_cancel₀ (ne_of_gt ha')] at h
  simp_rw [Real.rpow_natCast] at h
  rw [power_ratio v k hv] at h
  by_contra! hlt
  have hl : (∑ i, z i ^ k) < shiftSum (antiprism v) k / (1+v)^k := by
    rw [hsum]
    exact div_lt_div_of_pos_right hlt (pow_pos hv' _)
  have hb := mul_le_mul_of_nonneg_right hdual hv'.le
  rw [hlin] at hb
  have hh := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hzn hl (one_div_pos.mpr ha'))
    (mul_pos (mul_pos (div_pos hn hR) hr) hv')
  change S * (v - r * (1 + v)) + N / R * r * (1 + v) *
    (shiftSum (antiprism v) k / (1 + v)^k) ^ (1 / (a : ℝ)) ≤ ∑ i, w i * t i at h
  linarith only [hh, hb, h]

lemma use_height (hM428 : M428) {X : Points 8} {d L : ℝ}
    (hd : d ∈ Set.Icc (0.265 : ℝ) 0.325) (hL : hStar X ≤ L)
    (h : ∀ k, 5 ≤ k → shiftSum (antiprism (max d (min (1/3) L))) k ≤ shiftSum X k) :
    compareFromFive X := by
  let v := max d (min (1/3) L)
  have hv : 0.265 ≤ v := hd.1.trans (le_max_left _ _)
  refine ⟨min 0.325 v, le_min (by norm_num) hv, min_le_left _ _, ?_⟩
  intro k hk
  exact ((hM428 X d L hd.1 hd.2 hL).2 k hk).trans (h k hk)

end
end Sphere.Proofs.M729Work
