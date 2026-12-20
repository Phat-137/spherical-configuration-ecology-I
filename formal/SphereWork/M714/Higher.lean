import SphereWork.M714.Slopes
noncomputable section
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.SevenSlope
variable {m : ℕ} {b t : Fin m → ℝ}

theorem higher (old : M404) (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1)
    (mass : 0 ≤ ∑ i, b i) (first : 0 ≤ ∑ i, b i*(1+t i)) (ok : Breaks b t)
    {i : Fin m} {w : ℝ} (hi : 0 < b i) (hw : w ∈ Set.Ioo (-1:ℝ) 1)
    (gap : t i < w) (least : ∀ j, b j < 0 → w ≤ t j) (vanish : ∑ i, b i = 0) :
    (∀ n : ℕ, 0 ≤ ∑ i, b i*(1+t i)^n) ∧ 0 < ∑ i, b i*(1+t i)^2 := by
  obtain ⟨der,splitter,base⟩ := old m b t
  have atLeft (n : ℕ) : truncPower b t n (-1) = ∑ i, b i*(1+t i)^n := by
    apply Finset.sum_congr rfl
    intro i _
    rw [max_eq_right (sub_nonneg.mpr (ht i).1),sub_neg_eq_add,add_comm (t i)]
  have atRight (n : ℕ) (hn : n ≠ 0) : truncPower b t n 1 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_left (sub_nonpos.mpr (ht i).2),zero_pow hn,mul_zero]
  have all (n : ℕ) (hn : 1 ≤ n) : ∀ w ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ truncPower b t n w := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply base (-1) 1 (by norm_num)
      · rw [atLeft]; simpa using first
      · exact (atRight 1 (by decide)).ge
      intro i hi hm
      rcases ok i hi hm with h|h
      · exact h
      · rw [splitter 1 le_rfl]
        simpa using h
    | succ n hn ih =>
      have hd := der (n+1) (by omega)
      have anti : AntitoneOn (truncPower b t (n+1)) (Set.Icc (-1 : ℝ) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun w _ => (hd w).continuousAt.continuousWithinAt
        · exact fun w _ => (hd w).differentiableAt.differentiableWithinAt
        intro w hw
        rw [(hd w).deriv,Nat.add_sub_cancel]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (ih w (interior_subset hw))
      intro w hw
      rw [← atRight (n+1) (by omega)]
      exact anti hw ⟨by norm_num,le_rfl⟩ hw.2

  constructor
  · rintro (_|n)
    · simpa using mass
    rw [← atLeft]
    exact all _ (by omega) _ ⟨le_rfl,by norm_num⟩
  have low : 0 < truncPower b (-t) 1 (-w) := by
    unfold truncPower
    simp only [Pi.neg_apply,pow_one,neg_sub_neg]
    apply Finset.sum_pos'
    · intro j _
      by_cases hn : b j < 0
      · rw [max_eq_left (sub_nonpos.mpr (least j hn)),mul_zero]
      exact mul_nonneg (le_of_not_gt hn) (le_max_left _ _)
    · exact ⟨i,Finset.mem_univ _,mul_pos hi (lt_max_of_lt_right (sub_pos.mpr gap))⟩
  have strict : 0 < truncPower b t 1 w := by
    rw [splitter 1 le_rfl]
    simp only [pow_one,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,vanish,zero_mul,sub_zero,neg_one_mul,sub_neg_eq_add]
    simp only [mul_add,mul_one,Finset.sum_add_distrib,vanish,zero_add] at first
    exact add_pos_of_nonneg_of_pos first low
  have hd := der 2 le_rfl
  have anti : AntitoneOn (truncPower b t 2) (Set.Icc (-1 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(hd y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (all 1 le_rfl y (interior_subset hy))
  rw [← atLeft]
  by_contra! h
  have hn := (anti ⟨le_rfl,by norm_num⟩ ⟨hw.1.le,hw.2.le⟩ hw.1.le).trans h
  have hm : IsLocalMin (truncPower b t 2) w := by
    filter_upwards [Icc_mem_nhds hw.1 hw.2] with y hy
    exact hn.trans (all 2 (by decide) y hy)
  have hz := hm.hasDerivAt_eq_zero (hd w)
  norm_num at hz
  exact strict.ne' hz
end Sphere.M714Work.Moving
