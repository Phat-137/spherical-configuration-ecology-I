import SphereWork.SevenLeaf
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Sphere.SevenSlope
open Sphere.Tasks

variable {m : ℕ} {b t : Fin m → ℝ}

/-- At a positive jump, either the upper formula or the complementary
lower formula may be used. Tied positions contribute a single jump. -/
def Breaks (b t : Fin m → ℝ) : Prop :=
  ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1 →
    0 < ∑ j ∈ Finset.univ.filter (fun j => t j = t i), b j →
    0 ≤ truncPower b t 1 (t i) ∨
    0 ≤ (∑ j, b j*(t j-t i)) + truncPower b (-t) 1 (-t i)

theorem moments (old : M404) (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1)
    (mass : 0 ≤ ∑ i, b i) (first : 0 < ∑ i, b i*(1+t i)) (ok : Breaks b t) :
    ∀ n : ℕ, 0 ≤ ∑ i, b i*(1+t i)^n := by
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
      · rw [atLeft]; simpa using first.le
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
  rintro (_|n)
  · simpa using mass
  rw [← atLeft]
  exact all _ (by omega) _ ⟨le_rfl,by norm_num⟩

theorem direction (old : M404) {X W : Points 7}
    (paired : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ)
    (repr : ∀ n : ℕ, Sphere.M715.testPower X W n = ∑ i, b i*(1+t i)^n)
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1)
    (mass : 0 ≤ ∑ i, b i) (first : 0 < ∑ i, b i*(1+t i)) (ok : Breaks b t) :
    Sphere.M715.Direction X := by
  refine ⟨W,paired,fun n => ?_,?_⟩
  · rw [repr]; exact moments old ht mass first ok n
  · rw [repr]; simpa using first

end Sphere.SevenSlope
