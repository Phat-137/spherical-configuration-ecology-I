import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Work.M728

private lemma upper_at_one {F G H : ℝ → ℝ} {B : ℝ}
    (d₁ : ∀ t, HasDerivAt F (G t) t)
    (d₂ : ∀ t, HasDerivAt G (H t) t)
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, H t ≤ B) : F 1-F 0-G 0 ≤ B/2 := by
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ => B*x-G x) (B-H t) t := by
    have h := ((hasDerivAt_id t).const_mul B).sub (d₂ t)
    rw [mul_one] at h
    exact h
  have hm : MonotoneOn (fun x : ℝ => B*x-G x) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro t _
      exact (hd t).continuousAt.continuousWithinAt
    · intro t _
      exact (hd t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h := hB t ⟨ht.1.le,ht.2.le⟩
      linarith
  have hd' (t : ℝ) :
      HasDerivAt (fun x : ℝ => B/2*x^2-(F x-G 0*x)) (B*t-G t+G 0) t := by
    have q := ((hasDerivAt_id t).pow 2).const_mul (B/2)
    have l := ((hasDerivAt_id t).const_mul (G 0))
    convert (q.sub ((d₁ t).sub l)) using 1
    · rfl
    · simp; ring
  have hm' : MonotoneOn (fun x : ℝ => B/2*x^2-(F x-G 0*x)) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro t _
      exact (hd' t).continuousAt.continuousWithinAt
    · intro t _
      exact (hd' t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hp := hm (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
        (show t ∈ Set.Icc 0 1 from ⟨ht.1.le,ht.2.le⟩) ht.1.le
      dsimp at hp
      linarith
  have he := hm' (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by norm_num) zero_le_one
  norm_num at he
  linarith

theorem segment_second_order {F G H : ℝ → ℝ} {B : ℝ}
    (d₁ : ∀ t, HasDerivAt F (G t) t) (d₂ : ∀ t, HasDerivAt G (H t) t)
    (hB : ∀ t, |H t| ≤ B) : |F 1-F 0-G 0| ≤ B/2 := by
  have hU := upper_at_one d₁ d₂ (fun t _ => (abs_le.mp (hB t)).2)
  have hL := upper_at_one (F := fun t => -F t) (G := fun t => -G t) (H := fun t => -H t)
    (fun t => (d₁ t).neg) (fun t => (d₂ t).neg)
    (fun t _ => (by linarith [(abs_le.mp (hB t)).1]))
  exact abs_le.mpr ⟨by linarith, hU⟩

end Sphere.Work.M728
