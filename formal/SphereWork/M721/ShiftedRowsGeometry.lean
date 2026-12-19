import SphereWork.M721.SpecialWeighted
import Mathlib.Tactic.Linarith

/-! Shifted Gram rows are nonnegative on real configurations.
The clipping of negative *interval endpoints* to zero does not change
any physical row value. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace

lemma shiftedGram_nonnegative {Q : Points 8} (hQ : Configuration Q) (i j : Fin 8) :
    0≤1+dGram Q i j := by
  have h : |dGram Q i j|≤1 := by
    unfold dGram
    simpa [hQ.2 i,hQ.2 j] using abs_real_inner_le_norm (Q i) (Q j)
  linarith only [(abs_le.mp h).1]

lemma shifted_table_branch_nonnegative (a b u v x y z : ℝ)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 6) :
    0≤1+tablePlus a b u v x y z i ∧ 0≤1+tableMinus a b u v x y z i := by
  constructor
  · rw [← table_plus_dGram]
    exact shiftedGram_nonnegative hQ _ _
  · rw [← table_minus_dGram]
    exact shiftedGram_nonnegative hQ _ _

lemma shifted_table_mean_abs_amp (a b u v x y z : ℝ)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 6) :
    |tableAmp a b u v i*Real.sin (tableAngle x y z i)|≤
      1+tableBase a b u v i*Real.cos (tableAngle x y z i) := by
  obtain ⟨hp,hm⟩ := shifted_table_branch_nonnegative a b u v x y z hQ i
  unfold tablePlus at hp
  unfold tableMinus at hm
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

lemma shifted_table_mean_nonnegative (a b u v x y z : ℝ)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 6) :
    0≤1+tableBase a b u v i*Real.cos (tableAngle x y z i) :=
  (abs_nonneg _).trans (shifted_table_mean_abs_amp a b u v x y z hQ i)

lemma shifted_mirror_rows_nonnegative (a b u v x y z : ℝ)
    (hQ : Configuration (fourFixed a b u v x y z)) :
    0≤1-a*b*Real.cos z+rimRadius a*rimRadius b ∧
    0≤1-a*b*Real.cos z-rimRadius a*rimRadius b := by
  obtain ⟨ha,hb⟩ := two_mirror_values a b u v x y z
  have h0 := shiftedGram_nonnegative hQ 0 2
  have h1 := shiftedGram_nonnegative hQ 0 3
  rw [ha] at h0
  rw [hb] at h1
  exact ⟨by linarith only [h0],by linarith only [h1]⟩

end Sphere.Proofs.M721Work
