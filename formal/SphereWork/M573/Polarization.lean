import SphereWork.M573.Rank

/-! Exact values of the linear tests at the midpoint. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

lemma mid_apply (X : V) (i : Fin 8) :
    mid X i = (1/2:ℝ) • (X i + P X i) := rfl

lemma mid_edge (X : V) (a : A) (j : J) :
    row (mid X) (W X) a j = edge X a j - edge (P X) a j := by
  unfold row edgeD edge
  rw [mid_apply, mid_apply]
  simp only [W, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right]
  ring

lemma mid_frame (X : V) (a b : A) :
    frameRow (mid X) (W X) a b = F X a b - F (P X) a b := by
  unfold frameRow F
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mid_apply]
  simp only [W, Pi.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma mid_tangent {X : V} (hX : UnitPoints X) (i : Fin 8) :
    |⟪mid X i, W X i⟫| ≤ ‖W X‖^2 := by
  have he : ⟪mid X i, W X i⟫ = (1 - lenSq X (block i))/2 := by
    rw [mid_apply]
    simp only [W, Pi.sub_apply, real_inner_smul_left, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hX i, P_norm_sq, real_inner_comm (P X i) (X i)]
    ring
  obtain ⟨h0,h1⟩ := lenSq_bounds hX (block i)
  rw [he, abs_of_nonneg (by positivity)]
  linarith

lemma transverse_test {X : V} {ε t : ℝ} (hX : centerCap (1/3-ε) X)
    (hS : cubeSection X) (k : A) (hy : ‖W X‖^2 ≤ t)
    (hoff : ∀ a b, a ≠ b → |F X a b| ≤ t)
    (hg : ∀ a, a ≠ k → 4*g X ε a ≤ t) :
    test k (mid X) (W X) t := by
  refine ⟨W_centered hX.2.1, W_section hS, M_W X, fun i => (mid_tangent hX.1.2 i).trans hy,
    ?_, ?_⟩
  · intro a b hab
    simp only [mid_frame, P_frame, hab, ite_false, sub_zero]
    exact hoff a b hab
  · intro a ha j
    rw [mid_edge, mid_edge, P_edge, P_edge]
    have he : edge X a j - edge X a 0 = gap X ε a 0 - gap X ε a j := by
      unfold gap
      ring
    rw [sub_sub_sub_cancel_right, he, abs_le]
    have hl := gap_nonneg hX.2.2 a j
    have hl' := gap_nonneg hX.2.2 a 0
    have hu := gap_le hX.2.2 a j
    have hu' := gap_le hX.2.2 a 0
    constructor <;> linarith [hg a ha]

end Sphere.Work.M573
