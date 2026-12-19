import SphereWork.M712.Edges
import SphereTasks.Part1B
namespace Sphere.M712Bridge
open Sphere.Tasks
-- Low-degree argument adapted from SphereProofs.M415.
private lemma shift1 (Z : Points 7) :
    shiftSum Z 1 = shiftSum Z 0 + moment Z 1 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,Finset.sum_add_distrib]

private lemma shift2 (Z : Points 7) :
    shiftSum Z 2 = shiftSum Z 0 + 2 * moment Z 1 + moment Z 2 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,add_sq,one_pow,mul_one,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem low (hM122 : M122) (href : M320) {X : Points 7} (hx : Configuration X) :
    ∀ j : ℕ, j < 3 → shiftSum reference7 j ≤ shiftSum X j := by
  obtain ⟨e₁,e₂⟩ := hM122 7 X hx.2
  obtain ⟨f₁,f₂⟩ := hM122 7 reference7 href.1.2
  obtain ⟨hc,hf⟩ := href.2.1
  have fe : frameError reference7 = 0 := by
    simp [frameError,hf]
  rw [hc,norm_zero] at f₁
  rw [fe] at f₂
  have le : 0 ≤ frameError X := by unfold frameError; positivity
  have he : shiftSum reference7 0 = shiftSum X 0 := by simp [shiftSum,Energy,dot]
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact he.le
  · rw [shift1,shift1,he]
    linarith [sq_nonneg ‖∑ i, X i‖]
  · rw [shift2,shift2,he]
    linarith [sq_nonneg ‖∑ i, X i‖]


theorem exclude_high (hM122 : M122) (href : M320) {X : Points 7} {f : ℝ → ℝ}
    (hx : Configuration X) (hs : ShiftSeries f)
    (he : Energy (dot f) X ≤ Energy (dot f) reference7)
    (high : ∀ j : ℕ, 3 ≤ j → shiftSum reference7 j < shiftSum X j) : False := by
  refine exclude href hx hs he ?_ (high 3 le_rfl)
  intro j _
  rcases lt_or_ge j 3 with h|h
  · exact low hM122 href hx j h
  · exact (high j h).le
end Sphere.M712Bridge
