/- The ordered pair sum and relabeling argument are adapted from
   SphereWork/M506/Move.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0.
   Adapted here from @inertia42's M578/Energy.lean, PR #843,
   36933d3dcf02b625625b4670dfcf0b3a5de22280, CC BY-NC 4.0. -/
import SphereTasks.Part5

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

section
variable {n : ℕ} {X Y : Points n}

private lemma doubled (f : ℝ → ℝ) (X : Points n) :
    Energy (dot f) X + Energy (dot f) X =
      ∑ i, ∑ j, if i = j then 0 else f ⟪X i,X j⟫ := by
  let e (i j : Fin n) := if i < j then f ⟪X i,X j⟫ else 0
  have h : Energy (dot f) X = ∑ i, ∑ j, e i j := by
    simp only [Energy,dot,e,Finset.sum_filter]
  have he (i j : Fin n) : (if i = j then 0 else f ⟪X i,X j⟫) = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.ne,h.not_gt]
    · simp [h,e]
    · simp [e,h,h.ne',h.not_gt,real_inner_comm (X i) (X j)]
  simp only [h,he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

lemma energy_move (f : ℝ → ℝ) (Q : O) (σ : Equiv.Perm (Fin n))
    (e : ∀ i, Y i = Q (X (σ i))) : Energy (dot f) Y = Energy (dot f) X := by
  have h : Energy (dot f) Y + Energy (dot f) Y = Energy (dot f) X + Energy (dot f) X := by
    rw [doubled,doubled,← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else f ⟪X i,X j⟫)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else f ⟪X (σ i),X j⟫)]
    simp only [e,Q.inner_map_map,EmbeddingLike.apply_eq_iff_eq]
  linarith

lemma energy_shape (f : ℝ → ℝ) (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp h
  exact energy_move _ Q σ e

end

lemma transport {s : ℝ} (eq : shape X = shape Y) (h : centerCapMin s q X) :
    centerCapMin s q Y := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp eq.symm
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i j he
    rw [e,e] at he
    exact σ.injective (h.1.1.1 (Q.injective he))
  · intro i
    rw [e,Q.norm_map,h.1.1.2]
  · unfold Centered
    simp only [e,← map_sum]
    rw [Equiv.sum_comp σ X,show ∑ i, X i = 0 from h.1.2.1,map_zero]
  · intro i j lt
    rw [e,e,Q.inner_map_map]
    rcases lt_or_gt_of_ne (σ.injective.ne lt.ne) with l|l
    · exact h.1.2.2 _ _ l
    · rw [real_inner_comm]
      exact h.1.2.2 _ _ l
  · intro Z hz
    rw [← energy_shape _ eq]
    exact h.2 _ hz

end Sphere.Proofs.M576Work
