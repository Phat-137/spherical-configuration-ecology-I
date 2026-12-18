import SphereWork.M729.Coordinates

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Explicit correspondence with the 28 unordered edges. -/

open Real

def pairAt : Fin 28 → Fin 8 × Fin 8 :=
  ![(0,1), (2,3), (4,5), (6,7), (0,2), (1,2), (0,4), (1,4), (1,6), (0,6), (2,5), (2,4), (2,7), (2,6), (4,7), (4,6), (0,3), (1,3), (0,5), (1,5), (1,7), (0,7), (3,4), (3,5), (3,6), (3,7), (5,6), (5,7)]

lemma pairAt_lt (i : Fin 28) : (pairAt i).1 < (pairAt i).2 := by
  revert i
  decide +kernel

lemma pairAt_surjective (i j : Fin 8) (h : i < j) : ∃ k, pairAt k = (i,j) := by
  revert i j
  decide +kernel

def mate : Fin 28 → Fin 28 :=
  ![0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

lemma mate_ne (i : Fin 28) (hi : ¬i.val < 4) : pairAt i ≠ pairAt (mate i) := by
  revert i
  decide +kernel

lemma mate_eq (r : Rows ℝ) (i : Fin 28) : r.emit (mate i) = r.emit i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
lemma pairAt_dot (ω : Seven ℝ) (i : Fin 28) :
    ⟪chart ω (pairAt i).1, chart ω (pairAt i).2⟫ = (edges ω).emit i := by
  fin_cases i <;> simp [chart, pairAt, edges, Rows.emit, inner_xyz, orient, dot0]
  all_goals
    simp only [px, py, cos_add, cos_neg, sin_neg, cos_two_mul']
    ring_nf
  · linarith only [congrArg (fun t => cos ω.l^2*t) (sin_sq_add_cos_sq ω.x)]
  · linarith only [congrArg (fun t => cos ω.p^2*t) (sin_sq_add_cos_sq ω.y)]
  · linarith only [congrArg (fun t => cos ω.q^2*t) (sin_sq_add_cos_sq ω.z)]

set_option maxHeartbeats 1000000 in
lemma chart_matching {ω : Seven ℝ} (h : Configuration (chart ω)) :
    matching (chart ω) (edges ω).emit := by
  constructor
  · intro i
    rw [← pairAt_dot]
    have hl := abs_real_inner_le_norm (chart ω (pairAt i).1) (chart ω (pairAt i).2)
    rw [h.2 _, h.2 _, one_mul] at hl
    linarith [abs_le.mp hl]
  · intro f
    simp_rw [← pairAt_dot]
    simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
    norm_num
    simp [pairAt, Fin.sum_univ_succ]
    ring

lemma edge_ranges {ω : Seven ℝ} (h : topEdgeLimits (chart ω)) :
    EdgeRanges (edges ω) := by
  intro i
  split
  · rw [← pairAt_dot]
    have h₁ := h.1 _ _ (pairAt_lt i)
    norm_num at h₁ ⊢
    linarith
  · rename_i hi
    have hd := mate_ne i hi
    have h₁ := (h.2 {pairAt i, pairAt (mate i)} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact pairAt_lt _)).1 (Finset.card_pair hd)
    rw [Finset.sum_pair hd, pairAt_dot, pairAt_dot, mate_eq] at h₁
    norm_num at h₁ ⊢
    linarith

lemma chart_lt {ω : Seven ℝ} {a : ℝ} (h : ∀ i, (edges ω).emit i < a) :
    MaxLt (chart ω) a := by
  intro i j hij
  obtain ⟨k,hk⟩ := pairAt_surjective i j hij
  have ht := h k
  rw [← pairAt_dot, hk] at ht
  exact ht

end
end Sphere.Proofs.M729Work
