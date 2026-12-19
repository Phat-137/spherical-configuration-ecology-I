import SphereWork.M576.Velocity

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/- The signed matching is adapted from @inertia42's M575/Projection.lean,
   f5852fb6595cee779011681c21917ce7e0508f36, PR #845, CC BY-NC 4.0.
   We also need the matching for the directional derivatives. -/
def matchEdge (a : Fin 3) : Equiv.Perm (Fin 4) :=
  ![(Equiv.swap 0 1).trans (Equiv.swap 2 3),
    (Equiv.swap 0 2).trans (Equiv.swap 1 3),
    (Equiv.swap 0 3).trans (Equiv.swap 1 2)] a

private def flip (a b : Fin 3) : ℝ := if b = a then -1 else 1

private lemma match_sign (a b : Fin 3) (j : Fin 4) :
    cubeSigns (idx 0 j) b * cubeSigns (idx 1 (matchEdge a j)) b = flip a b := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [cubeSigns,idx,flip,matchEdge,Equiv.swap_apply_def]


lemma matched_row (a : Fin 3) (v : Points 8) (j : Fin 4) :
    cubeRow a v j = edgeD cubeRep v (idx 0 j) (idx 1 (matchEdge a j)) := by
  fin_cases a <;> fin_cases j <;> rfl

lemma projected_edge (x : Sample) (a : Fin 3) (j : Fin 4) :
    ⟪parityProjection x.Y (idx 0 j),parityProjection x.Y (idx 1 (matchEdge a j))⟫ =
      (∑ i, x.r i) - 2 * x.r a := by
  calc
    _ = ∑ i, flip a i * x.r i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply,conj_trivial,projected_coord,Sample.r]
      rw [← match_sign a i j]
      ring
    _ = _ := by fin_cases a <;> simp [flip,Fin.sum_univ_three] <;> ring

lemma row_formula (a : Fin 3) (v : Points 8) (j : Fin 4) :
    cubeRow a v j = ∑ b, (1 / Real.sqrt 3 * flip a b) *
      (row v 0 j b + row v 1 (matchEdge a j) b) := by
  rw [matched_row,edgeD,PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RCLike.inner_apply,conj_trivial,cube_coord,row]
  rw [← match_sign a b j]
  linear_combination
    -(1 / Real.sqrt 3 * cubeSigns (idx 1 (matchEdge a j)) b * v (idx 0 j) b) * sign_sq (idx 0 j) b -
    (1 / Real.sqrt 3 * cubeSigns (idx 0 j) b * v (idx 1 (matchEdge a j)) b) *
      sign_sq (idx 1 (matchEdge a j)) b

def deficit (z : Defect) (a : Fin 3) := 2 * z.R a - ∑ i, z.R i

lemma Sample.Good.slack {x : Sample} (h : x.Good) (a : Fin 3) (j : Fin 4) :
    secant x (idx 0 j) (idx 1 (matchEdge a j)) ≤ deficit x.w a := by
  have hc := h.maxle (idx 0 j) (idx 1 (matchEdge a j)) (by simp [idx]; omega)
  rw [secant,projected_edge]
  apply (div_le_div_of_nonneg_right (sub_le_sub_right hc _) h.Tpos.le).trans_eq
  simp only [deficit,Sample.R_eq,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma row_upper [F.NeBot] (a : Fin 3) (j : Fin 4) : cubeRow a z.V j ≤ deficit z a := by
  have r := (h.rho a).const_mul 2
  have t := r.sub (tendsto_finsetSum Finset.univ fun i _ => h.rho i)
  rw [matched_row]
  exact le_of_tendsto_of_tendsto (h.secant_lim _ _) t (h.good.mono fun _ hx => hx.slack a j)

lemma row_zero [F.NeBot] (a : Fin 3) : ∑ j, cubeRow a z.V j = 0 := by
  simp_rw [row_formula]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have h₀ : ∑ j, row z.V 0 j b = 0 := h.vel_total 0 b
  have h₁ : ∑ j, row z.V 1 (matchEdge a j) b = 0 :=
    (Equiv.sum_comp (matchEdge a) fun j => row z.V 1 j b).trans (h.vel_total 1 b)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h₀,h₁,add_zero,mul_zero]

lemma deficit_ge [F.NeBot] (a : Fin 3) : 0 ≤ deficit z a := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => h.row_upper a j
  rw [h.row_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith

lemma row_exact [F.NeBot] (e : ∀ i, deficit z i = 0) (a : Fin 3) (j : Fin 4) :
    cubeRow a z.V j = 0 := by
  have hu (k) := (h.row_upper a k).trans_eq (e a)
  have hz := h.row_zero a
  rw [Fin.sum_univ_four] at hz
  fin_cases j <;> simp <;> linarith [hu 0,hu 1,hu 2,hu 3]

end Limit

end Sphere.Proofs.M576Work
