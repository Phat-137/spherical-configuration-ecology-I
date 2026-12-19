import SphereWork.M576.Slack
import SphereWork.M576.Slope

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

private def pairTerm (v : Points 8) (a b : Fin 3) (i : Fin 8) :=
  cubeRep i a * v i b + v i a * cubeRep i b

/- Weight each opposite pair in the matching normal to the third
coordinate by the product of the two retained signs. -/
set_option maxHeartbeats 1200000 in
private lemma frame_identity (v : Points 8) (a b c : Fin 3) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (j : Fin 4) :
    let l := idx 0 j
    let r := idx 1 (matchEdge c j)
    pairTerm v a b l + pairTerm v a b r =
      cubeSigns l a * cubeSigns l b / 2 *
        (edgeD cubeRep v l r + ⟪cubeRep l,v l⟫ + ⟪cubeRep r,v r⟫) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at ab <;> norm_num at ac <;> norm_num at bc <;>
    fin_cases j <;>
    norm_num [pairTerm,edgeD,PiLp.inner_apply,Fin.sum_univ_three,cube_coord,
      cubeSigns,idx,matchEdge,Equiv.swap_apply_def] <;> ring!

private lemma offdiag {v : Points 8} (ht : Tangent cubeRep v)
    (hr : ∀ a j, cubeRow a v j = 0) (a b : Fin 3) (ab : a ≠ b) :
    (∑ i, pairTerm v a b i) = 0 := by
  obtain ⟨c,ac,bc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
    fin_cases a <;> fin_cases b <;> decide
  rw [split_eight,Fin.sum_univ_two,
    ← Equiv.sum_comp (matchEdge c) (fun j => pairTerm v a b (idx 1 j)),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have e := frame_identity v a b c ab ac bc j
  dsimp only at e
  rw [← matched_row,hr,ht,ht,add_zero,add_zero,mul_zero] at e
  exact e

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma fixed [F.NeBot] (hm : M572) (e : ∀ i, deficit z i = 0) : z.V = 0 := by
  have hv : cubeVel z.V := ⟨h.tangent,h.centered,h.section_limit⟩
  have hr := h.row_exact e
  have hv' := hm.2 z.V 0 hv (fun a _ j => (hr a j).trans (hr a 0).symm)
    (offdiag h.tangent hr)
  ext i a
  let k := side i
  have hvk (j : Fin 4) : row z.V k j a = cubeSigns i a * z.V i a := by
    refine hv' (idx k j) i ?_ a
    dsimp [k,side,idx]
    split <;> simp <;> omega
  have t := h.vel_total k a
  simp only [total,hvk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at t
  have hp : cubeSigns i a ≠ 0 := fun ha => by
    have := sign_sq i a
    rw [ha] at this
    norm_num at this
  exact (mul_eq_zero.mp (show cubeSigns i a * z.V i a = 0 by linarith)).resolve_left hp

/-- The coefficients of the first variation along a fixed direction
are the three constants from the limiting energy in §8.12.5. -/
lemma coefficients [F.NeBot] :
    16 * (∑ i, axis i * z.L i) =
      16 * deficit z 0 + 16 * deficit z 1 + 64 * deficit z 2 := by
  have s := h.L_sum
  have a := h.L_linear 0
  have b := h.L_linear 1
  have c := h.L_linear 2
  norm_num [deficit,axis,Fin.sum_univ_three] at a b c s ⊢
  linarith

lemma impossible [F.NeBot] (hm : M572) (cost : ∑ i, axis i * z.L i ≤ 0) : False := by
  have a := h.L_linear 0
  have b := h.L_linear 1
  have c := h.L_linear 2
  have s := h.coefficients
  have d₀ := h.deficit_ge 0
  have d₁ := h.deficit_ge 1
  have d₂ := h.deficit_ge 2
  norm_num [deficit,axis,Fin.sum_univ_three] at a b c s d₀ d₁ d₂ cost
  have r : z.R = 0 := by
    funext i
    fin_cases i <;> simp <;> linarith only [s,cost,d₀,d₁,d₂]
  have d (i) : deficit z i = 0 := by simp [deficit,r]
  have v := h.fixed hm d
  simp only [r,Pi.zero_apply] at a b c
  have k : z.K = 0 := by linarith [show z.L 0 + z.L 1 + z.L 2 = 0 by simpa only [Fin.sum_univ_three] using h.L_sum]
  have l : z.L = 0 := by
    funext i
    rw [h.L_linear,r,k]
    simp
  have e : z = 0 := Prod.ext v (Prod.ext r (Prod.ext l k))
  have hn := h.norm
  rw [e,norm_zero] at hn
  exact zero_ne_one hn

end Limit

end Sphere.Proofs.M576Work
