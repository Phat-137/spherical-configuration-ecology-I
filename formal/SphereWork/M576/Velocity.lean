import SphereWork.M576.Close

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sample
variable {x : Sample}

lemma Good.vel_center (h : x.Good) : Centered x.w.V := by
  unfold Centered
  rw [V_eq,projection]
  simp only [Pi.smul_apply,Pi.sub_apply,← Finset.smul_sum,Finset.sum_sub_distrib,
    show ∑ i, x.Y i = 0 from h.cent,show ∑ i, box (mag x.Y) i = 0 from box_center _,sub_zero,smul_zero]

lemma Good.vel_section (h : x.Good) : cubeSection x.w.V := by
  intro a b
  have e (i j : Fin 3) :
      (∑ k, cubeSigns k i * x.w.V k j) =
      x.T⁻¹ * ((∑ k, cubeSigns k i * x.Y k j) -
        ∑ k, cubeSigns k i * box (mag x.Y) k j) := by
    rw [V_eq,projection,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply,Pi.sub_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  rw [e,e,h.sec a b,box_section (mag x.Y) a b]

lemma proj_total (Y : Points 8) (k a) :
    M576Work.total (parityProjection Y) k a = 4 * mag Y k a := by
  simp only [M576Work.total,row,projected_coord,← mul_assoc,← sq,sign_sq,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

lemma Good.vel_total (h : x.Good) (k a) :
    |M576Work.total x.w.V k a| ≤ 6 * (offset x.Y ^ 2 / x.T) := by
  have e : M576Work.total x.w.V k a =
      x.T⁻¹ * (M576Work.total x.Y k a - M576Work.total (parityProjection x.Y) k a) := by
    unfold M576Work.total row
    rw [V_eq,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,Pi.sub_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  rw [e,proj_total,abs_mul,abs_of_pos (inv_pos.mpr h.Tpos),← div_eq_inv_mul,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (total_error h.unit h.reg k a) h.Tpos.le

end Sample

def secant (x : Sample) (i j : Fin 8) :=
  (⟪x.Y i,x.Y j⟫ - ⟪parityProjection x.Y i,parityProjection x.Y j⟫) / x.T

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma vel_i (i : Fin 8) : Tendsto (fun x => x.w.V i) F (𝓝 (z.V i)) :=
  tendsto_pi_nhds.mp h.vel i

lemma secant_lim (i j) : Tendsto (fun x => secant x i j) F (𝓝 (edgeD cubeRep z.V i j)) := by
  have t := ((h.vel_i i).inner (𝕜 := ℝ) (tendsto_pi_nhds.mp h.near j)).add
    ((tendsto_pi_nhds.mp h.proj i).inner (𝕜 := ℝ) (h.vel_i j))
  refine t.congr fun x => ?_
  simp only [secant,Sample.V_eq,Pi.smul_apply,Pi.sub_apply,real_inner_smul_left,
    real_inner_smul_right,inner_sub_left,inner_sub_right]
  ring

lemma tangent [F.NeBot] : Tangent cubeRep z.V := by
  intro i
  have ht : edgeD cubeRep z.V i i = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (h.secant_lim i i) tendsto_const_nhds ?_
    filter_upwards [h.good] with x hx
    simp only [secant,real_inner_self_eq_norm_sq,hx.unit i,proj_unit hx.reg i,sub_self,zero_div]
  rw [edgeD,real_inner_comm (cubeRep i)] at ht
  linarith

lemma centered [F.NeBot] : Centered z.V := by
  have t := tendsto_finsetSum Finset.univ (fun i _ => h.vel_i i)
  exact tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds (h.good.mono fun _ hx => hx.vel_center)

lemma section_limit [F.NeBot] : cubeSection z.V := by
  intro i j
  have t (a b) := tendsto_finsetSum Finset.univ fun k _ =>
    (coord_limit (h.vel_i k) b).const_mul (cubeSigns k a)
  exact tendsto_nhds_unique_of_eventuallyEq (t i j) (t j i)
    (h.good.mono fun _ hx => hx.vel_section i j)

lemma vel_total [F.NeBot] (k a) : total z.V k a = 0 := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (coord_limit (h.vel_i (idx k j)) a).const_mul (cubeSigns (idx k j) a)
  have hu := h.error_lim.const_mul 6
  rw [mul_zero] at hu
  have he : |total z.V k a| ≤ 0 :=
    le_of_tendsto_of_tendsto ht.abs hu (h.good.mono fun _ hx => hx.vel_total k a)
  exact abs_nonpos_iff.mp he

end Limit

end Sphere.Proofs.M576Work
