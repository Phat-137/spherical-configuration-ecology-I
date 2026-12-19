import SphereWork.M576.Close

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sample
variable {x : Sample}

lemma Good.L_identity (h : x.Good) (i) :
    x.w.L i * (2/3 + x.A i + x.S i) =
      4 * x.w.R i * (x.r i + x.q) + x.w.K * x.d i ^ 2 := by
  have prod : x.r i ^ 2 = paritySq x.Y 0 i * paritySq x.Y 1 i := by
    rw [r,mul_pow,mag_sq,mag_sq]
  have eq : (2/3 + x.A i)^2 = 4*x.r i^2 + x.D i^2 := by
    rw [prod]
    unfold A cubeA D cubeD
    ring
  have f := h.Ssq i
  rw [h.D_eq,mul_pow,Real.sq_sqrt h.ep.le] at eq f
  have ht := h.Tpos.ne'
  rw [L_eq,R_eq,K_eq,B]
  field_simp
  linear_combination 9 * eq - 9 * f

lemma Good.L_zero (h : x.Good) : ∑ i, x.w.L i = 0 := by
  simp only [L_eq,← Finset.sum_div,Finset.sum_sub_distrib,A,h.reg.sum_A,B,h.ray,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Sample

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma L_linear [F.NeBot] (i) : z.L i = 2*z.R i + z.K * axis i ^2 := by
  have left := (h.loss i).mul (((h.Alim i).const_add (2/3)).add (h.Slim i))
  have right := (((h.rho i).const_mul 4).mul ((h.rlim i).add h.qlim)).add
    (h.dilation.mul ((h.dlim i).pow 2))
  have ee := tendsto_nhds_unique_of_eventuallyEq left right (h.good.mono fun x hx => hx.L_identity i)
  rw [core_sq] at ee
  linarith

lemma L_sum [F.NeBot] : ∑ i, z.L i = 0 := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => h.loss i)
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (h.good.mono fun x hx => hx.L_zero)

end Limit

end Sphere.Proofs.M576Work
