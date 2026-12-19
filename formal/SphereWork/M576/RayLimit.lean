import SphereWork.M576.Normalize

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sample

variable {x : Sample}

lemma Good.D_eq (h : x.Good) (i) : x.D i = Real.sqrt x.e * x.d i := by
  rw [d,scaledD_val,mul_div_cancel₀ _ (Real.sqrt_pos.mpr h.ep).ne']
  rfl

lemma Good.Spos (h : x.Good) (i) : 0 < x.S i + 2*x.q := by
  linarith [h.lower i,h.qp]

lemma Good.scaled (h : x.Good) (i) :
    (x.S i - 2*x.q) / x.e = x.u * (x.d i ^ 2 / (x.S i + 2*x.q)) := by
  have he := h.ep.ne'
  have hs := (h.Spos i).ne'
  have e := h.Ssq i
  rw [h.D_eq,mul_pow,Real.sq_sqrt h.ep.le] at e
  field_simp
  linear_combination e

lemma Good.total (h : x.Good) :
    x.u * (∑ i, x.d i ^ 2 / (x.S i + 2*x.q)) = 6 := by
  rw [Finset.mul_sum]
  simp only [← h.scaled,← Finset.sum_div,Finset.sum_sub_distrib,h.ray,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [div_eq_iff h.ep.ne',q]
  norm_num
  ring

end Sample

lemma core_sq (i : Fin 3) : core i ^ 2 = (4/3) * axis i ^ 2 := by
  norm_num [core,Pi.smul_apply,mul_pow,div_pow,Real.sq_sqrt]

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma sqrt_e : Tendsto (fun x => Real.sqrt x.e) F (𝓝 0) := by
  simpa using h.eps.sqrt

lemma qlim : Tendsto Sample.q F (𝓝 (1/3)) := by
  have ht := h.eps.const_sub (1/3)
  rw [sub_zero] at ht
  exact ht

lemma Slim (i) : Tendsto (fun x => x.S i) F (𝓝 (2/3)) := by
  have l := h.qlim.const_mul 2
  have r := (h.qlim.const_mul 4).const_sub 2
  norm_num at l r
  exact l.squeeze' r (h.good.mono fun _ ht => ht.lower i) (h.good.mono fun _ ht => ht.upper i)

lemma alim (i) : Tendsto (fun x => x.a i) F (𝓝 (axis i)) := tendsto_pi_nhds.mp h.asc i
lemma dlim (i) : Tendsto (fun x => x.d i) F (𝓝 (core i)) := tendsto_pi_nhds.mp h.dsc i

lemma frac (i) : Tendsto (fun x => x.d i ^ 2 / (x.S i + 2*x.q)) F (𝓝 (axis i ^ 2)) := by
  have c := ((h.dlim i).pow 2).div ((h.Slim i).add (h.qlim.const_mul 2)) (by norm_num)
  rw [core_sq,show 4/3 * axis i ^ 2 / (2/3 + 2*(1/3)) = axis i ^ 2 by ring] at c
  exact c

lemma ulim : Tendsto Sample.u F (𝓝 1) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => h.frac i)
  rw [show (∑ i, axis i ^ 2) = 6 by norm_num [axis,Fin.sum_univ_three]] at ht
  have j := (tendsto_const_nhds (x := (6:ℝ))).div ht (by norm_num)
  rw [show (6:ℝ)/6 = 1 by norm_num] at j
  refine j.congr' ?_
  filter_upwards [h.good,ht.eventually_ne (by norm_num : (6:ℝ) ≠ 0)] with x hx ne
  exact (div_eq_iff ne).mpr hx.total.symm

lemma blim (i) : Tendsto (fun x => x.b i) F (𝓝 (axis i)) := by
  have ht := (h.ulim.mul (h.frac i)).sub_const 2
  rw [show 1 * axis i ^ 2 - 2 = axis i by fin_cases i <;> norm_num [axis]] at ht
  refine ht.congr' ?_
  filter_upwards [h.good] with x hx
  rw [← hx.scaled,Sample.b,Sample.B,Sample.q]
  have he := hx.ep.ne'
  field_simp
  ring

lemma Dlim (i) : Tendsto (fun x => x.D i) F (𝓝 0) := by
  have ht := h.sqrt_e.mul (h.dlim i)
  rw [zero_mul] at ht
  exact ht.congr' (h.good.mono fun _ hx => (hx.D_eq i).symm)

end Limit

end Sphere.Proofs.M576Work
