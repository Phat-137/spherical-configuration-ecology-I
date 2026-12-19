import SphereWork.M576.Remainder
import SphereWork.M576.Travel

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sample
variable {x : Sample}

lemma Good.contact_energy (h : x.Good) :
    2 * (moment x.Z 2 - 20/3) = 16 * radius x.B := by
  have t := full_moment h.Zunit
  rw [full_frame, Z] at t
  simp only [box_frame,ite_pow,zero_pow (by decide : 2 ≠ 0),Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,h.p_sum] at t
  change 2 * moment x.Z 2 + 8 = ∑ a, (4 * x.S a)^2 at t
  have s := h.ray
  rw [Fin.sum_univ_three] at t s
  simp only [radius,Fin.sum_univ_three,B]
  linarith only [t,s]

lemma Good.slope (h : x.Good) :
    x.e * x.T * (∑ i, (x.a i + x.b i) * x.w.L i) =
      x.e ^ 2 * radius x.a - radius x.B := by
  unfold radius
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := h.ep.ne'
  have ht := h.Tpos.ne'
  rw [b,L_eq,A,cubeA_val x.Y h.ep i,a]
  field_simp
  ring

lemma Good.cost (h : x.Good) (hz : centerCap x.q x.Z) (hs : |x.s| ≤ 1)
    (hr : radius x.a ≤ 7) :
    (∑ i, (x.a i + x.b i) * x.w.L i) ≤
      32 * (|x.s| * ‖x.Y-x.Z‖ / (x.e*x.T)) + 144 * (offset x.Y^2 / x.T) := by
  have ll : 16 * x.e^2 * radius x.a ≤
      2 * (moment x.Y 2 - 20/3) + 2304 * x.e * offset x.Y ^ 2 :=
    radial_bound h.unit h.reg h.ep hr
  have m := moment_compare h.unit h.Zunit hs (h.minimal.2 x.Z hz)
  apply le_of_mul_le_mul_left _ (mul_pos h.ep h.Tpos)
  rw [h.slope,mul_add]
  have e := h.ep.ne'
  have t := h.Tpos.ne'
  have a (b : ℝ) : x.e * x.T * (32 * (b / (x.e*x.T))) = 32*b := by field_simp
  have b (r : ℝ) : x.e * x.T * (144 * (r / x.T)) = 144*x.e*r := by field_simp
  rw [a,b]
  linarith only [ll,m,h.contact_energy]

end Sample

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma exponent : Tendsto Sample.s F (𝓝 0) := by
  have t := h.rate.mul (h.eps.mul h.sqrt_e)
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [h.good] with x hx
  exact div_mul_cancel₀ _ (mul_pos hx.ep (Real.sqrt_pos.mpr hx.ep)).ne'

lemma rad : Tendsto (fun x => radius x.a) F (𝓝 6) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ => (h.alim i).pow 2
  rw [show (∑ i, axis i ^ 2) = 6 by norm_num [axis,Fin.sum_univ_three]] at ht
  exact ht

lemma cost_nonpos [F.NeBot] : (∑ i, axis i * z.L i) ≤ 0 := by
  have t := tendsto_finsetSum Finset.univ fun i _ =>
    ((h.alim i).add (h.blim i)).mul (h.loss i)
  have u := (h.correction.const_mul 32).add (h.error_lim.const_mul 144)
  have e : ∀ᶠ x in F, (∑ i, (x.a i + x.b i) * x.w.L i) ≤
      32 * (|x.s| * ‖x.Y-x.Z‖ / (x.e*x.T)) + 144 * (offset x.Y^2 / x.T) := by
    filter_upwards [h.good,h.feasible,h.exponent.abs.eventually_lt_const
      (show |(0:ℝ)| < 1 by norm_num), h.rad.eventually_lt_const (by norm_num : (6:ℝ) < 7)]
      with x hx hz hs hr
    exact hx.cost hz hs.le hr.le
  have k := le_of_tendsto_of_tendsto t u e
  simp only [Fin.sum_univ_three] at k ⊢
  linarith

end Limit

end Sphere.Proofs.M576Work
