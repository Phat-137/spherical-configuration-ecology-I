import SphereWork.M576.Close

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

private def dirSign (k : Fin 2) : ℝ := if k = 0 then 1 else -1

namespace Sample

variable (x : Sample)
def weight := Real.sqrt x.e / x.T

variable {x}
lemma Good.amp_diff (h : x.Good) (k i) :
    2 * (mag x.Y k i ^ 2 - x.p k i ^ 2) =
      x.A i - x.B i + dirSign k * (x.D i - x.delta i) := by
  rw [mag_sq,A,B,cubeA,D,cubeD]
  fin_cases k
  · change 2 * (paritySq x.Y 0 i - x.p 0 i ^ 2) = _
    rw [h.p0]
    norm_num [dirSign]
    ring
  · change 2 * (paritySq x.Y 1 i - x.p 1 i ^ 2) = _
    rw [h.p1]
    norm_num [dirSign]
    ring

lemma Good.weights (h : x.Good) (i) :
    x.weight * (x.D i - x.delta i) = x.w.K * x.d i / (1 + Real.sqrt x.u) := by
  have hp : 0 < 1 + Real.sqrt x.u := by positivity
  rw [eq_div_iff hp.ne',delta,h.D_eq,weight,K_eq]
  calc
    _ = (Real.sqrt x.e ^ 2) * (1 - Real.sqrt x.u ^ 2) / x.T * x.d i := by ring
    _ = _ := by rw [Real.sq_sqrt h.ep.le,Real.sq_sqrt h.up]

lemma Good.scaled_diff (h : x.Good) (k i) :
    Real.sqrt x.e * x.w.L i + dirSign k * (x.w.K * x.d i / (1 + Real.sqrt x.u)) =
      x.weight * (mag x.Y k i - x.p k i) * (2 * (mag x.Y k i + x.p k i)) := by
  rw [← h.weights,L_eq]
  have e : Real.sqrt x.e * ((x.A i - x.B i) / x.T) = x.weight * (x.A i - x.B i) := by
    unfold weight
    ring
  rw [e]
  linear_combination -x.weight * h.amp_diff k i

end Sample

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma amp_step (k i) : ∃ b : ℝ,
    Tendsto (fun x => x.weight * (mag x.Y k i - x.p k i)) F (𝓝 b) := by
  have one : (1:ℝ) + Real.sqrt 1 ≠ 0 := by positivity
  have l := ((h.dilation.mul (h.dlim i)).div (h.ulim.sqrt.const_add 1) one).const_mul (dirSign k)
  have n := (h.sqrt_e.mul (h.loss i)).add l
  have d := ((h.maglim k i).add (h.plim k i)).const_mul 2
  have dp : (2:ℝ) * (1/Real.sqrt 3 + 1/Real.sqrt 3) ≠ 0 := by positivity
  refine ⟨_,(n.div d dp).congr' ?_⟩
  filter_upwards [h.good,d.eventually_ne dp] with x hx he
  exact (div_eq_iff he).mpr (hx.scaled_diff k i)

lemma step (j : Fin 8) (i : Fin 3) : ∃ b : ℝ,
    Tendsto (fun x => (x.weight • (x.Y - x.Z)) j i) F (𝓝 b) := by
  obtain ⟨b,t⟩ := h.amp_step (side j) i
  have u := h.sqrt_e.mul (coord_limit (tendsto_pi_nhds.mp h.vel j) i)
  refine ⟨_,(u.add (t.const_mul (cubeSigns j i))).congr ?_⟩
  intro x
  simp only [Sample.V_eq,Pi.smul_apply,Pi.sub_apply,PiLp.smul_apply,PiLp.sub_apply,
    smul_eq_mul,Sample.Z,projection,box_coord,Sample.weight]
  ring

lemma step_norm : ∃ b : ℝ, Tendsto (fun x => x.weight * ‖x.Y-x.Z‖) F (𝓝 b) := by
  choose B hB using h.step
  let Z : Points 8 := fun i => (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm (B i)
  have hh : Tendsto (fun x => x.weight • (x.Y - x.Z)) F (𝓝 Z) := by
    refine tendsto_pi_nhds.mpr fun i => coords_limit fun a => ?_
    exact hB i a
  refine ⟨_,hh.norm.congr' ?_⟩
  filter_upwards [h.good] with x hx
  rw [norm_smul,Real.norm_eq_abs,Sample.weight,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hx.Tpos.le)]

lemma correction : Tendsto (fun x => |x.s| * ‖x.Y-x.Z‖ / (x.e*x.T)) F (𝓝 0) := by
  obtain ⟨b,hb⟩ := h.step_norm
  have hp := h.rate.abs.mul hb
  rw [abs_zero,zero_mul] at hp
  refine hp.congr' ?_
  filter_upwards [h.good] with x hx
  have e := hx.ep
  have t := hx.Tpos
  rw [abs_div,abs_of_pos (by positivity : 0 < x.e * Real.sqrt x.e),Sample.weight]
  field_simp

end Limit

end Sphere.Proofs.M576Work
