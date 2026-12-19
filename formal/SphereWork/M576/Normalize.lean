import SphereWork.M576.Sample

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/-- Normalize all residuals at once, so no lower bound on the size
of an individual contact loss is required. -/
abbrev Defect := Points 8 × Vec 3 × Vec 3 × ℝ

namespace Defect
def V (z : Defect) := z.1
def R (z : Defect) := z.2.1
def L (z : Defect) := z.2.2.1
def K (z : Defect) := z.2.2.2
end Defect

namespace Sample

variable (x : Sample)
def residual : Defect :=
  (x.Y - parityProjection x.Y, fun i => x.r i - x.q,
    fun i => x.A i - x.B i, x.e * (1 - x.u))
def T := ‖x.residual‖
def w : Defect := x.T⁻¹ • x.residual

lemma V_eq : x.w.V = x.T⁻¹ • (x.Y - parityProjection x.Y) := rfl
lemma R_eq (i) : x.w.R i = (x.r i - x.q) / x.T := by
  change x.T⁻¹ * (x.r i - x.q) = _
  ring
lemma L_eq (i) : x.w.L i = (x.A i - x.B i) / x.T := by
  change x.T⁻¹ * (x.A i - x.B i) = _
  ring
lemma K_eq : x.w.K = x.e * (1 - x.u) / x.T := by
  change x.T⁻¹ * (x.e * (1 - x.u)) = _
  ring

variable {x}
lemma Good.Tpos (h : x.Good) : 0 < x.T := by
  apply norm_pos_iff.mpr
  intro hz
  have hp : x.Y = parityProjection x.Y := sub_eq_zero.mp (congrArg Defect.V hz)
  have eq (i : Fin 3) : x.r i = x.q :=
    sub_eq_zero.mp (congrArg (fun w : Defect => w.R i) hz)
  apply h.bad
  refine ⟨hp,fun i j hij => ?_⟩
  rw [hp,projection]
  exact cross_inner eq _ _ hij

lemma Good.norm_one (h : x.Good) : ‖x.w‖ = 1 := by
  rw [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.Tpos)]
  exact inv_mul_cancel₀ h.Tpos.ne'

lemma Good.voff (h : x.Good) : ‖x.w.V‖ = offset x.Y / x.T := by
  rw [V_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.Tpos),offset,
    dist_eq_norm,div_eq_inv_mul]

end Sample

/-- The directions of the two parity classes are fixed by M575.
The last coordinate records the positive ray's squared dilation error. -/
structure Approach (F : Filter Sample) : Prop where
  good : ∀ᶠ x in F, x.Good
  eps : Tendsto Sample.e F (𝓝 0)
  near : Tendsto Sample.Y F (𝓝 cubeRep)
  asc : Tendsto Sample.a F (𝓝 axis)
  dsc : Tendsto Sample.d F (𝓝 core)
  rate : Tendsto (fun x => x.s / (x.e * Real.sqrt x.e)) F (𝓝 0)

structure Limit (F : Filter Sample) (z : Defect) : Prop extends Approach F where
  norm : ‖z‖ = 1
  dir : Tendsto Sample.w F (𝓝 z)

namespace Limit
variable {F : Filter Sample} {z : Defect} (h : Limit F z)
include h

lemma vel : Tendsto (fun x => x.w.V) F (𝓝 z.V) := h.dir.fst_nhds
lemma rho (i) : Tendsto (fun x => x.w.R i) F (𝓝 (z.R i)) :=
  tendsto_pi_nhds.mp h.dir.snd_nhds.fst_nhds i
lemma loss (i) : Tendsto (fun x => x.w.L i) F (𝓝 (z.L i)) :=
  tendsto_pi_nhds.mp h.dir.snd_nhds.snd_nhds.fst_nhds i
lemma dilation : Tendsto (fun x => x.w.K) F (𝓝 z.K) := h.dir.snd_nhds.snd_nhds.snd_nhds

end Limit

lemma Approach.compact {F : Filter Sample} [F.NeBot] (h : Approach F) :
    ∃ (G : Filter Sample) (_ : G.NeBot) (z : Defect), Limit G z := by
  let U := Ultrafilter.of F
  let G : Filter Sample := U
  have le : G ≤ F := Ultrafilter.of_le _
  have m : (↑(U.map Sample.w) : Filter Defect) ≤ 𝓟 (Metric.sphere 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact (h.good.filter_mono le).mono fun x hx => by
      rw [Metric.mem_sphere,dist_zero_right,hx.norm_one]
  obtain ⟨z,hz,lim⟩ := (isCompact_sphere (0 : Defect) 1).ultrafilter_le_nhds _ m
  rw [Metric.mem_sphere,dist_zero_right] at hz
  rw [Ultrafilter.coe_map] at lim
  exact ⟨G,by infer_instance,z,⟨⟨h.good.filter_mono le,h.eps.mono_left le,h.near.mono_left le,
    h.asc.mono_left le,h.dsc.mono_left le,h.rate.mono_left le⟩,hz,lim⟩⟩

end Sphere.Proofs.M576Work
