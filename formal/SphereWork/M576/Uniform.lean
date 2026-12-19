import SphereWork.M576.Rigidity
import SphereWork.M576.Cost

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

abbrev small := 𝓝[>] (0:ℝ)

private lemma zero_lim : Tendsto (fun t => t) small (𝓝 0) := nhdsWithin_le_nhds

private lemma force_limit {M : Type} [MetricSpace M] {P : ℝ → Sample} {f : Sample → M} {v : M}
    (h : ∀ᶠ t in small, dist (f (P t)) v < t) :
    Tendsto f (Filter.map P small) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  rw [eventually_map]
  exact (h.and (zero_lim.eventually_lt_const hd)).mono fun _ t => t.1.trans t.2

def SmallAt (x : Sample) (t : ℝ) :=
  x.Good ∧ x.e < t ∧ dist x.Y cubeRep < t ∧ dist x.a axis < t ∧
    dist x.d core < t ∧ |x.s / (x.e * Real.sqrt x.e)| < t

/-- If the conclusion were to fail, normalizing all four residuals
would give a unit vector. The comparison forces every component to vanish. -/
lemma uniform (hm : M572) : ∃ t : ℝ, 0 < t ∧ ∀ x, ¬ SmallAt x t := by
  by_contra! hf
  let _ : Nonempty Sample := ⟨⟨cubeRep,0,0,0⟩⟩
  choose! P bad using hf
  have hv : ∀ᶠ t in small, SmallAt (P t) t :=
    (show ∀ᶠ t in small, 0 < t from self_mem_nhdsWithin).mono fun t ht => bad t ht
  have ha : Approach (Filter.map P small) := by
    refine ⟨?_,force_limit ?_,force_limit ?_,force_limit ?_,force_limit ?_,force_limit ?_⟩
    · rw [eventually_map]
      exact hv.mono fun _ hx => hx.1
    · filter_upwards [hv] with t ht
      rw [Real.dist_eq,sub_zero,abs_of_pos ht.1.ep]
      exact ht.2.1
    · exact hv.mono fun _ ht => ht.2.2.1
    · exact hv.mono fun _ ht => ht.2.2.2.1
    · exact hv.mono fun _ ht => ht.2.2.2.2.1
    · filter_upwards [hv] with t ht
      rw [Real.dist_eq,sub_zero]
      exact ht.2.2.2.2.2
  obtain ⟨G,hG,z,hz⟩ := ha.compact
  exact hz.impossible hm hz.cost_nonpos

lemma small_rate {s : ℝ → ℝ} (hs : smallPath s) :
    Tendsto (fun ε => |s ε / (ε * Real.sqrt ε)|) small (𝓝 0) := by
  have ht := hs.2.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  rw [← Real.sqrt_sq_eq_abs,div_pow,mul_pow,Real.sq_sqrt he.le]
  ring_nf

lemma nonzero {Y : Points 8} {e : ℝ} (h : ‖scaledD e Y - core‖ < core 2) :
    cubeD Y 2 ≠ 0 := by
  have hi := (norm_le_pi_norm (scaledD e Y - core) 2).trans_lt h
  intro hz
  rw [Pi.sub_apply,scaledD_val,hz,zero_div,zero_sub,norm_neg,Real.norm_eq_abs] at hi
  exact (le_abs_self _).not_gt hi

lemma core_pos : 0 < core 2 := by
  norm_num [core,axis]

end Sphere.Proofs.M576Work
