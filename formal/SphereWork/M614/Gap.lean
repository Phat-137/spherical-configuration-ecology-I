import SphereWork.M614.Curvature
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Converting an order-five residual certificate into an order-ten energy comparison. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

def stableSpace : Submodule ℝ (Points 7) where
  carrier := {w | inStableBlock w}
  zero_mem' := by simp [inStableBlock,inPentSlice,Tangent]
  add_mem' := by
    rintro a b ⟨⟨ha,hra⟩,hca⟩ ⟨⟨hb,hrb⟩,hcb⟩
    refine ⟨⟨fun i => ?_, fun v hv => ?_⟩,fun z => ?_⟩
    · simp only [Pi.add_apply, inner_add_right, ha i, hb i, zero_add]
    · simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib, hra v hv, hrb v hv, zero_add]
    · simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib, hca z, hcb z, zero_add]
  smul_mem' := by
    rintro c a ⟨⟨ha,hra⟩,hca⟩
    refine ⟨⟨fun i => ?_, fun v hv => ?_⟩,fun z => ?_⟩
    · simp only [Pi.smul_apply, real_inner_smul_right, ha i, mul_zero]
    · simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hra v hv, mul_zero]
    · simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hca z, mul_zero]

/-- A residual is tested against every continuous stable direction, which may
vary along the ray. -/
def Residual (b : Bool) (p : ℝ → Points 7) : Prop :=
  ∀ u : ℝ → Points 7, ContinuousAt u 0 →
    (∀ᶠ t in 𝓝[>] (0:ℝ), inStableBlock (u t)) →
    Tendsto (fun t => D b (p t) (u t) / t^5) (𝓝[>] (0:ℝ)) (𝓝 0)

private theorem leading_stable {p q u : ℝ → Points 7} {m : ℕ}
    (hu : ContinuousAt u 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), q t - p t = t^m • u t)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), inStableBlock (q t - p t)) :
    inStableBlock (u 0) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), inStableBlock (u t) := by
  have hu' : ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ stableSpace := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hs ht0
    have ht' : 0 < t := ht0
    have hx := stableSpace.smul_mem (t^m)⁻¹ (show q t - p t ∈ stableSpace from hs)
    rwa [ht,inv_smul_smul₀ (pow_ne_zero m ht'.ne')] at hx
  exact ⟨stableSpace.isClosed_of_finiteDimensional.mem_of_tendsto
    hu.continuousWithinAt hu', hu'⟩

theorem trial_gap (hm : M610) (b : Bool) {p q : ℝ → Points 7}
    (hp : ContinuousAt p 0) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (ha : AnalyticAt ℝ (fun t => q t - p t) 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), inStableBlock (q t - p t))
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), H b (q t) ≤ H b (p t))
    (hr : Residual b p) :
    Tendsto (fun t => (H b (p t) - H b (q t)) / t^10) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_cases he : ∀ᶠ t in 𝓝 (0:ℝ), q t - p t = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    simp [sub_eq_zero.mp ht]
  obtain ⟨m,u,hu,hne,h⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr he
  simp only [sub_zero] at h
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hne
    simpa only [hq0,hp0, sub_zero, pow_zero,one_smul] using h.self_of_nhds.symm
  obtain ⟨hs0,hsu⟩ := leading_stable hu.continuousAt h hs
  obtain ⟨c,hc,hsb⟩ := segment_near b hp hp0 hu.continuousAt
    (chart_positive hm b (u 0) hs0 hne) hm0
  have hlim : Tendsto (fun t => (D b (p t) (u t) / t^5)^2 / c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hr u hu.continuousAt hsu).pow 2).div_const c
  have hp' : Tendsto p (𝓝 0) (𝓝 0) := by simpa [hp0] using hp.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hmin.filter_mono nhdsWithin_le_nhds] with t ht
    exact div_nonneg (sub_nonneg.mpr ht) (by positivity)
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, hsb.filter_mono nhdsWithin_le_nhds,
      (hp'.eventually (near_first b)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht hsb' hd ht0
    have hpos : 0 < t := ht0
    have hq : q t = p t + t^m • u t := (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
    have hineq := segment_bound b (p t) (u t) (pow_nonneg hpos.le m) hc hsb'
    rw [← hq,hd] at hineq
    rw [le_div_iff₀ hc, div_pow, ← pow_mul, show 5*2 = 10 by rfl,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rwa [mul_comm]) (by positivity)

end Sphere.Proofs.M614Work
