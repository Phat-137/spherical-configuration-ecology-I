import SphereWork.M573.Normalization

/-! A single neighbourhood and a single constant work for all minimizers. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def ready (β : ℝ) (X : V) := rankAt β X ∧ Small X ∧ ∀ a, scale X a ≤ β/5000

lemma ready_near (h572 : M572) :
    ∃ β : ℝ, 0 < β ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃X : V⦄, dist X cubeRep < δ → ready β X := by
  obtain ⟨β,hβ,hb⟩ := rank_bound h572
  refine ⟨β,hβ,Metric.eventually_nhds_iff.mp ?_⟩
  have hn : ∀ᶠ X in 𝓝 cubeRep, ∀ a, (1/2 ≤ c X a ∧ c X a ≤ 3/5) ∧
      |d X a| ≤ 1/10 ∧ scale X a ≤ β/5000 := by
    apply eventually_all.mpr
    intro a
    have hc : Continuous (fun X => c X a) :=
      ((continuous_M 0 a).add (continuous_M 1 a)).div_const _
    have hd : Continuous (fun X => d X a) :=
      ((continuous_M 0 a).sub (continuous_M 1 a)).div_const _
    have hw : Continuous W := continuous_id.sub continuous_P
    have hsc : Continuous (fun X => scale X a) := hd.abs.add hw.norm
    have hc0 : c cubeRep a = z := by rw [c, M_cubeRep, M_cubeRep]; ring
    have hd0 : d cubeRep a = 0 := by simp [d, M_cubeRep]
    have hsc0 : scale cubeRep a = 0 := by simp [scale, hd0, W, P_cubeRep]
    have ht : ∀ᶠ X in 𝓝 cubeRep, c X a ∈ Set.Ioo (1/2) (3/5) :=
      hc.continuousAt.eventually (Ioo_mem_nhds (by simp only [hc0]; exact z_bounds.1)
        (by simp only [hc0]; exact z_bounds.2))
    have ht' : ∀ᶠ X in 𝓝 cubeRep, |d X a| < 1/10 :=
      hd.abs.continuousAt.eventually (gt_mem_nhds (by simp [hd0]))
    have ht'' : ∀ᶠ X in 𝓝 cubeRep, scale X a < β/5000 :=
      hsc.continuousAt.eventually (gt_mem_nhds (by simp only [hsc0]; positivity))
    filter_upwards [ht,ht',ht''] with X h1 h2 h3
    exact ⟨⟨h1.1.le,h1.2.le⟩,h2.le,h3.le⟩
  filter_upwards [hb,hn] with X hx h
  exact ⟨hx,⟨fun a => (h a).1.1, fun a => (h a).1.2, fun a => (h a).2.1⟩,fun a => (h a).2.2⟩

def C (β : ℝ) := 5000/β + 300

lemma positive_C {β : ℝ} (hβ : 0 < β) : 0 < C β := by unfold C; positivity

lemma local_bounds {X : V} {β r : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrβ : r ≤ β/5000)
    (hx : centerCap (1/3-r^2) X) (hs : cubeSection X) (hc : cheap X (r^2)) (hy : ready β X) :
    nearCube X (C β * r) ∧ ‖cubeD X‖ ≤ C β * r ∧
      ‖cubeA X‖ + dist X (parityProjection X) ≤ C β * r^2 := by
  obtain ⟨hb,hsmall,hsc⟩ := hy
  obtain ⟨hd,hw,hw'⟩ := two_scales hr hr1 hβ hrβ hx hs hc hb hsmall hsc
  have ha := cubeA_bound hsmall hx.1.2 hr hc hw
  have hd' := cubeD_bound hsmall hx.1.2 hr hr1 hd hw
  have hcost := projection_cost hsmall hx.1.2
  have hcube := projection_cube hsmall hx.1.2 hr hr1 ha hd'
  have hna : ‖cubeA X‖ ≤ 8*r^2 := by
    refine (pi_norm_le_iff_of_nonempty _).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    exact ha a
  have hnd : ‖cubeD X‖ ≤ 74*r := by
    refine (pi_norm_le_iff_of_nonempty _).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    exact hd' a
  have hs' := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hr' : r^2 ≤ r := by nlinarith
  have hpos : 0 < 5000/β*r := by positivity
  unfold C
  refine ⟨⟨hs,?_⟩,?_,?_⟩
  · linarith only [dist_triangle X (parityProjection X) cubeRep, hcube, hcost, hw, hs',
      hr', hr, hpos]
  · linarith only [hnd, hr, hpos]
  · linarith only [hna, hcost, hs', hw', sq_nonneg r]

end Sphere.Work.M573
