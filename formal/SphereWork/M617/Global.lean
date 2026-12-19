import SphereWork.M617.Orbit
import SphereWork.M617.Branch

/-! From a strict minimum of the reduced energy on the boundary to
uniqueness modulo congruence in the full configuration space. -/
noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped Topology

variable {W : Family} {P : Profile} {δ ρ r : ℝ} {q : Plane}

/-- We localize the sublevel set at the *original* bipyramid. Thus the
localization radius can be chosen after the reduced minimization theorem
has fixed the neighborhood on which it compares values. -/
theorem localize_reference (h : Model W P) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Located b (axisParam η,bipyramid) := by
  have ht : Tendsto (fun η => (axisParam η,bipyramid)) (𝓝[>] (0:ℝ))
      (𝓝 ((0:Plane),bipyramid)) := axis_limit.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (localization h hb),self_mem_nhdsWithin] with η he hη
  exact he (le_of_lt (show 0 < η from hη))

def Wins (P : Profile) (q : Plane) (r ρ : ℝ) : Prop :=
  ∀ z : Plane, ‖z‖ < ρ → P q (pentInvariant (0,r)) ≤ P q (pentInvariant z) ∧
    (P q (pentInvariant z) = P q (pentInvariant (0,r)) →
      pentInvariant z = pentInvariant (0,r))

theorem unique_global (d : Region W P δ) (hq : ‖q‖ < δ) (hr : ‖((0,r):Plane)‖ < δ)
    (hρ : 0 < ρ) (hw : Wins P q r ρ)
    (horbit : ∀ y : Plane, pentInvariant y = pentInvariant (0,r) →
      shape (representative W q y) = shape (representative W q (0,r)))
    (hc : Configuration (chart (solution W q (0,r))))
    (hloc : Located (min δ ρ) (q,bipyramid)) :
    UniqueMin (potential q) (chart (solution W q (0,r))) := by
  let X := chart (solution W q (0,r))
  let f := potential q
  have hv := d.valid q (0,r) hq hr
  have he : Energy (dot f) X = P q (pentInvariant (0,r)) := hv.recovery.value
  have hz : ‖(0:Plane)‖ < δ := by simpa using d.pos
  have hbase : Energy (dot f) X ≤ Energy (dot f) bipyramid := by
    have hl := (d.valid q 0 hq hz).lower 0 (by simpa using d.pos)
    rw [he,← chart_zero]
    exact (hw 0 (by simpa using hρ)).1.trans hl
  have hsolve (Y : V) (hy : Configuration Y) (hle : Energy (dot f) Y ≤ Energy (dot f) X) :
      shape Y = shape X := by
    obtain ⟨x,hx,hxy⟩ := hloc Y hy (hle.trans hbase)
    have hfst := (norm_fst_le x).trans_lt hx
    have hsnd := (norm_snd_le x).trans_lt hx
    have hxv := d.valid q x.1 hq (lt_min_iff.mp hfst).1
    have hx2 := (lt_min_iff.mp hsnd).1
    have hu : lifted q x ≤ P q (pentInvariant (0,r)) :=
      (same_energy f hxy).ge.trans (hle.trans_eq he)
    have hp := hw x.1 (lt_min_iff.mp hfst).2
    have hi := hp.2 (le_antisymm ((hxv.lower x.2 hx2).trans hu) hp.1)
    have hwx : x = solution W q x.1 := by
      refine Prod.ext rfl ?_
      by_contra hn
      exact (hxv.stable_min x.2 hx2 hn).not_ge (hu.trans hp.1)
    have hxrep : chart x = representative W q x.1 :=
      (congrArg chart hwx).trans (solution_value hxv.recovery)
    exact hxy.trans ((congrArg shape hxrep).trans
      ((horbit x.1 hi).trans (congrArg shape (solution_value hv.recovery).symm)))
  refine ⟨⟨hc,fun Y hy => ?_⟩, fun Y hy => hsolve Y hy.1 (hy.2 X hc)⟩
  rcases le_total (Energy (dot f) X) (Energy (dot f) Y) with hh | hh
  · exact hh
  exact (same_energy f (hsolve Y hy hh)).ge

def rayPoint (p : Plane × ℝ) : Key := (p.1,(0,p.2))

def raySlice (W : Family) (p : Plane × ℝ) : Slice :=
  solution W p.1 (0,p.2)

theorem ray_tends (h : Model W P) : Tendsto (raySlice W) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto rayPoint (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto 0
  have hg := (graph_analytic h).continuousAt.tendsto
  rw [graph_zero h] at hg
  exact ((continuous_snd.tendsto (0:Key)).comp ht).prodMk_nhds (hg.comp ht)

theorem point_tends (h : Model W P) :
    Tendsto (fun p => chart (raySlice W p)) (𝓝 0) (𝓝 bipyramid) := by
  have hc := (chart_analytic 0).continuousAt.tendsto
  rw [chart_zero] at hc
  exact hc.comp (ray_tends h)

end Sphere.M617.Local
