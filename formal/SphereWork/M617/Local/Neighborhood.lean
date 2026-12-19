/- Adapted for M617 from formal/SphereWork/M625/Neighborhood.lean by @inertia42.
   https://github.com/Phat-137/spherical-configuration-ecology-I/tree/c252f461427af084ff1fab56f4d4961810c2d68f/formal/SphereWork/M625
   CC BY-NC 4.0. See LICENSE and NOTICE.md. Isolated namespace and imports.
   M617 uses the one-parameter half-turn branch and a boundary minimum. -/
import SphereWork.M617.Local.Recovery

/-! # Simultaneous control on a fixed neighborhood of the slice -/

namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def lifted (q : Plane) (x : Slice) := energy ((q,x.1),x.2)

def solution (W : Family) (q z : Plane) : Slice := (z,graph W (q,z))

structure Valid (W : Family) (P : Profile) (δ : ℝ) (q z : Plane) : Prop where
  recovery : GraphAt W P (q,z)
  stable_an : AnalyticAt ℝ (energy) ((q,z),graph W (q,z))
  stable_pd : Positive (energy) ((q,z),graph W (q,z))
  stable_min : ∀ w : S, ‖w‖ < δ → w ≠ graph W (q,z) →
    P q (pentInvariant z) < lifted q (z,w)

structure Region (W : Family) (P : Profile) (δ : ℝ) : Prop where
  pos : 0 < δ
  valid : ∀ q z : Plane, ‖q‖ < δ → ‖z‖ < δ → Valid W P δ q z

theorem make_region {W : Family} {P : Profile} (h : Model W P) :
    ∃ δ, Region W P δ := by
  obtain ⟨r,hr,hs⟩ := strict_near (energy_analytic h) (energy_positive h)
  have hu := (graph_analytic h).continuousAt.tendsto
  rw [graph_zero h] at hu
  have hg : ∀ᶠ x in 𝓝 (0:Key), ‖graph W x‖ < r :=
    hu.norm.eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp ((graph_near h).and hg)
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr
  have hr' : δ ≤ r := min_le_right _ _
  refine ⟨δ,hδ,fun q z hq hz => ?_⟩
  obtain ⟨hgraph,hu'⟩ := hball (y := (q,z)) (by
    rw [dist_zero_right,Prod.norm_def]
    exact (max_lt hq hz).trans_le (min_le_left _ _))
  have hp := hs (q,z) (graph W (q,z)) (by
    rw [Prod.norm_def]
    exact (max_lt hq hz).trans_le hr') hu'
  refine ⟨hgraph,hp.1,hp.2.1,?_⟩
  intro w hw hn
  exact hgraph.value.symm.trans_lt (hp.2.2 hgraph.stationary w (hw.trans_le hr') hn)

variable {δ : ℝ} {W : Family} {P : Profile} {q z : Plane}

theorem Valid.lower (a : Valid W P δ q z) (w : S) (hw : ‖w‖ < δ) :
    P q (pentInvariant z) ≤ lifted q (z,w) := by
  by_cases he : w = graph W (q,z)
  · subst w
    exact a.recovery.value.symm.le
  exact (a.stable_min w hw he).le


end
end Sphere.M617.Local
