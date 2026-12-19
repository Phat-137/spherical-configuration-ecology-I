import SphereWork.M617.Global
import SphereWork.M617.SymModel
import SphereWork.M617.Radial
import SphereWork.M617.Hess

/-!
The analytic germ, the comparison theorem on a stable fibre, and the
geometric tests must all hold on a single neighborhood. Choose that
neighborhood first. Only after the radius of the energy comparison is
fixed do we localize the sublevel set at the original bipyramid.
-/
noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped Topology

variable {W : Family} {P : Profile} {δ : ℝ}

structure Ready (W : Family) (δ : ℝ) (q : Plane) (r : ℝ) : Prop where
  param : ‖q‖ < δ
  small : ‖solution W q (0,r)‖ < δ
  config : Configuration (chart (solution W q (0,r)))
  covers : Function.Surjective (fderiv ℝ augment (center (solution W q (0,r))))
  smooth : KernelAnalytic (potential q) (chart (solution W q (0,r)))
  group : HasType (chart (solution W q (0,r))) C2 [1,2,2,2]
  orbit : ∀ y : Plane, pentInvariant y = pentInvariant (0,r) →
    shape (representative W q y) = shape (representative W q (0,r))

theorem ready_near (hi : M611) (h : Model W P) (d : Region W P δ) :
    ∀ᶠ p in 𝓝 (0 : Plane × ℝ), 0 < p.2 → Ready W δ p.1 p.2 := by
  have hs := ray_tends h
  have ht := point_tends h
  have hc : ∀ᶠ x in 𝓝 (0:Slice), Configuration (chart x) :=
    config_near (by rw [chart_zero]; exact h.minimum.1.1)
      (chart_analytic _).continuousAt chart_unit
  have ha : Tendsto (fun p : Plane × ℝ => (p.1,chart (raySlice W p))) (𝓝 0)
      (𝓝 ((0:Plane),bipyramid)) :=
    (continuous_fst.tendsto (0:Plane × ℝ)).prodMk_nhds ht
  have hp : ∀ᶠ p in 𝓝 (0:Plane × ℝ), ‖p.1‖ < δ :=
    (continuous_fst.tendsto (0:Plane × ℝ)).norm.eventually (gt_mem_nhds (by simpa using d.pos))
  have hx : ∀ᶠ p in 𝓝 (0:Plane × ℝ), ‖raySlice W p‖ < δ :=
    hs.norm.eventually (gt_mem_nhds (by simpa using d.pos))
  filter_upwards [hp,hx,hs.eventually hc,hs.eventually frame_near,
      ha.eventually (kernel_near h),halfType_model h,boundary_orbit hi h]
      with p hq hb hcfg hframe hker hty ho hr
  refine ⟨hq,hb,hcfg,hframe,hker,?_,ho hr⟩
  have hz := (norm_fst_le (raySlice W p)).trans_lt hb
  have he := solution_value (d.valid p.1 (0,p.2) hq hz).recovery
  rw [he]
  apply hty hr
  rw [← show chart (solution W p.1 (0,p.2)) = pentChart (0,p.2) (W p.1 (0,p.2)) from he]
  exact hcfg

theorem branch_exists (hi : M611) (h : Model W P)
    (h13 : M613) (h14 : M614) (h16 : M616) : M617 := by
  obtain ⟨δ,d⟩ := make_region h
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (ready_near hi h d)
  obtain ⟨ha,hv,hs,h0,hn⟩ := radial_data h h13 h14 h16
  obtain ⟨ρ,hρ,hmin⟩ := Sphere.M617.radial_min hi (fun η => P (axisParam η))
    ha hv hs h0 hn ε hε
  have hloc := localize_reference h (lt_min d.pos hρ)
  have hsmall : ∀ᶠ η in 𝓝[>] (0:ℝ), ‖axisParam η‖ < ε :=
    axis_limit.norm.eventually (gt_mem_nhds (by simpa using hε))
  have eventual : ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ X : Points 7,
      UniqueMin (halfBranch η) X ∧ Nondegenerate (halfBranch η) X ∧
      HasType X C2 [1,2,2,2] := by
    filter_upwards [hmin,hloc,hsmall] with η hm hl ht
    obtain ⟨r,hr,hrε,hw,hgrow⟩ := hm
    have hb : dist (axisParam η,r) 0 < ε := by
      rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr]
      exact max_lt ht hrε
    have a : Ready W δ (axisParam η) r := he hb hr
    have hu := unique_global (r := r) d a.param
      ((norm_fst_le _).trans_lt a.small) hρ hw a.orbit a.config hl
    exact ⟨_,hu,nondegenerate_of_growth d a.param a.small hu.1 a.covers a.smooth hgrow,a.group⟩
  obtain ⟨b,hb,ht⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp eventual)
  refine ⟨b,hb,fun η hp hlt => ?_⟩
  exact ht (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]; exact hlt) hp

end Sphere.M617.Local
