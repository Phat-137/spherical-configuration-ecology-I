import SphereWork.M617.Local.Restoration

/-!
# Nondegeneracy at the boundary phase

The stable-line argument is adapted from @inertia42's
[SphereWork/M625/SlicePositive.lean](https://github.com/Phat-137/spherical-configuration-ecology-I/blob/c252f461427af084ff1fab56f4d4961810c2d68f/formal/SphereWork/M625/SlicePositive.lean),
CC BY-NC 4.0, see LICENSE and NOTICE.md. Here the invariant map can be
singular. In each moving critical direction we compare directly to a
quadratic in the line parameter downstairs.
-/

namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

private theorem quadratic_second (b a : ℝ) :
    deriv (deriv (fun t : ℝ => b + a * t^2)) 0 = 2 * a := by
  have h : deriv (fun t : ℝ => b + a * t^2) = fun t => (2*a)*t := by
    funext t
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id' t).pow 2).const_mul a).const_add b using 1
    simp
    ring
  rw [h]
  simp

theorem slice_positive_of_growth {δ : ℝ} {W : Family} {P : Profile} {q z : Plane}
    (d : Region W P δ) (hq : ‖q‖ < δ) (hx : ‖solution W q z‖ < δ)
    (hg : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z,
      c * ‖y - z‖^2 ≤ P q (pentInvariant y) - P q (pentInvariant z)) :
    SlicePositive q (solution W q z) := by
  let x := solution W q z
  have hx' : ‖x‖ < δ := hx
  have hz : ‖z‖ < δ := (norm_fst_le x).trans_lt hx'
  have hu := d.valid q z hq hz
  intro v hv
  by_cases he : v.1 = 0
  · have he' : v.2 ≠ 0 := fun h => hv (Prod.ext he h)
    have ha : AnalyticAt ℝ energy ((q,z),x.2+(0:ℝ) • v.2) := by
      rw [zero_smul,add_zero]
      exact hu.stable_an
    have hd := (hessian_line (t := 0) (x := x.2) (v := v.2) ha).deriv
    rw [zero_smul,add_zero] at hd
    have heq : (fun t : ℝ => lifted q (solution W q z + t • v)) =
        fun t : ℝ => energy ((q,z),x.2+t • v.2) := by
      funext t
      simp [lifted,solution,x,he]
    rw [heq,hd]
    exact hu.stable_pd _ he'
  obtain ⟨c,hc,hg⟩ := hg
  let u := fun t : ℝ => z+t • v.1
  let w := fun t : ℝ => x.2+t • v.2
  have h₀ : u 0 = z := by simp [u]
  have hw₀ : w 0 = x.2 := by simp [w]
  have ha : AnalyticAt ℝ u 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hb : AnalyticAt ℝ w 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let F := fun t => energy ((q,u t),w t)
  let a := c * ‖v.1‖^2
  let G := fun t : ℝ => P q (pentInvariant z) + a * t^2
  have hF : AnalyticAt ℝ F 0 :=
    hu.stable_an.comp_of_eq ((analyticAt_const.prod ha).prod hb)
      (by rw [h₀,hw₀]; rfl)
  have hG : AnalyticAt ℝ G 0 :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  have heq : F 0 = G 0 := by
    simp only [F,G,h₀,hw₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact hu.recovery.value
  have hl : ∀ᶠ t in 𝓝 0, G t ≤ F t := by
    have hw : ‖w 0‖ < δ := by rw [hw₀]; exact (norm_snd_le x).trans_lt hx'
    have hsmall : ‖u 0‖ < δ := by rwa [h₀]
    have ht : Tendsto u (𝓝 0) (𝓝 z) := h₀ ▸ ha.continuousAt.tendsto
    filter_upwards [ha.continuousAt.norm.eventually (gt_mem_nhds hsmall),
      hb.continuousAt.norm.eventually (gt_mem_nhds hw),ht.eventually hg] with t ht hw he'
    have hbound : P q (pentInvariant (u t)) ≤ F t :=
      (d.valid q (u t) hq ht).lower _ hw
    refine le_trans ?_ hbound
    have heq' : a * t^2 = c * ‖u t-z‖^2 := by
      rw [show u t-z = t • v.1 by simp [u],norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      unfold a
      ring
    unfold G
    rw [heq']
    exact add_le_of_le_sub_left he'
  have hpos : 0 < deriv (deriv G) 0 := by
    unfold G
    rw [quadratic_second]
    exact mul_pos (by norm_num) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr he)))
  exact hpos.trans_le (second_comparison hF hG heq hl)

theorem nondegenerate_of_growth {δ : ℝ} {W : Family} {P : Profile} {q z : Plane}
    (d : Region W P δ) (hq : ‖q‖ < δ) (hx : ‖solution W q z‖ < δ)
    (hm : Minimum (dot (potential q)) (chart (solution W q z)))
    (hs : Function.Surjective (fderiv ℝ augment (center (solution W q z))))
    (ha : KernelAnalytic (potential q) (chart (solution W q z)))
    (hg : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z,
      c * ‖y - z‖^2 ≤ P q (pentInvariant y) - P q (pentInvariant z)) :
    Nondegenerate (potential q) (chart (solution W q z)) :=
  restore hs ha hm (slice_positive_of_growth d hq hx hg)

end
end Sphere.M617.Local
