import SphereWork.M614.First

/-! The second derivative on the chart carries a factor four. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

@[simp] theorem L_zero (v : Points 7) (i : Fin 7) : L 0 v i = (2:ℝ) • v i := by
  simp [L]

theorem Y_radial (v : Points 7) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => Y (t • v) i) ((2:ℝ) • v i) 0 := by
  simpa only [zero_add, L_zero] using Y_line 0 v i

theorem L_radial (v : Points 7) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => L (t • v) v i) ((-4*‖v i‖^2) • bipyramid i) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v i) (v i) 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const (v i)
  have hq : HasDerivAt (fun t : ℝ => 1+‖t • v i‖^2) 0 0 := by
    have h := (hv.inner ℝ hv).const_add 1
    simpa only [real_inner_self_eq_norm_sq, zero_smul, inner_zero_left,
      inner_zero_right, zero_add] using! h
  have ha : HasDerivAt (fun t : ℝ => 2*(1+‖t • v i‖^2)⁻¹) 0 0 := by
    simpa using! (hq.inv (by simp)).const_mul 2
  have hb : HasDerivAt (fun t : ℝ => ⟪t • v i,v i⟫) (‖v i‖^2) 0 := by
    simpa only [inner_zero_right,zero_add,real_inner_self_eq_norm_sq] using!
      hv.inner ℝ (hasDerivAt_const (0:ℝ) (v i))
  have hc := (hb.smul ((Y_radial v i).const_add (bipyramid i))).const_sub (v i)
  have h := ha.smul hc
  simp only [zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one,
    mul_one, inner_zero_left, zero_add, Y_zero] at h
  exact h.congr_deriv (by module)

def pairQ (b : Bool) (v : Points 7) (i j : Fin 7) :=
  let t := ⟪bipyramid i,bipyramid j⟫
  iteratedDeriv 2 (potential b) t * edgeD bipyramid v i j ^ 2 +
    deriv (potential b) t * (2*⟪v i,v j⟫ - t*(‖v i‖^2 + ‖v j‖^2))

theorem pairD_radial (b : Bool) (v : Points 7) (i j : Fin 7) (hij : i < j) :
    HasDerivAt (fun t : ℝ => pairD b (t • v) v i j) (4 * pairQ b v i j) 0 := by
  let q (t : ℝ) := ⟪Y (t • v) i, Y (t • v) j⟫
  have hq : q 0 < 1 := by simpa [q] using base_lt i j hij
  have hd := (weight_hasDeriv b hq).comp (h := q) 0 ((Y_radial v i).inner ℝ (Y_radial v j))
  have ha := (L_radial v i).inner ℝ (Y_radial v j)
  have hb := (Y_radial v i).inner ℝ (L_radial v j)
  have h := hd.mul (ha.add hb)
  refine h.congr_deriv ?_
  simp only [q, Pi.add_apply, Function.comp_apply, pairQ, edgeD, zero_smul, Y_zero, L_zero,
    real_inner_smul_left, real_inner_smul_right, (pot_hasDeriv b (base_lt i j hij)).deriv]
  ring

theorem radial_second (b : Bool) (v : Points 7) :
    HasDerivAt (fun t : ℝ => D b (t • v) v) (4 * secondVar (potential b) bipyramid v) 0 := by
  have h := edge_sum_deriv (F := fun i j t => pairD b (t • v) v i j)
    (G := fun i j => 4 * pairQ b v i j) (pairD_radial b v)
  simpa only [D, secondVar, Finset.mul_sum, pairQ] using! h

theorem chart_hessian (b : Bool) (v : Points 7) :
    fderiv ℝ (fderiv ℝ (H b)) 0 v v = 4 * secondVar (potential b) bipyramid v := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const v
  have hf : HasFDerivAt (fderiv ℝ (H b)) (fderiv ℝ (fderiv ℝ (H b)) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact (((H_smooth b).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hd := (hf.comp_hasDerivAt (l := fderiv ℝ (H b)) (f := fun t : ℝ => t • v) 0 hv).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero,add_zero,Function.comp_apply] at hd
  have h0 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hv.continuousAt.tendsto
  have he : (fun t : ℝ => D b (t • v) v) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ (H b) (t • v) v) := by
    filter_upwards [h0.eventually (near_first b)] with t ht using (ht v).symm
  exact (hd.congr_of_eventuallyEq he).unique (radial_second b v)

theorem chart_positive (hm : M610) (b : Bool) (v : Points 7)
    (hs : inStableBlock v) (hne : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ (H b)) 0 v v := by
  rw [chart_hessian]
  refine mul_pos (by norm_num) ?_
  cases b
  · exact hm.2.2.1 _ hs hne
  · exact Loc.stable_pos _ hs hne

end Sphere.Proofs.M614Work
