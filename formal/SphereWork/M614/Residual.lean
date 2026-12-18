import SphereWork.M614.Gradient

/-! Test the checked multipliers against arbitrary stable directions. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

namespace ChartRows
variable {a : ChartRows} {g : Forces} {b r : Bool} {d : Seq4}

def axisRotation (r : Bool) := if r then Ax else Ay

theorem axisRotation_fixed (r : Bool) (i : Fin 7) :
    Fixed (spinAxis r i) (axisRotation r (bipyramid i)) := by
  cases r
  · exact fixed_spinY i
  · exact fixed_spinX i

theorem orthogonal_multipliers (g : Forces) (r : Bool) {w : Points 7} (hw : inStableBlock w)
    (k : ℕ) : (∑ i, ⟪w i,(multipliers g r i).val k⟫) = 0 := by
  have hr : Rotational bipyramid (fun i => axisRotation r (bipyramid i)) := by
    cases r
    · exact rot_of Ay Ay_skew
    · exact rot_of Ax Ax_skew
  have hr' := hw.1.2 _ hr
  have hc := hw.2 (axis r 1)
  have ht (i : Fin 7) : ⟪w i,bipyramid i⟫ = 0 := (real_inner_comm _ _).trans (hw.1.1 i)
  simp only [multipliers,Triple.val_add,(fixed_base _).scale,(axisRotation_fixed r _).scale,
    (fixed_mode r _).scale,inner_add_right,real_inner_smul_right,ht,mul_zero,zero_add,
    Finset.sum_add_distrib,← Finset.mul_sum,hr',hc]

theorem Checks.residual (h : Checks a g b r d) : Residual b (poly a.u) := by
  intro u hu hus
  let f (i : Fin 7) (t : ℝ) :=
    (⟪u t i,chartGrad b (poly a.u t) i⟫ -
     ∑ k ∈ Finset.range 6, ⟪u t i,(multipliers g r i).val k⟫*t^k) / t^5
  have ht (i : Fin 7) : Tendsto (f i) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (h.gradValue i).limit_inner (w := fun t => u t i)
      ((continuous_apply i).continuousAt.comp hu)
  have he : Tendsto (fun t => ∑ i, f i t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using!
      (tendsto_finsetSum Finset.univ (fun i _ => ht i))
  refine he.congr' ?_
  filter_upwards [hus] with t hs
  simp only [f, ← Finset.sum_div, Finset.sum_sub_distrib, D_as_gradient]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range 6)]
  simp only [← Finset.sum_mul,orthogonal_multipliers g r hs,zero_mul,Finset.sum_const_zero,sub_zero]

end ChartRows

end Sphere.Proofs.M614Work
