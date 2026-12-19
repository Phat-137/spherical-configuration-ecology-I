/- Adapted for M617 from formal/SphereWork/M625/Model.lean by @inertia42.
   https://github.com/Phat-137/spherical-configuration-ecology-I/tree/c252f461427af084ff1fab56f4d4961810c2d68f/formal/SphereWork/M625
   CC BY-NC 4.0. See LICENSE and NOTICE.md. Isolated namespace and imports.
   M617 uses the one-parameter half-turn branch and a boundary minimum. -/
import SphereWork.M617.Local.Block
import SphereWork.M617.Local.Pole

namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


abbrev Family := Plane → Plane → V
abbrev Profile := Plane → Plane → ℝ

def potential (q : Plane) := halfBranch q.1
def flat (P : Profile) (p : Plane × Plane) := P p.1 p.2

theorem dot_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V → E} {x : V} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => ⟪u t,v t⟫) x := by
  have comp {w : V → E} (hw : AnalyticAt ℝ w x) (i : Fin 3) :
      AnalyticAt ℝ (fun t => w t i) x :=
    (((EuclideanSpace.proj i : E →L[ℝ] ℝ)).analyticAt _).comp hw
  simp only [dotCoordinates]
  exact (((comp hu 0).mul (comp hv 0)).add ((comp hu 1).mul (comp hv 1))).add
    ((comp hu 2).mul (comp hv 2))

theorem second_smul (f : ℝ → ℝ) (a : ℝ) (v : V) :
    secondVar f bipyramid (a • v) = a^2 * secondVar f bipyramid v := by
  simp only [secondVar,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

structure Model (W : Family) (P : Profile) : Prop where
  minimum : UniqueMin (potential 0) bipyramid
  stable_pos : ∀ w, inStableBlock w → w ≠ 0 →
    0 < secondVar (potential 0) bipyramid w
  kernel : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
    (fun p : Plane × ℝ => potential p.1 p.2) (0,t)
  analyticW : AnalyticAt ℝ (fun x : Plane × Plane => W x.1 x.2) 0
  analyticP : AnalyticAt ℝ (fun x : Plane × Plane => P x.1 x.2) 0
  reduced : ∀ᶠ q in 𝓝 (0:Plane), reducedPent (potential q) (W q) (P q)
  radial : ∀ᶠ q in 𝓝 (0:Plane), radialDer (P q) 1 = 10 * criticalD (potential q)

end
end Sphere.M617.Local
