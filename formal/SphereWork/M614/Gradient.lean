import SphereWork.M614.Checker

/-! Reorganize the ordered half of the edge sum into seven ambient forces,
and apply the transpose of the derivative of the chart. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

def directed (b : Bool) (u : Points 7) (i j : Fin 7) : E :=
  if i = j then 0 else weight b ⟪Y u i,Y u j⟫ • Y u j

def force (b : Bool) (u : Points 7) (i : Fin 7) := ∑ j, directed b u i j

def chartGrad (b : Bool) (u : Points 7) (i : Fin 7) : E :=
  (2*(1+‖u i‖^2)⁻¹) • (force b u i -
    ⟪bipyramid i + Y u i,force b u i⟫ • u i)

private theorem regroup (f : Fin 7 → Fin 7 → ℝ) (h : ∀ i, f i i = 0) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i j + f j i)) =
      ∑ i : Fin 7, ∑ j : Fin 7, f i j := by
  simp only [Finset.sum_filter,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h'|rfl|h'
  · simp [h',h'.not_gt]
  · simp [h]
  · simp [h',h'.not_gt]

theorem D_as_gradient (b : Bool) (u v : Points 7) :
    D b u v = ∑ i, ⟪v i, chartGrad b u i⟫ := by
  let f (i j : Fin 7) := ⟪L u v i,directed b u i j⟫
  have h : ∀ i, f i i = 0 := by simp [f,directed]
  calc
    D b u v = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i j + f j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij := (Finset.mem_filter.mp hj).2
      simp only [f,pairD,directed,ite_eq_right hij.ne,ite_eq_right hij.ne.symm,real_inner_smul_right,
        real_inner_comm (Y u i) (Y u j), real_inner_comm (Y u i) (L u v j),mul_add]
    _ = ∑ i, ∑ j, f i j := regroup f h
    _ = ∑ i, ⟪v i,chartGrad b u i⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j, ⟪L u v i,directed b u i j⟫) = _
      rw [← inner_sum]
      change ⟪L u v i, force b u i⟫ = _
      rw [L,chartGrad,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
        inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm (u i) (v i)]
      ring

namespace ChartRows
variable {a : ChartRows} {g : Forces} {b r : Bool} {d : Seq4}

theorem Checks.directedValue (h : Checks a g b r d) (i j : Fin 7) :
    VectorData 5 (fun t => directed b (poly a.u t) i j) (a.term b i j) := by
  by_cases hij : i = j
  · simpa [directed,term,hij] using VectorData.zero 5
  have hv := (h.symmInv hij).lower (show 5 ≤ 10 by decide)
  have hy := (h.chartValue j).lower (show 5 ≤ 10 by decide)
  cases b
  · simpa only [directed,term,weight,ite_eq_right hij, Bool.false_eq_true,↓reduceIte] using!
      hy.scale (hv.mul hv)
  · simpa only [directed,term,weight,ite_eq_right hij,↓reduceIte] using! hy.scale hv

theorem Checks.forceValue (h : Checks a g b r d) (i : Fin 7) :
    VectorData 5 (fun t => Sphere.Proofs.M614Work.force b (poly a.u t) i) (g.f i) :=
  (VectorData.total (F := fun j t => directed b (poly a.u t) i j) (a := a.term b i)
    (h.directedValue i)).eq_of_check (h.force i)

theorem Checks.gradValue (h : Checks a g b r d) (i : Fin 7) :
    VectorData 5 (fun t => chartGrad b (poly a.u t) i) (multipliers g r i) := by
  have hf := h.forceValue i
  have hy := (h.chartValue i).lower (show 5 ≤ 10 by decide)
  have hu := (h.input i).lower (show 5 ≤ 10 by decide)
  have hd := (h.den i).lower (show 5 ≤ 10 by decide)
  exact ((hf.sub (hu.scale (((fixed_base i 5).add hy).ip hf))).scale
    ((Scalar.two 5).mul hd)).eq_of_check (h.projection i)

end ChartRows

end Sphere.Proofs.M614Work
