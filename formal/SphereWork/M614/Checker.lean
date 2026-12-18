import SphereWork.M614.Trial

/-!
Finite identities used by the two-ray calculation. The only inputs are
polynomials, proposed reciprocals, chart values, and multipliers for
the vanishing stable projections. Each identity is checked in the kernel.
-/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

structure ChartRows where
  u : Block
  d : Fin 7 → Seq4
  y : Block
  inv : Fin 7 → Fin 7 → Seq4

structure Forces where
  f : Block
  normal : Fin 7 → Seq4
  spin : Seq4
  softTerm : Seq4

namespace ChartRows

def lengthSq (a : ChartRows) (i : Fin 7) := (a.u i).ip (a.u i)
def chartAt (a : ChartRows) (i : Fin 7) :=
  (((baseX i).scale (Seq4.one.sub (a.lengthSq i))).add
    ((a.u i).scale .two)).scale (a.d i)
def chartCheck (a : ChartRows) (i : Fin 7) :=
  Seq4.check 10 ((Seq4.one.add (a.lengthSq i)).mul (a.d i)) .one &&
  Triple.check 10 (a.chartAt i) (a.y i)

def edge (a : ChartRows) (i j : Fin 7) := (a.y i).ip (a.y j)
def inverseCheck (a : ChartRows) (i : Fin 7) :=
  checkSeven fun j => if i < j then
    Seq4.check 10 ((Seq4.one.sub (a.edge i j)).mul (a.inv i j)) .one else true

def sortedInv (a : ChartRows) (i j : Fin 7) := if i < j then a.inv i j else a.inv j i

def term (a : ChartRows) (b : Bool) (i j : Fin 7) :=
  if i = j then Triple.zero else
    let v := a.sortedInv i j
    (a.y j).scale (if b then v else v.mul v)

def forceCheck (a : ChartRows) (b : Bool) (g : Forces) (i : Fin 7) :=
  Triple.check 5 (Triple.total (a.term b i)) (g.f i)

def grad (a : ChartRows) (g : Forces) (i : Fin 7) :=
  let q := ((baseX i).add (a.y i)).ip (g.f i)
  ((g.f i).sub ((a.u i).scale q)).scale (Seq4.two.mul (a.d i))

def spinAxis (r : Bool) := if r then spinX else spinY

def multipliers (g : Forces) (r : Bool) (i : Fin 7) :=
  (((baseX i).scale (g.normal i)).add ((spinAxis r i).scale g.spin)).add
    ((soft r i).scale g.softTerm)

def gradCheck (a : ChartRows) (r : Bool) (g : Forces) (i : Fin 7) :=
  Triple.check 5 (a.grad g i) (multipliers g r i)

/-- For the log potential we form the derivative directly. For the inverse
potential we differentiate the checked reciprocal. -/
def slope (a : ChartRows) (b : Bool) (i j : Fin 7) :=
  if i < j then
    if b then (a.edge i j).diff.mul (a.inv i j) else (a.inv i j).diff
  else Seq4.z

def totalSlope (a : ChartRows) (b : Bool) :=
  Seq4.sum fun i => Seq4.sum (a.slope b i)

structure Checks (a : ChartRows) (g : Forces) (b r : Bool) (d : Seq4) : Prop where
  trial : trialCheck r a.u = true
  chart : ∀ i, a.chartCheck i = true
  edges : ∀ i, a.inverseCheck i = true
  force : ∀ i, a.forceCheck b g i = true
  projection : ∀ i, a.gradCheck r g i = true
  energy : Seq4.check 9 (a.totalSlope b) d = true

variable {a : ChartRows} {g : Forces} {b r : Bool} {d : Seq4}

theorem Checks.input (h : Checks a g b r d) (i : Fin 7) :
    VectorData 10 (fun t => poly a.u t i) (a.u i) := poly_data h.trial i

theorem Checks.den (h : Checks a g b r d) (i : Fin 7) :
    Scalar 10 (fun t => (1+‖poly a.u t i‖^2)⁻¹) (a.d i) :=
  ((Scalar.one _).add (h.input i).norm_sq).inv (Bool.and_eq_true_iff.mp (h.chart i)).1

theorem Checks.chartValue (h : Checks a g b r d) (i : Fin 7) :
    VectorData 10 (fun t => Y (poly a.u t) i) (a.y i) :=
  ((((fixed_base i 10).scale ((Scalar.one 10).sub (h.input i).norm_sq)).add
    ((h.input i).scale (Scalar.two 10))).scale (h.den i)).eq_of_check
      (Bool.and_eq_true_iff.mp (h.chart i)).2

theorem Checks.edgeValue (h : Checks a g b r d) (i j : Fin 7) :
    Scalar 10 (fun t => ⟪Y (poly a.u t) i, Y (poly a.u t) j⟫) (a.edge i j) :=
  (h.chartValue i).ip (h.chartValue j)

theorem Checks.inverseValue (h : Checks a g b r d) {i j : Fin 7} (hij : i < j) :
    Scalar 10 (fun t => invOne ⟪Y (poly a.u t) i, Y (poly a.u t) j⟫) (a.inv i j) := by
  have he := seven (h.edges i) j
  rw [ite_eq_left hij] at he
  exact (((Scalar.one 10).sub (h.edgeValue i j)).inv he).congr_fun fun _ => (one_div _).symm

theorem Checks.symmInv (h : Checks a g b r d) {i j : Fin 7} (hne : i ≠ j) :
    Scalar 10 (fun t => invOne ⟪Y (poly a.u t) i, Y (poly a.u t) j⟫) (a.sortedInv i j) := by
  unfold sortedInv
  split
  · rename_i hij
    exact h.inverseValue hij
  · rename_i hij
    exact (h.inverseValue (lt_of_le_of_ne (not_lt.mp hij) hne.symm)).congr_fun
      fun t => congrArg invOne (real_inner_comm _ _)

end ChartRows

end Sphere.Proofs.M614Work
end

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
end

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
end

/-!
The zero-order coefficient of a logarithm need never be computed. We
check the first ten coefficients of the derivative instead and compare
energies with the same value at the origin.
-/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

namespace ChartRows
variable {a a' : ChartRows} {g g' : Forces} {b r : Bool} {d d' : Seq4}

def energyTerm (b : Bool) (v : Block) (i j : Fin 7) (t : ℝ) :=
  if i < j then potential b ⟪Y (poly v t) i,Y (poly v t) j⟫ else 0

theorem energy_sum (b : Bool) (v : Block) :
    (fun t => H b (poly v t)) = fun t => ∑ i, ∑ j, energyTerm b v i j t := by
  funext t
  simp only [H,Energy,dot,Finset.sum_filter,energyTerm]

theorem Checks.edge_lt (h : Checks a g b r d) {i j : Fin 7} (hij : i < j) :
    ⟪Y (poly a.u 0) i,Y (poly a.u 0) j⟫ < 1 := by
  rw [(poly_trial h.trial).2.1,Y_zero]
  exact base_lt i j hij

theorem Checks.termData (h : Checks a g b r d) (i j : Fin 7) :
    TaylorData 10 (energyTerm b a.u i j) (tc (energyTerm b a.u i j)) := by
  refine ⟨?_,fun _ _ => rfl⟩
  unfold energyTerm
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    have ha : ContDiffAt ℝ (10:ℕ) (potential b) ⟪Y (poly a.u 0) i,Y (poly a.u 0) j⟫ :=
      (pot_analytic b (h.edge_lt hij)).contDiffAt
    exact ha.comp 0 (TaylorData.smooth (h.edgeValue i j))
  · simp only [ite_eq_right hij]
    exact contDiffAt_const

theorem Checks.termSlope (h : Checks a g b r d) (i j : Fin 7) :
    Scalar 9 (deriv (energyTerm b a.u i j)) (a.slope b i j) := by
  by_cases hij : i < j
  · have hi := h.inverseValue hij
    unfold energyTerm slope
    simp only [ite_eq_left hij]
    cases b
    · exact hi.diff
    · let e (t : ℝ) := ⟪Y (poly a.u t) i,Y (poly a.u t) j⟫
      have hd : Scalar 10 e (a.edge i j) := h.edgeValue i j
      have hs := TaylorData.smooth hd
      refine (hd.diff.mul (hi.lower (show 9 ≤ 10 by decide))).congr ?_
      have ht : e 0 < 1 := h.edge_lt hij
      filter_upwards [hs.eventually (by norm_num),hs.continuousAt.eventually (gt_mem_nhds ht)]
        with t ht' hlt
      have he := (ht'.differentiableAt (by norm_num)).hasDerivAt
      exact (((pot_hasDeriv true (t := e t) hlt).comp (h := e) t he).deriv).trans (mul_comm _ _)
  · unfold energyTerm slope
    simp only [ite_eq_right hij]
    exact (Scalar.zero 9).congr_fun fun t => (hasDerivAt_const t (0:ℝ)).deriv.symm

theorem Checks.energyData (h : Checks a g b r d) :
    TaylorData 10 (fun t => H b (poly a.u t)) (tc (fun t => H b (poly a.u t))) ∧
    Scalar 9 (deriv (fun t => H b (poly a.u t))) d := by
  have he := TaylorData.sum (s := Finset.univ) (F := fun i t => ∑ j, energyTerm b a.u i j t)
    (P := fun i k => ∑ j, tc (energyTerm b a.u i j) k)
    (fun i _ => TaylorData.sum (s := Finset.univ) (F := energyTerm b a.u i)
      (P := fun j => tc (energyTerm b a.u i j)) (fun j _ => h.termData i j))
  rw [energy_sum]
  refine ⟨⟨he.smooth,fun _ _ => rfl⟩,?_⟩
  apply Scalar.eq_of_check (x := a.totalSlope b) _ h.energy
  refine (TaylorData.derivData (n := 9) he).rewrite ?_
  intro k hk
  rw [totalSlope, Seq4.val_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Seq4.val_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (tc_deriv _ _).symm.trans (TaylorData.eq (h.termSlope i j) k hk)

theorem energy_limit {l : ℝ} (h : Checks a g b false d) (h' : Checks a' g' b true d')
    (hd : ∀ k ≤ 9, (d.sub d').val k = if k = 9 then 10*l else 0) :
    Tendsto (fun t => (H b (poly a.u t) - H b (poly a'.u t)) / t^10)
      (𝓝[>] (0:ℝ)) (𝓝 l) := by
  let f (t : ℝ) := H b (poly a.u t)
  let q (t : ℝ) := H b (poly a'.u t)
  have ha : TaylorData 10 (fun t => f t - q t) (fun k => if k = 10 then l else 0) := by
    apply (h.energyData.1.sub h'.energyData.1).rewrite
    rintro (_|k) hk
    · simp only [tc_zero,(poly_trial h.trial).2.1,(poly_trial h'.trial).2.1,sub_self]
      rfl
    · have hk' : k ≤ 9 := by omega
      have hdiff : ((k:ℝ)+1)*(tc f (k+1) - tc q (k+1)) = if k = 9 then 10*l else 0 := by
        rw [mul_sub,← tc_deriv,← tc_deriv, TaylorData.eq h.energyData.2 k hk',
          TaylorData.eq h'.energyData.2 k hk',← Seq4.val_sub,hd k hk']
      by_cases h9 : k = 9
      · subst k
        norm_num at hdiff ⊢
        exact hdiff
      · rw [ite_eq_right h9] at hdiff
        rw [ite_eq_right (show k + 1 ≠ 10 by omega)]
        exact (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  have ht := ha.limit.add_const l
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Finset.sum_eq_single_of_mem 10 (by decide : 10 ∈ Finset.range (10+1))]
  · simp [f,q]
    field_simp
    ring
  · intro k _ hk
    rw [ite_eq_right hk,zero_mul]

end ChartRows

end Sphere.Proofs.M614Work
end
