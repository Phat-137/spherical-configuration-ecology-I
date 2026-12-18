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
