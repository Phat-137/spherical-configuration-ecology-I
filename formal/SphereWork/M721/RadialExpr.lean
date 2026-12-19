import SphereWork.M721.IntervalExpr
import SphereWork.M721.RadialCoordinates
import SphereWork.M721.RegionRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual expressions for the four radii with normalized root coordinates.
The checker interprets the same tree over dyadics and over the real
configuration; the exact equality is the bridge for the middle proof. -/
noncomputable section
namespace Sphere.Proofs.M721Work

namespace IExpr

def rat (p q : ℤ) : IExpr n := .div (.int p) (.int q)

@[simp] lemma real_rat (x : Fin n → ℝ) (p q : ℤ) :
    (rat p q).real x=(p:ℝ)/(q:ℝ) := rfl

end IExpr

abbrev RadialExpr := IExpr 4

def d2Expr : RadialExpr := .square (.var 0)

def baseSqExpr : RadialExpr :=
  .add (.rat 1 3)
    (.div (.mul (.add (.var 1) (.neg (.rat 1 2))) d2Expr) (.int 2))

def baseExpr : RadialExpr := .sqrt baseSqExpr

def halfGapExpr : RadialExpr := .div (.var 0) (.int 2)

def aExpr : RadialExpr := .add baseExpr halfGapExpr

def bExpr : RadialExpr := .add baseExpr (.neg halfGapExpr)

def uExpr : RadialExpr := .add bExpr (.mul (.var 2) d2Expr)

def vExpr : RadialExpr := .add aExpr (.mul (.var 3) d2Expr)

lemma baseSqExpr_exact {a b u v : ℝ} (hab : b<a) :
    baseSqExpr.real (middlePoint a b u v)=((a+b)/2)^2 := by
  unfold baseSqExpr d2Expr
  change 1/3+(radialD0 a b + -(1/2))*(radialGap a b)^2/2 = ((a+b)/2)^2
  simpa only [sub_eq_add_neg] using (radial_base_square hab).symm

lemma baseExpr_safe {a b u v : ℝ} (hab : b<a) :
    baseExpr.realRadicalsNonnegative (middlePoint a b u v) := by
  constructor
  · simp only [baseSqExpr,d2Expr,IExpr.rat,IExpr.realRadicalsNonnegative,true_and]
  · rw [baseSqExpr_exact hab]
    exact sq_nonneg _

lemma real_radii_expr_exact {a b u v : ℝ} (hb : 0<b) (hab : b<a) :
    let t := middlePoint a b u v
    aExpr.real t=a ∧ bExpr.real t=b ∧ uExpr.real t=u ∧ vExpr.real t=v := by
  obtain ⟨ha',hb'⟩ := radii_from_normalized hb hab
  obtain ⟨hu',hv'⟩ := other_radii_from_normalized (u:=u) (v:=v) hab
  dsimp only
  have heA : aExpr.real (middlePoint a b u v)=a := by
    change Real.sqrt (1/3+(radialD0 a b + -(1/2))*(radialGap a b)^2/2)+
      radialGap a b/2=a
    simpa only [sub_eq_add_neg] using ha'.symm
  have heB : bExpr.real (middlePoint a b u v)=b := by
    change Real.sqrt (1/3+(radialD0 a b + -(1/2))*(radialGap a b)^2/2)+
      -(radialGap a b/2)=b
    simpa only [sub_eq_add_neg] using hb'.symm
  refine ⟨heA,heB,?_,?_⟩
  · change bExpr.real (middlePoint a b u v)+radialU a b u*(radialGap a b)^2=u
    rw [heB]
    exact hu'.symm
  · change aExpr.real (middlePoint a b u v)+radialV a b v*(radialGap a b)^2=v
    rw [heA]
    exact hv'.symm

end Sphere.Proofs.M721Work
