import SphereWork.M721.IntervalExtras
import Mathlib.Tactic.NormNum

/-! Reified interval expression checker. The production numeric data can
supply the directed split tree and a finite arithmetic expression, not a
proof of its own correctness. Computation of the enclosures is isolated
from the real semantic proof below. -/
noncomputable section
namespace Sphere.Proofs.M721Work

inductive IExpr (n : ℕ)
  | var : Fin n → IExpr n
  | int : ℤ → IExpr n
  | add : IExpr n → IExpr n → IExpr n
  | mul : IExpr n → IExpr n → IExpr n
  | div : IExpr n → IExpr n → IExpr n
  | neg : IExpr n → IExpr n
  | square : IExpr n → IExpr n
  | sqrt : IExpr n → IExpr n

namespace IExpr

def real {n : ℕ} (x : Fin n → ℝ) : IExpr n → ℝ
  | .var k => x k
  | .int k => (k:ℝ)
  | .add a b => real x a+real x b
  | .mul a b => real x a*real x b
  | .div a b => real x a/real x b
  | .neg a => -real x a
  | .square a => (real x a)^2
  | .sqrt a => Real.sqrt (real x a)

def realRadicalsNonnegative {n : ℕ} (x : Fin n → ℝ) : IExpr n → Prop
  | .var _ | .int _ => True
  | .add a b | .mul a b | .div a b =>
    realRadicalsNonnegative x a ∧ realRadicalsNonnegative x b
  | .neg a | .square a => realRadicalsNonnegative x a
  | .sqrt a => realRadicalsNonnegative x a ∧ 0≤real x a

def check {n : ℕ} (B : Fin n → Dyadic) : IExpr n → Option Dyadic
  | .var i => some (B i)
  | .int j => some (Dyadic.point j)
  | .add a b => do
    let A ← check B a
    let E ← check B b
    return A.add E
  | .mul a b => do
    let A ← check B a
    let E ← check B b
    return A.mul E
  | .div a b => do
    let A ← check B a
    let E ← check B b
    if 0<E.lo then some (A.div E) else none
  | .neg a => do
    let A ← check B a
    return A.neg
  | .square a => do
    let A ← check B a
    return A.squareInterval
  | .sqrt a => do
    let A ← check B a
    if Dyadic.sqrtCheck A A.sqrtInterval then some A.sqrtInterval else none

theorem sound {n : ℕ} {B : Fin n → Dyadic} {x : Fin n → ℝ}
    (hB : ∀ i, (B i).encloses (x i)) (e : IExpr n) (hSafe : e.realRadicalsNonnegative x)
    {I : Dyadic} (hcheck : e.check B=some I) :
    I.encloses (e.real x) := by
  induction e generalizing I with
  | var k =>
    have he : B k=I := Option.some.inj hcheck
    rw [←he]
    exact hB k
  | int k =>
    have he : Dyadic.point k=I := Option.some.inj hcheck
    rw [←he]
    exact Dyadic.exact_sound k
  | add a b ia ib =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      cases hE : b.check B with
      | none => simp [check,hA,hE] at hcheck
      | some E =>
        have he : A.add E=I := by simpa [check,hA,hE] using hcheck
        rw [←he]
        exact Dyadic.add_sound (ia hSafe.1 hA) (ib hSafe.2 hE)
  | mul a b ia ib =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      cases hE : b.check B with
      | none => simp [check,hA,hE] at hcheck
      | some E =>
        have he : A.mul E=I := by simpa [check,hA,hE] using hcheck
        rw [←he]
        exact Dyadic.mul_sound (ia hSafe.1 hA) (ib hSafe.2 hE)
  | div a b ia ib =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      cases hE : b.check B with
      | none => simp [check,hA,hE] at hcheck
      | some E =>
        by_cases hpos : 0<E.lo
        · have he : A.div E=I := by simpa [check,hA,hE,hpos] using hcheck
          rw [←he]
          exact Dyadic.div_sound hpos (ia hSafe.1 hA) (ib hSafe.2 hE)
        · simp [check,hA,hE,hpos] at hcheck
  | neg a ih =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      have he : A.neg=I := by simpa [check,hA] using hcheck
      rw [←he]
      exact Dyadic.neg_sound (ih hSafe hA)
  | square a ih =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      have he : A.squareInterval=I := by simpa [check,hA] using hcheck
      rw [←he]
      exact Dyadic.squareInterval_sound (ih hSafe hA)
  | sqrt a ih =>
    cases hA : a.check B with
    | none => simp [check,hA] at hcheck
    | some A =>
      by_cases hpos : Dyadic.sqrtCheck A A.sqrtInterval
      · have he : A.sqrtInterval=I := by simpa [check,hA,hpos] using hcheck
        rw [←he]
        exact Dyadic.sqrtInterval_sound hpos (ih hSafe.1 hA) hSafe.2
      · simp [check,hA,hpos] at hcheck

end IExpr
end Sphere.Proofs.M721Work
