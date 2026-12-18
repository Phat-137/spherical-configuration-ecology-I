import SphereWork.M342.Canon.StageTop

/-!
# M342 near-domain interface definitions for canonical M341 checker reuse

These definitions are audit helpers: they restate the canonical M341
predicates with the upper bound `d ≤ 1/4` only (`BoxHiGood`) and the near
deficit range `[1/100, 1/20]` (`FeasibleNear`).
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M342.Audit

open Sphere.Tasks
open Sphere.Work.M341
open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M341.Assembly

/-- Box predicate retaining only the upper bound `d ≤ 1/4` used by the
canonical stage proof (the lower bound `5/100` of `BoxFarGood` is dropped). -/
def BoxHiGood (B : Cert.Box) : Prop :=
  B.d.r ≤ (Cert.D0 * 25 + 99) / 100

/-- Near-segment feasible vectors `1/100 ≤ d ≤ 1/20`. -/
def FeasibleNear (z : Fin 13 → ℝ) : Prop :=
  Assembly.FeasibleY z ∧ 1 / 100 ≤ z 0 ∧ z 0 ≤ 1 / 20

/-- Near-domain pair geometry provider: the canonical `PairGeomInv` consequence
of M337/M338/M340, stated with the near deficit range instead of the far
`1/20 ≤ 1-h` range. -/
def PairGeomInvNear (hM337 : M337) (hM338 : M338) (hM340 : M340) : Prop :=
  ∀ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    bestLayers X Y Z h → betaSum Y ≤ betaSum Z →
    1 / 100 ≤ 1 - h → 1 - h ≤ 1 / 20 →
    Sphere.Work.M341.ChkSound.PairGeomInv (1 - h) h
      (aLen Y 0) (aLen Y 1) (aLen Y 2)
      (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2)
      (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)

/-- Near-domain initialization provider: canonical `BoxRel` after `initL` on
near feasible vectors inside `BoxHiGood` boxes. -/
def InitRelNear (hM337 : M337) (hM338 : M338) : Prop :=
  ∀ (v : Cert.Box) (z : Fin 13 → ℝ),
    BoxHiGood v → FeasibleNear z → CertRealInside v z →
      Sphere.Work.M341.Init.BoxRel (Sphere.Work.M341.Cert.initL v) z

end Sphere.Work.M342.Audit
