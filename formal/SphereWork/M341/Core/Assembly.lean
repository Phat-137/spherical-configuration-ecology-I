-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/Assembly.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereTasks.Part3
import Mathlib.Data.Fin.VecNotation
import SphereWork.M341.Core.Coverage

/-!
# M341 top-level composition

This module isolates the composition of the far-segment numerical certificate.
It defines the 13-coordinate real vector attached to a `bestLayers` pair and
reduces `verifiedM341` to three explicit, independently supplied obligations:

1. `CrudeInit`: from `M336`–`M340` and `d = 1 - h ∈ [1/20,1/4]`, the
   thirteen scaled coordinates satisfy the crude root-box bounds
   (`CrudeBounds (mkY Y Z h)`); this is the root-box initial-value interface.
2. `ChkSound FeasibleY`: semantic soundness of the executable checker
   `chkOpt` on rejected boxes (the checker-rule soundness interface).
3. `certs`/`hvalid`/`hcert`: a finite split-only certificate for each of the
   twenty root intervals `[n/100,(n+1)/100]`, `n = 5..24`, whose leaves all
   return `none` from `chkOpt` (the coverage/computation interface).
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Assembly

open Sphere.Tasks
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover

/-- The 13-coordinate real vector fed to the box checker, in the geometry
order `(d, g₁, f₁, W₁, b₁, c₁, a₁, g₂, f₂, W₂, b₂, c₂, a₂)`:
`d = 1 - h`, `g = 1 + d - U = 2 - h - aLen 0`,
`f = 1 + d - V = 2 - h - aLen 1`, `W = aLen 2`, `b = beta4 0`,
`c = beta4 1`, `a = beta4 2`. -/
def mkY (Y Z : Points 4) (h : ℝ) : Fin 13 → ℝ :=
  ![1 - h,
    2 - h - aLen Y 0, 2 - h - aLen Y 1, aLen Y 2, beta4 Y 0, beta4 Y 1, beta4 Y 2,
    2 - h - aLen Z 0, 2 - h - aLen Z 1, aLen Z 2, beta4 Z 0, beta4 Z 1, beta4 Z 2]

@[simp] lemma mkY_zero (Y Z : Points 4) (h : ℝ) : mkY Y Z h 0 = 1 - h := rfl

/-- Feasible real 13-vectors arising from a `bestLayers` pair of M336. -/
def FeasibleY (y : Fin 13 → ℝ) : Prop :=
  ∃ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    capped8 X ∧ bestHeight X h ∧ bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      y = mkY Y Z h

/-- Root-box initial-value contract: under `M336`–`M340` and
`1/20 ≤ 1-h ≤ 1/4`, the vector `mkY Y Z h` satisfies the crude bounds on
coordinates `1..12`.  This is the exact statement supplied by the root-box
initial-value interface. -/
def CrudeInit : Prop :=
  ∀ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    capped8 X → bestHeight X h → bestLayers X Y Z h → betaSum Y ≤ betaSum Z →
      1 / 20 ≤ 1 - h → 1 - h ≤ 1 / 4 → CrudeBounds (mkY Y Z h)

/-- Twenty-root certificate contract: a validity proof and a kernel-checkable
leaf-rejection proof for each root box `n = 5..24`. -/
def CertOK (certs : Fin 20 → CTree) : Prop :=
  (∀ i : Fin 20, CTreeValid (certs i)) ∧
    ∀ i : Fin 20, Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true

/-- Composition theorem: `M336`–`M340` together with the three explicit
interfaces (`CrudeInit`, `ChkSound FeasibleY`, `CertOK`) imply `M341`. -/
theorem verifiedM341_of_contract
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hcrude : CrudeInit)
    (hchk : ChkSound FeasibleY)
    (certs : Fin 20 → CTree) (hcert : CertOK certs) :
    M341 := by
  intro X h hcap hbh hd
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  let z : Fin 13 → ℝ := mkY Y Z h
  have hfeas : FeasibleY z :=
    ⟨X, h, Y, Z, hcap, hbh, hbest, hle, rfl⟩
  have hd0 : 1 / 20 ≤ z 0 := by simpa [z] using hd.1
  have hd1 : z 0 ≤ 1 / 4 := by simpa [z] using hd.2
  have hcr : CrudeBounds z :=
    hcrude X h Y Z hcap hbh hbest hle hd.1 hd.2
  exact rootExclusion_of_cert FeasibleY hchk certs hcert.1 hcert.2 z hfeas hd0 hd1 hcr

/-- Same composition with the checker soundness hypothesis supplied only on
the twenty root boxes' initial-coordinate region; the statement is identical
in shape to the fixed interface of M341. -/
theorem verifiedM341_of_chkSound_and_cert
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hcrude : CrudeInit)
    (hchk : ChkSound FeasibleY)
    (certs : Fin 20 → CTree) (hcert : CertOK certs) :
    M341 :=
  verifiedM341_of_contract hM336 hM337 hM338 hM339 hM340 hcrude hchk certs hcert

end Sphere.Work.M341.Far.Assembly
