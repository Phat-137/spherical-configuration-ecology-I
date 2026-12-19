import SphereWork.M342.Audit.NearStage
import SphereWork.M342.Audit.NewProviders

/-!
# M342 near checker soundness (unconditional in geometry)

Instantiates `chkOpt_sound_pos_near` with the near geometry providers
`pairGeomInv_near` and `initRel_near`, which reuse the canonical M337/M338/
M340 geometry lemmas with the lower deficit bound weakened to `1/100`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M342.Audit

open Sphere.Tasks
open Sphere.Work.M341
open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M341.Assembly

/-- Canonical-checker soundness on near feasible vectors (`1/100 ≤ d ≤ 1/20`)
inside `BoxHiGood` boxes, for positive round counts. -/
theorem chkOpt_sound_pos_near_providers
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    (B : Box) (t : Nat) (z : Fin 13 → ℝ) (ht : 1 ≤ t)
    (hPB : BoxHiGood B) (hnone : (chkOpt B t false).isNone = true)
    (hfeas : FeasibleNear z) (hins : CertRealInside B z) : False :=
  chkOpt_sound_pos_near hM337 hM338 hM339 hM340
    (pairGeomInv_near hM337 hM338 hM340) (initRel_near hM337 hM338)
    B t z ht hPB hnone hfeas hins

end Sphere.Work.M342.Audit
