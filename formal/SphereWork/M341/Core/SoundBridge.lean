-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/SoundBridge.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.Coverage
import SphereWork.M341.Core.Compose

/-!
# M341: bridge from stage soundness lemmas to checker soundness

Instantiates the pure Option-composition theorem of `Compose.lean` with the
real box membership `CertRealInside` of `Coverage.lean`.  Stage lemmas are
parametrised by the canonical `chkOpt` parameters `(d, H, L2)`.
-/

namespace Sphere.Work.M341.Far.Cover

open Sphere.Work.M341.Far.Cert

/-- Guarded checker soundness on a class `P` of boxes. -/
def ChkSoundOn (P : Box → Prop) (feasible : (Fin 13 → ℝ) → Prop) : Prop :=
  ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
    P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False

/-- Guarded `ChkSoundOn` from initialized relation membership and canonical
stage lemmas restricted to `P`-boxes. -/
theorem chkSoundOn_of_stage
    (P : Box → Prop)
    (feasible : (Fin 13 → ℝ) → Prop) (Rel : Box → (Fin 13 → ℝ) → Prop)
    (hPinit : ∀ B : Box, P B → P (initL B))
    (hinit : ∀ (v : Box) (z : Fin 13 → ℝ),
      P v → feasible z → CertRealInside v z → Rel (initL v) z)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = some b' →
      P b' ∧ Rel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      P b → feasible z → Rel b z → chkFinal d H b = none → False) :
    ChkSoundOn P feasible := by
  intro B t z hPB hnone hfeas hins
  exact chkOpt_sound_of_stage_on P feasible CertRealInside Rel
    hPinit hinit hstepNone hstepSome hfinalNone B t z hPB hnone hfeas hins

/-- Unguarded `ChkSound feasible` from canonical stage lemmas. -/
theorem chkSound_of_stage
    (feasible : (Fin 13 → ℝ) → Prop) (Rel : Box → (Fin 13 → ℝ) → Prop)
    (hinit : ∀ (v : Box) (z : Fin 13 → ℝ),
      feasible z → CertRealInside v z → Rel (initL v) z)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      feasible z → Rel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      feasible z → Rel b z → chkRound d H L2 b = some b' → Rel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      feasible z → Rel b z → chkFinal d H b = none → False) :
    ChkSound feasible := by
  intro B t z hnone hfeas hins
  exact chkOpt_sound_of_stage_on (fun _ => True) feasible CertRealInside Rel
    (fun _ _ => trivial)
    (fun v z _ hf hi => hinit v z hf hi)
    (fun d H L2 b z hd hH hL2 _ hf hr hs => hstepNone d H L2 b z hd hH hL2 hf hr hs)
    (fun d H L2 b b' z hd hH hL2 _ hf hr hs =>
      ⟨trivial, hstepSome d H L2 b b' z hd hH hL2 hf hr hs⟩)
    (fun d H b z hd hH _ hf hr hs => hfinalNone d H b z hd hH hf hr hs)
    B t z trivial hnone hfeas hins

end Sphere.Work.M341.Far.Cover
