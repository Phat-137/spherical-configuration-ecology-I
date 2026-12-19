import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low5_8

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
    lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow5 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow5_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] (.leaf 4) (by decide +kernel)
  exact h

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → lowDomain x → requiredSide (0 : LowRow) + (25 : ℝ) / 1000 < lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x := leaf_0 ref

end Sphere.Proofs.M728Work.Cert.Low5_8
