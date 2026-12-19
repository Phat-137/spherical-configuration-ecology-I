import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low5_12

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
    lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow5 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow5_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 252887674388 (.split 1 252887674388 (.split 2 412316860416 (.split 3 962072674304 (.split 0 203409651138 (.split 1 203409651138 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.split 3 893353197568 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 3 962072674304 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10))) (.split 2 412316860416 (.split 3 962072674304 (.split 0 203409651138 (.split 1 302365697638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 302365697638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.leaf 13)))) (.leaf 10)) (.leaf 9))) (.split 1 252887674388 (.split 2 412316860416 (.split 3 962072674304 (.split 0 302365697638 (.split 1 203409651138 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.leaf 10)) (.leaf 9)) (.split 2 412316860416 (.split 3 962072674304 (.split 0 302365697638 (.split 1 302365697638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.leaf 9))))) (by decide +kernel)
  exact h

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → lowDomain x → requiredSide (0 : LowRow) + (25 : ℝ) / 1000 < lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x := leaf_0 ref

end Sphere.Proofs.M728Work.Cert.Low5_12
