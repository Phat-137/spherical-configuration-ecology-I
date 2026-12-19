import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low5_2

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
    lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow5 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow5_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 412316860416⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 343597383680 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 343597383680 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 68719476736 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 412316860416⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 343597383680 (.split 0 426060755763 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 178670639513 (.split 2 34359738368 (.split 3 309237645312 (.leaf 18) (.leaf 18)) (.split 3 309237645312 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.split 3 377957122048 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 377957122048 (.leaf 18) (.leaf 18)) (.split 3 377957122048 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 377957122048 (.leaf 18) (.leaf 18)) (.split 3 377957122048 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 377957122048 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 3 377957122048 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19))))))) (.split 3 343597383680 (.split 0 426060755763 (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 178670639513 (.split 2 103079215104 (.split 3 309237645312 (.leaf 18) (.leaf 18)) (.split 3 309237645312 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.split 2 103079215104 (.split 3 377957122048 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 178670639513 (.split 2 103079215104 (.split 3 377957122048 (.leaf 18) (.leaf 18)) (.split 3 377957122048 (.leaf 18) (.leaf 18))) (.split 2 103079215104 (.split 3 377957122048 (.leaf 18) (.leaf 18)) (.split 3 377957122048 (.leaf 18) (.leaf 18))))))) (.split 2 68719476736 (.split 3 343597383680 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.leaf 14))))) (by decide +kernel)
  exact h

private theorem mid_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 481036337152 (.split 0 376582732513 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.split 2 34359738368 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 376582732513 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.split 2 34359738368 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))))) (.split 3 481036337152 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 68719476736 (.split 3 481036337152 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 481036337152 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 463856467968 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 463856467968 (.split 0 419876002856 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.split 3 446676598784 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨412316860416, 481036337152⟩] ((.split 3 446676598784 (.split 0 438430261575 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 429496729600 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 429496729600 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))) (.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 463856467968 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 463856467968 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.leaf 21) (.leaf 21))) (.split 1 166301133700 (.split 2 17179869184 (.split 3 463856467968 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 463856467968 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.split 3 463856467968 (.leaf 22) (.leaf 22)) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨412316860416, 481036337152⟩] ((.split 3 446676598784 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.split 1 166301133700 (.split 2 51539607552 (.split 3 463856467968 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 463856467968 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)

private theorem leaf_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] ((.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 446676598784 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8 ref)

private theorem mid_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 515396075520 (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 498216206336 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 498216206336 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.leaf 21) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 532575944704 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 532575944704 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.leaf 21) (.leaf 21))))) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 515396075520 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20)))) (.split 3 515396075520 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨481036337152, 515396075520⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨481036337152, 515396075520⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 498216206336 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 498216206336 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.split 3 498216206336 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 166301133700 (.split 2 17179869184 (.split 3 498216206336 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 498216206336 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.split 3 498216206336 (.leaf 22) (.leaf 22)) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem leaf_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨515396075520, 549755813888⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 532575944704 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 532575944704 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 166301133700 (.split 2 17179869184 (.split 3 532575944704 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 532575944704 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 17179869184 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem mid_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (515396075520 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13 ref)

private theorem leaf_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨481036337152, 549755813888⟩] ((.split 3 515396075520 (.leaf 18) (.leaf 18))) (by decide +kernel)
  exact h

private theorem mid_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15 ref)

private theorem leaf_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] ((.split 2 34359738368 (.split 3 515396075520 (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 1 191040145325 (.split 2 17179869184 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)))) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_16 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17 ref)

private theorem mid_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18 ref)

private theorem mid_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19 ref)

private theorem leaf_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.split 0 426060755763 (.split 1 178670639513 (.split 2 103079215104 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.split 2 103079215104 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 103079215104 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.split 2 103079215104 (.leaf 17) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_20 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_21 ref)

private theorem leaf_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] ((.split 2 68719476736 (.split 3 481036337152 (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 481036337152 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_22 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_23 ref)

private theorem mid_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)

private theorem mid_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25 ref)

private theorem leaf_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 401321744138 (.split 1 203409651138 (.split 2 206158430208 (.split 3 343597383680 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 343597383680 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 343597383680 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 171798691840 (.split 3 309237645312 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 343597383680 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 206158430208 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.split 0 401321744138 (.split 1 203409651138 (.split 2 206158430208 (.split 3 481036337152 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.split 3 481036337152 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 481036337152 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.split 3 481036337152 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))))))) (by decide +kernel)
  exact h

private theorem mid_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_27 ref)

private theorem leaf_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] ((.split 2 137438953472 (.split 3 412316860416 (.leaf 10) (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.split 3 412316860416 (.leaf 10) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → lowDomain x → requiredSide (0 : LowRow) + (25 : ℝ) / 1000 < lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x := mid_30 ref

end Sphere.Proofs.M728Work.Cert.Low5_2
