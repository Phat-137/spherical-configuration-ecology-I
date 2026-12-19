import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low8_6

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
    lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow8 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow8_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.leaf 17) (.leaf 17))))) (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 68719476736 (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 584115552256 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.leaf 17)) (.split 2 34359738368 (.split 3 584115552256 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 584115552256 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨549755813888, 584115552256⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 566935683072 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 566935683072 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 566935683072 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 566935683072 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨584115552256, 618475290624⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 601295421440 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 601295421440 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 601295421440 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 601295421440 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem mid_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)

private theorem leaf_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.leaf 18) (.leaf 18))) (by decide +kernel)
  exact h

private theorem mid_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_4 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5 ref)

private theorem leaf_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] ((.split 2 34359738368 (.split 3 584115552256 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 584115552256 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7 ref)

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)

private theorem leaf_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 652835028992 (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 635655159808 (.split 0 419876002856 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 635655159808 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.split 0 419876002856 (.leaf 23) (.leaf 23)))) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 670014898176 (.split 0 419876002856 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 3 670014898176 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.leaf 17)) (.split 2 34359738368 (.split 3 652835028992 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.leaf 21) (.leaf 21))))) (.split 3 652835028992 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨618475290624, 652835028992⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨618475290624, 652835028992⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 635655159808 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 635655159808 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 635655159808 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 635655159808 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem leaf_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨652835028992, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨652835028992, 687194767360⟩] ((.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 670014898176 (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 670014898176 (.split 0 432245508669 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 670014898176 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 670014898176 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem mid_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 34359738368⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (652835028992 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12 ref)

private theorem leaf_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨34359738368, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 3 652835028992 (.leaf 18) (.leaf 18))) (by decide +kernel)
  exact h

private theorem mid_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14 ref)

private theorem leaf_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 2 34359738368 (.split 3 652835028992 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.split 2 17179869184 (.split 3 670014898176 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.split 2 17179869184 (.split 3 670014898176 (.leaf 22) (.leaf 22)) (.leaf 21))))) (.split 3 652835028992 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem mid_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16 ref)

private theorem mid_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17 ref)

private theorem mid_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18 ref)

private theorem leaf_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem mid_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20 ref)

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.split 3 584115552256 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 652835028992 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.split 2 34359738368 (.leaf 17) (.leaf 17))))) (.split 3 618475290624 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)

private theorem leaf_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17))))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 68719476736 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem leaf_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 721554505728 (.split 0 413691249950 (.leaf 19) (.split 1 166301133700 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 721554505728 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.leaf 21) (.leaf 21))))) (.split 3 721554505728 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.leaf 19)))))) (by decide +kernel)
  exact h

private theorem leaf_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 704374636544 (.split 0 432245508669 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.leaf 23) (.leaf 23))) (.split 3 704374636544 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22))) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 704374636544 (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 704374636544 (.split 0 444615014481 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.leaf 23) (.leaf 23)))) (.leaf 20))) (.split 0 438430261575 (.split 1 166301133700 (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.split 3 738734374912 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 3 738734374912 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 721554505728 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem leaf_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.split 0 432245508669 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 704374636544 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 3 704374636544 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.split 3 738734374912 (.split 0 432245508669 (.leaf 23) (.split 1 184855392419 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 184855392419 (.leaf 24) (.leaf 24)) (.split 1 184855392419 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.split 2 17179869184 (.split 3 738734374912 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.split 2 17179869184 (.split 3 738734374912 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 1 184855392419 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21)) (.split 2 17179869184 (.split 3 738734374912 (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.split 1 197224898231 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.split 1 197224898231 (.leaf 24) (.leaf 24)))) (.split 3 738734374912 (.leaf 22) (.leaf 22)))))) (.split 3 721554505728 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_27 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_28 ref)

private theorem mid_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_29 ref)

private theorem leaf_31 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 178670639513 (.split 2 34359738368 (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 790273982464 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21))))) (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.split 0 413691249950 (.leaf 19) (.leaf 19)))))) (by decide +kernel)
  exact h

private theorem leaf_32 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 178670639513⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 2 34359738368 (.split 3 790273982464 (.split 0 438430261575 (.split 1 166301133700 (.leaf 20) (.leaf 20)) (.split 1 166301133700 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.leaf 19) (.split 1 166301133700 (.leaf 20) (.leaf 20)))) (.split 3 790273982464 (.leaf 18) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem leaf_33 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨178670639513, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 2 34359738368 (.split 3 790273982464 (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.split 3 773094113280 (.split 0 432245508669 (.split 1 184855392419 (.leaf 24) (.leaf 24)) (.split 1 184855392419 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.leaf 23) (.split 1 184855392419 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.split 2 17179869184 (.split 3 773094113280 (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.split 0 432245508669 (.leaf 24) (.leaf 24))) (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.split 0 432245508669 (.leaf 24) (.leaf 24)))) (.leaf 21))) (.split 1 191040145325 (.split 2 17179869184 (.split 3 773094113280 (.split 0 444615014481 (.split 1 184855392419 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 0 444615014481 (.split 1 184855392419 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21)) (.split 2 17179869184 (.split 3 773094113280 (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.split 2 8589934592 (.leaf 25) (.leaf 25))) (.split 1 197224898231 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.split 1 197224898231 (.leaf 24) (.leaf 24)))) (.leaf 21)))) (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.split 3 807453851648 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 807453851648 (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 807453851648 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21))))) (.split 3 790273982464 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem mid_34 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_32 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33 ref)

private theorem mid_35 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34 ref)

private theorem mid_36 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_30 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35 ref)

private theorem leaf_37 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17)))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_38 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_37 ref)

private theorem leaf_39 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.leaf 20)))) (.split 3 721554505728 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.leaf 19)))) (.split 2 34359738368 (.leaf 17) (.leaf 17))) (.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.split 0 444615014481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20)))) (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem leaf_40 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 790273982464 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20)))) (.split 3 790273982464 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.split 3 790273982464 (.leaf 18) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_41 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_39 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40 ref)

private theorem leaf_42 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 103079215104 (.split 3 790273982464 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_43 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_41 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42 ref)

private theorem mid_44 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_38 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43 ref)

private theorem mid_45 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44 ref)

private theorem mid_46 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_45 ref)

private theorem leaf_47 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 0 401321744138 (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 206158430208 (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15)))) (.split 2 206158430208 (.split 3 618475290624 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 618475290624 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_48 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 0 401321744138 (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15))))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem mid_49 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_47 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48 ref)

private theorem mid_50 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_49 ref)

private theorem leaf_51 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 2 137438953472 (.split 3 687194767360 (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 302365697638 (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12))) (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.split 2 68719476736 (.leaf 13) (.leaf 13))) (.split 1 302365697638 (.split 2 68719476736 (.split 3 755914244096 (.split 0 426060755763 (.split 1 277626686013 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 277626686013 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 755914244096 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.leaf 15) (.leaf 15)))) (.leaf 12)))) (.split 3 687194767360 (.split 0 401321744138 (.split 1 302365697638 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.leaf 12)) (.leaf 11)) (.split 0 401321744138 (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12)) (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))))) (by decide +kernel)
  exact h

private theorem mid_52 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_50 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_51 ref)

private theorem leaf_53 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] ((.split 0 475538779013 (.split 1 178670639513 (.split 2 34359738368 (.split 3 584115552256 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.leaf 17)) (.split 2 34359738368 (.split 3 584115552256 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 584115552256 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17))))) (by decide +kernel)
  exact h

private theorem leaf_54 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 0 475538779013 (.split 1 178670639513 (.split 2 34359738368 (.split 3 652835028992 (.split 0 463169273200 (.split 1 166301133700 (.split 2 17179869184 (.split 3 635655159808 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 635655159808 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 166301133700 (.split 2 17179869184 (.split 3 670014898176 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 670014898176 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.leaf 19))) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 652835028992 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.leaf 21) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 652835028992 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_55 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_53 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_54 ref)

private theorem leaf_56 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17))) (.leaf 15)))) (by decide +kernel)
  exact h

private theorem mid_57 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_55 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_56 ref)

private theorem leaf_58 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_59 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_57 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_58 ref)

private theorem leaf_60 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 525016802263 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.leaf 15)))) (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem mid_61 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_59 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_60 ref)

private theorem leaf_62 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 0 475538779013 (.split 1 178670639513 (.split 2 34359738368 (.split 3 721554505728 (.split 0 463169273200 (.split 1 166301133700 (.split 2 17179869184 (.split 3 704374636544 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 704374636544 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.leaf 23) (.leaf 23)))) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 166301133700 (.split 2 17179869184 (.split 3 738734374912 (.split 0 456984520294 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 456984520294 (.leaf 23) (.leaf 23))) (.split 3 738734374912 (.leaf 22) (.leaf 22))) (.leaf 20)) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 721554505728 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 463169273200 (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.split 2 17179869184 (.split 3 738734374912 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 721554505728 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem leaf_63 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 0 475538779013 (.split 1 178670639513 (.split 2 34359738368 (.split 3 790273982464 (.split 0 463169273200 (.split 1 166301133700 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 790273982464 (.split 0 463169273200 (.split 1 191040145325 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 773094113280 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.leaf 19)) (.split 0 463169273200 (.split 1 191040145325 (.split 2 17179869184 (.leaf 21) (.leaf 21)) (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21))) (.leaf 19))) (.split 3 790273982464 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17))))) (by decide +kernel)
  exact h

private theorem mid_64 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_62 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_63 ref)

private theorem leaf_65 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17))) (.leaf 15)) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (by decide +kernel)
  exact h

private theorem mid_66 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_64 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_65 ref)

private theorem leaf_67 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 721554505728 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19)))) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.split 0 463169273200 (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 790273982464 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19)))) (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 755914244096 (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_68 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_66 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_67 ref)

private theorem leaf_69 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 755914244096 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 68719476736 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem mid_70 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_68 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_69 ref)

private theorem mid_71 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_61 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_70 ref)

private theorem leaf_72 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 755914244096 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_73 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_71 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_72 ref)

private theorem leaf_74 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 2 137438953472 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9))) (by decide +kernel)
  exact h

private theorem mid_75 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_73 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_74 ref)

private theorem mid_76 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_75 ref)

private theorem leaf_77 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 1 203409651138 (.split 2 68719476736 (.leaf 13) (.leaf 13)) (.split 2 68719476736 (.split 3 893353197568 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_78 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 841813590016 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18))))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 927712935936 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17))))) (.split 3 893353197568 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 858993459200 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem leaf_79 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 841813590016 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.split 3 858993459200 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 893353197568 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_80 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_78 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_79 ref)

private theorem mid_81 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_77 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_80 ref)

private theorem leaf_82 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] ((.split 0 401321744138 (.leaf 11) (.split 1 203409651138 (.split 2 68719476736 (.split 3 1030792151040 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 68719476736 (.split 3 1030792151040 (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem mid_83 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (962072674304 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_81 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_82 ref)

private theorem leaf_84 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 3 962072674304 (.split 0 401321744138 (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.split 2 206158430208 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13)) (.split 2 206158430208 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 893353197568 (.leaf 14) (.leaf 14))))) (.split 0 401321744138 (.leaf 11) (.leaf 11)))) (by decide +kernel)
  exact h

private theorem mid_85 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_83 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_84 ref)

private theorem leaf_86 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 2 137438953472 (.split 3 962072674304 (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 302365697638 (.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12))) (.split 0 401321744138 (.leaf 11) (.leaf 11))) (.split 3 962072674304 (.split 0 401321744138 (.split 1 302365697638 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_87 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_85 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_86 ref)

private theorem leaf_88 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 0 500277790638 (.split 1 203409651138 (.split 2 68719476736 (.split 3 893353197568 (.split 0 475538779013 (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.split 2 34359738368 (.split 3 858993459200 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 858993459200 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 893353197568 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 68719476736 (.split 3 893353197568 (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 858993459200 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 927712935936 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 3 893353197568 (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))))) (.split 1 203409651138 (.split 2 68719476736 (.split 3 893353197568 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 893353197568 (.leaf 14) (.leaf 14))) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_89 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] ((.split 0 500277790638 (.split 1 203409651138 (.split 2 68719476736 (.split 3 1030792151040 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 68719476736 (.split 3 1030792151040 (.split 0 475538779013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 68719476736 (.split 3 1030792151040 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_90 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (962072674304 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_88 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_89 ref)

private theorem leaf_91 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 3 962072674304 (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 893353197568 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 206158430208 (.split 3 893353197568 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 500277790638 (.leaf 11) (.leaf 11)))) (by decide +kernel)
  exact h

private theorem mid_92 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_90 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_91 ref)

private theorem leaf_93 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] (.leaf 8) (by decide +kernel)
  exact h

private theorem mid_94 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_92 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_93 ref)

private theorem mid_95 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_87 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_94 ref)

private theorem mid_96 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_76 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_95 ref)

private theorem leaf_97 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 343597383680 (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14))))) (.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 755914244096 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 343597383680 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 755914244096 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))))))) (by decide +kernel)
  exact h

private theorem leaf_98 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 401321744138 (.split 1 203409651138 (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 0 401321744138 (.split 1 203409651138 (.leaf 12) (.split 2 481036337152 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.leaf 12) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_99 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_97 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_98 ref)

private theorem leaf_100 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.split 0 401321744138 (.split 1 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.split 0 401321744138 (.split 1 302365697638 (.split 2 343597383680 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.split 3 687194767360 (.leaf 10) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_101 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_99 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_100 ref)

private theorem leaf_102 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12)))) (.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.leaf 11)) (.split 0 500277790638 (.leaf 11) (.leaf 11)))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_103 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_101 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_102 ref)

private theorem leaf_104 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 450799767388 (.split 1 252887674388 (.split 2 412316860416 (.split 3 962072674304 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.split 2 412316860416 (.split 3 962072674304 (.leaf 10) (.leaf 10)) (.leaf 9))) (.split 1 252887674388 (.split 2 412316860416 (.split 3 962072674304 (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem mid_105 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_103 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_104 ref)

private theorem mid_106 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_96 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_105 ref)

private theorem leaf_107 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] ((.split 2 274877906944 (.split 3 824633720832 (.leaf 6) (.leaf 6)) (.split 3 824633720832 (.leaf 6) (.leaf 6)))) (by decide +kernel)
  exact h

private theorem mid_108 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_106 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_107 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → lowDomain x → requiredSide (3 : LowRow) + (11 : ℝ) / 100 < lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x := mid_108 ref

end Sphere.Proofs.M728Work.Cert.Low8_6
