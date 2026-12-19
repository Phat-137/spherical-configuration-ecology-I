import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low17_2

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (12 : LowRow) + (35 : ℝ) / 100 <
    lowBase (12 : LowRow) x + sixResidueSum (12 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow17 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow17_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 68719476736 (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.split 3 584115552256 (.leaf 18) (.leaf 18))))) (.split 0 426060755763 (.split 1 178670639513 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.split 3 652835028992 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18)))))) (.split 3 618475290624 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.split 3 584115552256 (.leaf 18) (.leaf 18))))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17))))))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.split 3 584115552256 (.leaf 18) (.leaf 18))) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 652835028992 (.leaf 18) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.leaf 16)))) (.split 3 618475290624 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 652835028992 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)

private theorem mid_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_3 ref)

private theorem leaf_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.split 2 68719476736 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 721554505728 (.split 0 413691249950 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 738734374912 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.split 0 419876002856 (.leaf 23) (.split 1 197224898231 (.leaf 24) (.leaf 24)))) (.leaf 21))))) (.split 3 721554505728 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (.split 1 178670639513 (.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.leaf 21) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.leaf 22)) (.leaf 21))))) (.split 3 721554505728 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))))) (by decide +kernel)
  exact h

private theorem leaf_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 790273982464 (.split 0 413691249950 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 773094113280 (.split 0 419876002856 (.leaf 23) (.split 1 197224898231 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.split 1 197224898231 (.leaf 24) (.leaf 24)))) (.split 3 773094113280 (.leaf 22) (.leaf 22))))) (.split 0 413691249950 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 807453851648 (.split 0 419876002856 (.leaf 23) (.split 1 197224898231 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.split 1 197224898231 (.leaf 24) (.leaf 24)))) (.split 3 807453851648 (.leaf 22) (.leaf 22)))))) (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))))))) (by decide +kernel)
  exact h

private theorem leaf_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 790273982464 (.split 0 438430261575 (.split 1 191040145325 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 2 17179869184 (.split 3 773094113280 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.split 0 432245508669 (.split 2 8589934592 (.split 3 781684047872 (.leaf 26) (.split 1 200317274684 (.leaf 27) (.leaf 27))) (.leaf 25)) (.leaf 24)))) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 773094113280 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21)))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 807453851648 (.split 1 197224898231 (.split 0 432245508669 (.leaf 24) (.leaf 24)) (.split 0 432245508669 (.split 2 8589934592 (.split 3 798863917056 (.split 1 200317274684 (.leaf 27) (.leaf 27)) (.split 1 200317274684 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 2 8589934592 (.leaf 25) (.leaf 25)))) (.split 1 197224898231 (.leaf 23) (.split 0 432245508669 (.split 2 8589934592 (.split 3 816043786240 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 2 8589934592 (.leaf 25) (.leaf 25))))) (.split 3 807453851648 (.leaf 22) (.leaf 22)))) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 807453851648 (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21))))) (.split 3 790273982464 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))))))) (by decide +kernel)
  exact h

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8 ref)

private theorem mid_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.split 3 790273982464 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)

private theorem leaf_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 413691249950 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.split 0 419876002856 (.leaf 23) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.leaf 20)))) (.split 3 721554505728 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.split 0 432245508669 (.leaf 23) (.leaf 23))) (.split 3 704374636544 (.leaf 22) (.leaf 22))) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 704374636544 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 738734374912 (.split 0 432245508669 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24))) (.split 0 432245508669 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.split 3 738734374912 (.leaf 22) (.split 0 432245508669 (.leaf 23) (.leaf 23)))) (.split 2 17179869184 (.split 3 738734374912 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 215779156950 (.split 2 17179869184 (.split 3 738734374912 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 3 738734374912 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.split 2 51539607552 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem mid_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14 ref)

private theorem leaf_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 426060755763⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.split 0 419876002856 (.leaf 23) (.split 1 209594404044 (.leaf 24) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.leaf 20)))) (.split 3 790273982464 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19)))) (.split 2 34359738368 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem leaf_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] ((.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.split 0 432245508669 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.split 2 8589934592 (.split 3 764504178688 (.leaf 26) (.split 0 435337885122 (.leaf 27) (.leaf 27))) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.split 1 209594404044 (.split 2 8589934592 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 1 209594404044 (.split 2 8589934592 (.split 3 781684047872 (.split 0 435337885122 (.leaf 27) (.leaf 27)) (.split 0 435337885122 (.leaf 27) (.leaf 27))) (.leaf 25)) (.leaf 24)))) (.split 3 773094113280 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.split 0 444615014481 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 0 444615014481 (.split 1 209594404044 (.split 2 8589934592 (.split 3 781684047872 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.split 3 773094113280 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.leaf 23) (.leaf 23)))) (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem leaf_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 34359738368⟩, ⟨790273982464, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 34359738368⟩, ⟨790273982464, 824633720832⟩] ((.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.split 0 432245508669 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.split 2 8589934592 (.split 3 798863917056 (.split 0 435337885122 (.leaf 27) (.leaf 27)) (.leaf 26)) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.split 2 17179869184 (.split 3 807453851648 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21))) (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.split 0 444615014481 (.split 1 209594404044 (.split 2 8589934592 (.split 3 798863917056 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24))) (.split 0 444615014481 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.split 1 209594404044 (.leaf 24) (.leaf 24)))) (.split 3 807453851648 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem mid_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 34359738368⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (790273982464 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18 ref)

private theorem leaf_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨34359738368, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨34359738368, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 3 790273982464 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.split 2 51539607552 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 228148662763⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20 ref)

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨228148662763, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨426060755763, 450799767388⟩, ⟨228148662763, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 2 34359738368 (.split 3 790273982464 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.split 1 240518168575 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 790273982464 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)

private theorem mid_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)

private theorem leaf_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18)))) (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 721554505728 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 228148662763 (.split 2 103079215104 (.split 3 790273982464 (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 790273982464 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.split 2 103079215104 (.split 3 790273982464 (.leaf 18) (.leaf 18)) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26 ref)

private theorem mid_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27 ref)

private theorem mid_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28 ref)

private theorem mid_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_4 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_29 ref)

private theorem leaf_31 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.split 2 240518168576 (.leaf 17) (.split 3 584115552256 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 240518168576 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.split 1 228148662763 (.split 2 240518168576 (.leaf 17) (.leaf 17)) (.split 2 240518168576 (.leaf 17) (.leaf 17))) (.split 1 228148662763 (.split 2 240518168576 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_32 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.split 1 228148662763 (.split 2 171798691840 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.split 1 228148662763 (.split 2 240518168576 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem mid_33 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_32 ref)

private theorem leaf_34 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 171798691840 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.split 2 240518168576 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.split 2 240518168576 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem leaf_35 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.split 2 171798691840 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.split 2 171798691840 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 228148662763 (.split 2 171798691840 (.split 3 721554505728 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 171798691840 (.split 3 790273982464 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 790273982464 (.leaf 18) (.leaf 18))) (.leaf 16)))) (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.split 2 240518168576 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.split 3 721554505728 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 240518168576 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem mid_36 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_34 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_35 ref)

private theorem mid_37 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_33 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36 ref)

private theorem mid_38 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_30 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37 ref)

private theorem leaf_39 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 2 137438953472 (.split 3 687194767360 (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)) (.leaf 11)) (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.leaf 12)) (.split 1 302365697638 (.split 2 68719476736 (.split 3 755914244096 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 687194767360 (.split 0 401321744138 (.split 1 302365697638 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)) (.leaf 11)) (.split 0 401321744138 (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.leaf 12)) (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))))) (by decide +kernel)
  exact h

private theorem mid_40 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_38 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_39 ref)

private theorem leaf_41 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 0 500277790638 (.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 652835028992 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17))))) (.split 3 618475290624 (.leaf 14) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17))) (.leaf 15)))) (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_42 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 721554505728 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 790273982464 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 790273982464 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem leaf_43 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 721554505728 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 721554505728 (.leaf 18) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 790273982464 (.split 0 463169273200 (.split 1 215779156950 (.split 2 17179869184 (.split 3 773094113280 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 463169273200 (.split 1 215779156950 (.split 2 17179869184 (.split 3 807453851648 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 790273982464 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.leaf 16)) (.leaf 15))) (.split 3 755914244096 (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 721554505728 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 790273982464 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 790273982464 (.leaf 18) (.leaf 18))) (.leaf 16)) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_44 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_43 ref)

private theorem leaf_45 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem mid_46 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_45 ref)

private theorem mid_47 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_41 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46 ref)

private theorem leaf_48 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.leaf 15)))) (.leaf 12)) (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 755914244096 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14))) (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_49 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48 ref)

private theorem leaf_50 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] (.leaf 8) (by decide +kernel)
  exact h

private theorem mid_51 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_49 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50 ref)

private theorem mid_52 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_40 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51 ref)

private theorem leaf_53 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 1 203409651138 (.leaf 12) (.split 2 68719476736 (.leaf 13) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_54 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 841813590016 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 841813590016 (.split 1 197224898231 (.leaf 23) (.split 0 432245508669 (.leaf 24) (.leaf 24))) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 841813590016 (.split 0 444615014481 (.split 1 197224898231 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.leaf 21)))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.split 2 17179869184 (.split 3 876173328384 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)))))) (.split 0 426060755763 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 927712935936 (.split 0 438430261575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 3 927712935936 (.leaf 18) (.leaf 18)))))) (.split 3 893353197568 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 103079215104 (.split 3 858993459200 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.leaf 14)))) (by decide +kernel)
  exact h

private theorem leaf_55 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨401321744138, 450799767388⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 413691249950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.split 1 215779156950 (.split 2 17179869184 (.split 3 841813590016 (.split 0 432245508669 (.leaf 23) (.split 1 209594404044 (.leaf 24) (.leaf 24))) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.split 2 17179869184 (.split 3 841813590016 (.split 0 444615014481 (.split 1 209594404044 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 0 444615014481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 2 17179869184 (.split 3 841813590016 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 0 438430261575 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.split 0 438430261575 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.leaf 18))) (.split 2 34359738368 (.split 3 858993459200 (.split 0 438430261575 (.split 1 240518168575 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 3 858993459200 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19)))))) (.split 0 426060755763 (.split 1 228148662763 (.split 2 34359738368 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 34359738368 (.split 3 927712935936 (.split 0 438430261575 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.leaf 18)) (.leaf 17)) (.split 2 34359738368 (.split 3 927712935936 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17))))) (.split 3 893353197568 (.split 0 426060755763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 103079215104 (.split 3 858993459200 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 103079215104 (.split 3 858993459200 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_56 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_54 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_55 ref)

private theorem mid_57 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_53 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_56 ref)

private theorem leaf_58 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] ((.split 0 401321744138 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.split 2 68719476736 (.split 3 1030792151040 (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem mid_59 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (962072674304 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_57 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_58 ref)

private theorem leaf_60 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 3 962072674304 (.split 0 401321744138 (.split 1 203409651138 (.leaf 12) (.split 2 206158430208 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 206158430208 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13)))) (.leaf 10))) (by decide +kernel)
  exact h

private theorem mid_61 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_59 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_60 ref)

private theorem leaf_62 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 2 137438953472 (.split 3 962072674304 (.split 0 401321744138 (.split 1 302365697638 (.split 2 68719476736 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 302365697638 (.split 2 68719476736 (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 893353197568 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12))) (.split 0 401321744138 (.leaf 11) (.leaf 11))) (.split 3 962072674304 (.split 0 401321744138 (.split 1 302365697638 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_63 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_61 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_62 ref)

private theorem leaf_64 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 893353197568 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 858993459200 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 858993459200 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.split 2 34359738368 (.split 3 927712935936 (.split 0 463169273200 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 893353197568 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14))) (.split 2 68719476736 (.split 3 893353197568 (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 858993459200 (.split 0 463169273200 (.split 1 215779156950 (.split 2 17179869184 (.split 3 841813590016 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20))) (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 858993459200 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19)))) (.leaf 16)) (.leaf 15)) (.split 0 475538779013 (.split 1 228148662763 (.split 2 34359738368 (.split 3 927712935936 (.split 0 463169273200 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 3 927712935936 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18))) (.leaf 16)) (.leaf 15))) (.split 3 893353197568 (.split 0 475538779013 (.split 1 228148662763 (.split 2 103079215104 (.split 3 858993459200 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14))))) (by decide +kernel)
  exact h

private theorem leaf_65 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 893353197568 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 893353197568 (.leaf 14) (.leaf 14))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem mid_66 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 962072674304⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_64 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_65 ref)

private theorem leaf_67 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨962072674304, 1099511627776⟩] ((.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.split 2 68719476736 (.split 3 1030792151040 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.leaf 12) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_68 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (962072674304 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_66 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_67 ref)

private theorem leaf_69 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 3 962072674304 (.split 0 500277790638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 893353197568 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.leaf 10))) (by decide +kernel)
  exact h

private theorem mid_70 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_68 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_69 ref)

private theorem leaf_71 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] (.leaf 8) (by decide +kernel)
  exact h

private theorem mid_72 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_70 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_71 ref)

private theorem mid_73 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_63 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_72 ref)

private theorem mid_74 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_73 ref)

private theorem leaf_75 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 343597383680 (.split 3 618475290624 (.split 0 376582732513 (.split 1 228148662763 (.split 2 309237645312 (.split 3 584115552256 (.leaf 18) (.leaf 18)) (.split 3 584115552256 (.leaf 18) (.leaf 18))) (.leaf 16)) (.leaf 15)) (.split 0 376582732513 (.split 1 228148662763 (.split 2 309237645312 (.leaf 17) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.split 2 309237645312 (.leaf 17) (.leaf 17))) (.split 1 228148662763 (.split 2 309237645312 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)))) (.split 3 618475290624 (.leaf 14) (.split 0 376582732513 (.split 1 228148662763 (.split 2 377957122048 (.split 3 652835028992 (.leaf 18) (.leaf 18)) (.split 3 652835028992 (.leaf 18) (.leaf 18))) (.leaf 16)) (.leaf 15))))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.leaf 14) (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_76 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 755914244096 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13)) (.split 2 343597383680 (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 755914244096 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14)))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 755914244096 (.split 0 426060755763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.leaf 13)) (.split 2 343597383680 (.split 3 755914244096 (.split 0 426060755763 (.split 1 228148662763 (.split 2 309237645312 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem mid_77 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_75 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_76 ref)

private theorem leaf_78 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 401321744138 (.split 1 203409651138 (.split 2 481036337152 (.split 3 618475290624 (.split 0 376582732513 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.leaf 10))) (by decide +kernel)
  exact h

private theorem mid_79 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_77 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_78 ref)

private theorem leaf_80 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.leaf 10) (.split 0 401321744138 (.split 1 302365697638 (.split 2 343597383680 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.split 3 687194767360 (.leaf 10) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_81 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_79 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_80 ref)

private theorem leaf_82 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.leaf 11))) (.split 3 687194767360 (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_83 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_81 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_82 ref)

private theorem leaf_84 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] (.leaf 6) (by decide +kernel)
  exact h

private theorem mid_85 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_83 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_84 ref)

private theorem mid_86 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_74 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_85 ref)

private theorem leaf_87 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] ((.split 2 274877906944 (.split 3 824633720832 (.leaf 6) (.leaf 6)) (.leaf 5))) (by decide +kernel)
  exact h

private theorem mid_88 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_86 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_87 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → lowDomain x → requiredSide (12 : LowRow) + (35 : ℝ) / 100 < lowBase (12 : LowRow) x + sixResidueSum (12 : LowRow) x := mid_88 ref

end Sphere.Proofs.M728Work.Cert.Low17_2
