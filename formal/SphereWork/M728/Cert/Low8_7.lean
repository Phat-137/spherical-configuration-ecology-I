import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low8_7

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
    lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow8 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow8_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 274877906944⟩] ((.split 0 252887674388 (.split 1 252887674388 (.leaf 8) (.split 2 687194767360 (.split 3 137438953472 (.leaf 10) (.leaf 10)) (.leaf 9))) (.split 1 252887674388 (.leaf 8) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] ((.split 2 687194767360 (.split 3 412316860416 (.split 0 203409651138 (.split 1 203409651138 (.split 2 618475290624 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.split 0 203409651138 (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 481036337152 (.split 0 228148662763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 228148662763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.split 2 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))))))) (.split 3 412316860416 (.split 0 203409651138 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.split 1 203409651138 (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14)))))))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] ((.split 2 687194767360 (.split 3 412316860416 (.split 0 203409651138 (.split 1 302365697638 (.leaf 12) (.leaf 12)) (.leaf 11)) (.split 0 203409651138 (.split 1 302365697638 (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 302365697638 (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.split 1 302365697638 (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 302365697638 (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))))) (by decide +kernel)
  exact h

private theorem mid_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] ((.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 302365697638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 302365697638 (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 412316860416 (.split 0 302365697638 (.leaf 11) (.leaf 11)) (.split 0 302365697638 (.split 1 203409651138 (.split 2 755914244096 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 755914244096 (.leaf 13) (.leaf 13))) (.split 1 203409651138 (.leaf 12) (.leaf 12))))) (.split 2 687194767360 (.split 3 412316860416 (.leaf 10) (.leaf 10)) (.split 3 412316860416 (.leaf 10) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem mid_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)

private theorem mid_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_5 ref)

private theorem leaf_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 252887674388 (.split 1 252887674388 (.leaf 8) (.leaf 8)) (.split 1 252887674388 (.leaf 8) (.leaf 8))) (.split 0 252887674388 (.split 1 252887674388 (.split 2 962072674304 (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.split 1 203409651138 (.split 2 893353197568 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 2 893353197568 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 893353197568 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 893353197568 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14)))))) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 1030792151040 (.leaf 13) (.leaf 13)) (.leaf 12))))) (.split 2 962072674304 (.split 3 412316860416 (.leaf 10) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 412316860416 (.leaf 10) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.split 1 252887674388 (.split 2 962072674304 (.split 3 412316860416 (.leaf 10) (.split 0 302365697638 (.split 1 203409651138 (.split 2 893353197568 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.split 3 412316860416 (.leaf 10) (.leaf 10))) (.split 2 962072674304 (.leaf 9) (.leaf 9)))))) (by decide +kernel)
  exact h

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7 ref)

private theorem leaf_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 252887674388 (.split 1 450799767388 (.split 2 687194767360 (.split 3 137438953472 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.leaf 10) (.leaf 10))) (.split 2 687194767360 (.split 3 137438953472 (.split 0 203409651138 (.split 1 500277790638 (.split 2 618475290624 (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 618475290624 (.split 3 68719476736 (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.leaf 16)) (.split 1 525016802263 (.leaf 16) (.split 2 584115552256 (.split 3 34359738368 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 178670639513 (.leaf 15) (.split 1 525016802263 (.leaf 16) (.leaf 16)))) (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.split 1 525016802263 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 1 500277790638 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.split 1 500277790638 (.split 2 618475290624 (.leaf 13) (.leaf 13)) (.split 2 618475290624 (.split 3 206158430208 (.leaf 14) (.leaf 14)) (.leaf 13))) (.leaf 11))) (.split 3 137438953472 (.split 0 203409651138 (.split 1 500277790638 (.leaf 12) (.split 2 755914244096 (.split 3 68719476736 (.leaf 14) (.leaf 14)) (.split 3 68719476736 (.leaf 14) (.leaf 14)))) (.leaf 11)) (.split 0 203409651138 (.split 1 500277790638 (.leaf 12) (.leaf 12)) (.leaf 11))))) (.leaf 7)) (.split 0 252887674388 (.split 1 450799767388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 203409651138 (.split 1 401321744138 (.leaf 12) (.leaf 12)) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11)))) (.split 2 687194767360 (.split 3 412316860416 (.split 0 203409651138 (.split 1 500277790638 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)))) (.leaf 7)))) (by decide +kernel)
  exact h

private theorem leaf_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 252887674388 (.split 1 450799767388 (.leaf 8) (.split 2 962072674304 (.split 3 137438953472 (.split 0 203409651138 (.split 1 500277790638 (.leaf 12) (.split 2 893353197568 (.split 3 68719476736 (.leaf 14) (.leaf 14)) (.leaf 13))) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.split 0 203409651138 (.split 1 500277790638 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (.leaf 7)) (.split 0 252887674388 (.split 1 450799767388 (.split 2 962072674304 (.split 3 412316860416 (.leaf 10) (.leaf 10)) (.split 3 412316860416 (.leaf 10) (.leaf 10))) (.split 2 962072674304 (.leaf 9) (.leaf 9))) (.leaf 7)))) (by decide +kernel)
  exact h

private theorem mid_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_10 ref)

private theorem mid_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_11 ref)

private theorem leaf_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 450799767388 (.split 1 252887674388 (.split 2 687194767360 (.split 3 137438953472 (.leaf 10) (.split 0 401321744138 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.leaf 10) (.leaf 10))) (.leaf 8)) (.split 1 252887674388 (.split 2 687194767360 (.split 3 137438953472 (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 618475290624 (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.leaf 15)))) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 618475290624 (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 206158430208 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 137438953472 (.split 0 500277790638 (.leaf 11) (.split 1 203409651138 (.split 2 755914244096 (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12))) (.split 0 500277790638 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))))) (.leaf 8))) (.split 0 450799767388 (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.split 0 401321744138 (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.split 3 412316860416 (.leaf 10) (.leaf 10))) (.leaf 8)) (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.leaf 8))))) (by decide +kernel)
  exact h

private theorem leaf_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 450799767388 (.split 1 252887674388 (.leaf 8) (.leaf 8)) (.split 1 252887674388 (.split 2 962072674304 (.split 3 137438953472 (.split 0 500277790638 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.split 0 450799767388 (.split 1 252887674388 (.split 2 962072674304 (.split 3 412316860416 (.leaf 10) (.leaf 10)) (.leaf 9)) (.leaf 8)) (.leaf 7)))) (by decide +kernel)
  exact h

private theorem mid_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14 ref)

private theorem leaf_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] (.leaf 4) (by decide +kernel)
  exact h

private theorem mid_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16 ref)

private theorem mid_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17 ref)

private theorem leaf_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 824633720832⟩] ((.split 1 252887674388 (.split 2 687194767360 (.split 3 687194767360 (.split 0 203409651138 (.split 1 203409651138 (.split 2 618475290624 (.leaf 13) (.leaf 13)) (.split 2 618475290624 (.split 3 618475290624 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 618475290624 (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 618475290624 (.split 0 228148662763 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))))) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.split 1 203409651138 (.split 2 755914244096 (.leaf 13) (.leaf 13)) (.split 2 755914244096 (.leaf 13) (.leaf 13)))) (.leaf 10))) (.split 2 687194767360 (.split 3 687194767360 (.split 0 203409651138 (.split 1 302365697638 (.split 2 618475290624 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.split 1 302365697638 (.split 2 618475290624 (.split 3 618475290624 (.split 0 228148662763 (.leaf 15) (.split 1 277626686013 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 618475290624 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.split 1 302365697638 (.split 2 755914244096 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem leaf_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 824633720832⟩] ((.split 1 252887674388 (.split 2 687194767360 (.split 3 687194767360 (.split 0 302365697638 (.split 1 203409651138 (.split 2 618475290624 (.split 3 618475290624 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 2 618475290624 (.split 3 618475290624 (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 2 618475290624 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 3 687194767360 (.split 0 302365697638 (.split 1 203409651138 (.leaf 12) (.split 2 755914244096 (.leaf 13) (.leaf 13))) (.leaf 11)) (.leaf 10))) (.split 2 687194767360 (.split 3 687194767360 (.split 0 302365697638 (.split 1 302365697638 (.split 2 618475290624 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.split 3 687194767360 (.leaf 10) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem mid_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_19 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20 ref)

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 252887674388 (.leaf 7) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 824633720832⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem leaf_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨824633720832, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] ((.split 3 824633720832 (.split 0 252887674388 (.split 1 252887674388 (.split 2 962072674304 (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.split 2 962072674304 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9))) (.split 1 252887674388 (.split 2 962072674304 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9)) (.split 2 962072674304 (.leaf 9) (.leaf 9)))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem mid_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_24 ref)

private theorem leaf_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] ((.split 2 824633720832 (.split 3 824633720832 (.split 0 252887674388 (.split 1 450799767388 (.split 2 687194767360 (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 3 687194767360 (.leaf 10) (.leaf 10))) (.split 2 687194767360 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9))) (.split 1 450799767388 (.split 2 687194767360 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.leaf 6)) (.split 3 824633720832 (.split 0 252887674388 (.split 1 450799767388 (.split 2 962072674304 (.leaf 9) (.leaf 9)) (.leaf 8)) (.leaf 7)) (.leaf 6)))) (by decide +kernel)
  exact h

private theorem mid_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26 ref)

private theorem leaf_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] ((.split 1 351843720888 (.split 2 824633720832 (.split 3 824633720832 (.split 0 450799767388 (.split 1 252887674388 (.split 2 687194767360 (.split 3 687194767360 (.split 0 401321744138 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.leaf 10)) (.split 3 687194767360 (.leaf 10) (.leaf 10))) (.split 2 687194767360 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9))) (.split 1 252887674388 (.split 2 687194767360 (.split 3 687194767360 (.leaf 10) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.leaf 6)) (.split 3 824633720832 (.leaf 6) (.leaf 6))) (.leaf 4))) (by decide +kernel)
  exact h

private theorem mid_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (0 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_28 ref)

private theorem mid_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (549755813888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_29 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → lowDomain x → requiredSide (3 : LowRow) + (11 : ℝ) / 100 < lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x := mid_30 ref

end Sphere.Proofs.M728Work.Cert.Low8_7
