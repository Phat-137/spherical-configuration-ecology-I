import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low5_13

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
    lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow5 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow5_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] ((.split 3 824633720832 (.split 0 252887674388 (.split 1 450799767388 (.split 2 137438953472 (.leaf 9) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.split 1 401321744138 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10))) (.split 2 137438953472 (.leaf 9) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)))) (.split 1 450799767388 (.split 2 137438953472 (.split 3 687194767360 (.split 0 302365697638 (.leaf 11) (.leaf 11)) (.split 0 302365697638 (.leaf 11) (.leaf 11))) (.split 3 687194767360 (.split 0 302365697638 (.split 1 401321744138 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.split 0 302365697638 (.split 1 401321744138 (.leaf 12) (.leaf 12)) (.split 1 401321744138 (.leaf 12) (.leaf 12))))) (.split 2 137438953472 (.leaf 9) (.split 3 687194767360 (.leaf 10) (.leaf 10))))) (.split 0 252887674388 (.split 1 450799767388 (.leaf 8) (.leaf 8)) (.split 1 450799767388 (.split 2 137438953472 (.leaf 9) (.split 3 962072674304 (.split 0 302365697638 (.leaf 11) (.leaf 11)) (.leaf 10))) (.split 2 137438953472 (.leaf 9) (.leaf 9)))))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.split 0 203409651138 (.split 1 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15)))) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.split 1 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.leaf 15) (.leaf 15)))) (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))))) (.split 0 203409651138 (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.split 3 755914244096 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.split 1 401321744138 (.split 2 343597383680 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.leaf 13) (.leaf 13))))) (.split 3 687194767360 (.split 0 203409651138 (.split 1 401321744138 (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.leaf 13) (.leaf 13))) (.split 1 401321744138 (.split 2 481036337152 (.split 3 618475290624 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.split 0 203409651138 (.split 1 401321744138 (.split 2 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 401321744138 (.split 2 481036337152 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.split 0 203409651138 (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 0 203409651138 (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12)))) (.split 3 687194767360 (.split 0 203409651138 (.split 1 500277790638 (.split 2 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem mid_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 1 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.split 0 302365697638 (.split 1 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.leaf 12)) (.leaf 11)) (.split 0 302365697638 (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.leaf 12)) (.leaf 11))) (.split 3 687194767360 (.leaf 10) (.leaf 10))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 252887674388 (.split 1 450799767388 (.split 2 412316860416 (.split 3 962072674304 (.split 0 203409651138 (.leaf 11) (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10)) (.leaf 9)) (.split 2 412316860416 (.split 3 962072674304 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9))) (.split 1 450799767388 (.split 2 412316860416 (.split 3 962072674304 (.leaf 10) (.leaf 10)) (.leaf 9)) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem mid_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → lowDomain x → requiredSide (0 : LowRow) + (25 : ℝ) / 1000 < lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x := mid_8 ref

end Sphere.Proofs.M728Work.Cert.Low5_13
