import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low8_1

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
    lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow8 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow8_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] ((.split 1 252887674388 (.split 2 137438953472 (.split 3 137438953472 (.leaf 10) (.split 0 401321744138 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 68719476736 (.leaf 13) (.split 3 206158430208 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15)))) (.leaf 12)))) (.split 3 137438953472 (.split 0 401321744138 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 401321744138 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 206158430208 (.split 3 206158430208 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 3 206158430208 (.leaf 14) (.leaf 14))) (.leaf 12))))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨0, 137438953472⟩] ((.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.leaf 12) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] ((.split 1 203409651138 (.split 2 68719476736 (.split 3 206158430208 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 206158430208 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.leaf 16))))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨0, 68719476736⟩, ⟨137438953472, 274877906944⟩] ((.split 3 206158430208 (.leaf 14) (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 34359738368 (.leaf 17) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.split 2 34359738368 (.leaf 17) (.split 3 240518168576 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨68719476736, 137438953472⟩, ⟨137438953472, 274877906944⟩] ((.split 3 206158430208 (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 103079215104 (.leaf 17) (.split 3 171798691840 (.leaf 18) (.leaf 18))) (.split 2 103079215104 (.leaf 17) (.split 3 171798691840 (.leaf 18) (.leaf 18))))) (.split 0 525016802263 (.split 1 178670639513 (.split 2 103079215104 (.split 3 240518168576 (.leaf 18) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.split 2 103079215104 (.split 3 240518168576 (.leaf 18) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 103079215104 (.split 3 240518168576 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 85899345920 (.leaf 21) (.split 3 257698037760 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 120259084288 (.leaf 21) (.split 3 223338299392 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 120259084288 (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 120259084288 (.leaf 21) (.split 3 257698037760 (.leaf 22) (.leaf 22))))))) (.split 2 103079215104 (.split 3 240518168576 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 120259084288 (.leaf 21) (.leaf 21)) (.leaf 20))))))))) (by decide +kernel)
  exact h

private theorem mid_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] ((.split 2 68719476736 (.split 3 206158430208 (.leaf 14) (.leaf 14)) (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.split 2 103079215104 (.leaf 17) (.leaf 17)) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7 ref)

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)

private theorem leaf_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 68719476736 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.split 2 240518168576 (.leaf 17) (.leaf 17)) (.leaf 16))))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨0, 137438953472⟩] ((.split 3 68719476736 (.leaf 14) (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 171798691840 (.leaf 17) (.split 3 103079215104 (.leaf 18) (.leaf 18))) (.split 2 171798691840 (.leaf 17) (.split 3 103079215104 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem leaf_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨0, 137438953472⟩] ((.split 3 68719476736 (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 240518168576 (.leaf 17) (.split 3 34359738368 (.leaf 18) (.leaf 18))) (.split 2 240518168576 (.leaf 17) (.split 3 34359738368 (.leaf 18) (.leaf 18))))) (.split 0 525016802263 (.split 1 178670639513 (.split 2 240518168576 (.split 3 103079215104 (.leaf 18) (.leaf 18)) (.split 3 103079215104 (.leaf 18) (.leaf 18))) (.split 2 240518168576 (.leaf 17) (.split 3 103079215104 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 240518168576 (.split 3 103079215104 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 223338299392 (.leaf 21) (.split 3 120259084288 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.leaf 21) (.split 3 85899345920 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 257698037760 (.leaf 21) (.split 3 120259084288 (.leaf 22) (.leaf 22))))))) (.split 2 240518168576 (.split 3 103079215104 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 257698037760 (.leaf 21) (.leaf 21)) (.leaf 20))))))))) (by decide +kernel)
  exact h

private theorem mid_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12 ref)

private theorem leaf_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] ((.split 2 206158430208 (.split 3 68719476736 (.leaf 14) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.split 2 240518168576 (.leaf 17) (.leaf 17)) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14 ref)

private theorem mid_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15 ref)

private theorem leaf_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] ((.split 1 203409651138 (.split 2 206158430208 (.split 3 206158430208 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 206158430208 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 240518168576 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨137438953472, 206158430208⟩] ((.split 0 525016802263 (.split 1 178670639513 (.split 2 171798691840 (.split 3 171798691840 (.leaf 18) (.leaf 18)) (.split 3 171798691840 (.leaf 18) (.leaf 18))) (.split 2 171798691840 (.leaf 17) (.split 3 171798691840 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 171798691840 (.split 3 171798691840 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 154618822656 (.leaf 21) (.split 3 188978561024 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 188978561024 (.leaf 21) (.split 3 154618822656 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 188978561024 (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 188978561024 (.leaf 21) (.split 3 188978561024 (.leaf 22) (.leaf 22))))))) (.split 2 171798691840 (.split 3 171798691840 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 188978561024 (.leaf 21) (.leaf 21)) (.leaf 20)))))))) (by decide +kernel)
  exact h

private theorem leaf_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] ((.split 1 178670639513 (.split 2 171798691840 (.split 3 240518168576 (.leaf 18) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.split 2 171798691840 (.split 3 240518168576 (.leaf 18) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨137438953472, 171798691840⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨137438953472, 171798691840⟩, ⟨206158430208, 274877906944⟩] ((.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 154618822656 (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 154618822656 (.leaf 21) (.split 3 223338299392 (.leaf 22) (.leaf 22))))) (.split 0 537386308075 (.split 1 166301133700 (.split 2 154618822656 (.split 3 257698037760 (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 154618822656 (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 154618822656 (.split 3 257698037760 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem leaf_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨171798691840, 206158430208⟩, ⟨206158430208, 240518168576⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨171798691840, 206158430208⟩, ⟨206158430208, 240518168576⟩] ((.split 0 537386308075 (.split 1 166301133700 (.split 2 188978561024 (.split 3 223338299392 (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 531201555169 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)) (.split 1 166301133700 (.split 2 188978561024 (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 188978561024 (.split 3 223338299392 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))))))) (by decide +kernel)
  exact h

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨171798691840, 206158430208⟩, ⟨240518168576, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨171798691840, 206158430208⟩, ⟨240518168576, 274877906944⟩] ((.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 188978561024 (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 188978561024 (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))))))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨171798691840, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (240518168576 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (171798691840 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)

private theorem leaf_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] ((.split 2 171798691840 (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 154618822656 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 154618822656 (.split 3 257698037760 (.leaf 22) (.leaf 22)) (.split 3 257698037760 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 188978561024 (.split 3 223338299392 (.leaf 22) (.leaf 22)) (.split 3 223338299392 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 188978561024 (.leaf 21) (.split 3 257698037760 (.leaf 22) (.leaf 22))) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25 ref)

private theorem mid_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_19 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26 ref)

private theorem mid_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27 ref)

private theorem leaf_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] ((.split 1 178670639513 (.split 2 240518168576 (.split 3 171798691840 (.leaf 18) (.leaf 18)) (.split 3 171798691840 (.leaf 18) (.leaf 18))) (.split 2 240518168576 (.split 3 171798691840 (.leaf 18) (.leaf 18)) (.split 3 171798691840 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 240518168576⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 240518168576⟩, ⟨137438953472, 206158430208⟩] ((.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 223338299392 (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 223338299392 (.leaf 21) (.split 3 154618822656 (.leaf 22) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 223338299392 (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 223338299392 (.split 3 188978561024 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem leaf_31 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨240518168576, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨240518168576, 274877906944⟩, ⟨137438953472, 206158430208⟩] ((.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 257698037760 (.split 3 154618822656 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 257698037760 (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem mid_32 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (2 : Fin 4) (240518168576 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31 ref)

private theorem leaf_33 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] ((.split 2 240518168576 (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 223338299392 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 223338299392 (.split 3 188978561024 (.leaf 22) (.leaf 22)) (.split 3 188978561024 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 257698037760 (.split 3 154618822656 (.leaf 22) (.leaf 22)) (.split 3 154618822656 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 257698037760 (.leaf 21) (.split 3 188978561024 (.leaf 22) (.leaf 22))) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_34 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_32 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33 ref)

private theorem mid_35 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34 ref)

private theorem leaf_36 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] ((.split 1 178670639513 (.split 2 240518168576 (.split 3 240518168576 (.leaf 18) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.split 2 240518168576 (.leaf 17) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem leaf_37 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 240518168576⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 240518168576⟩, ⟨206158430208, 274877906944⟩] ((.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 223338299392 (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 223338299392 (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 223338299392 (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 223338299392 (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 257698037760 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))))) (by decide +kernel)
  exact h

private theorem leaf_38 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨240518168576, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨240518168576, 274877906944⟩, ⟨206158430208, 274877906944⟩] ((.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 257698037760 (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 223338299392 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 257698037760 (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 257698037760 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 257698037760 (.leaf 21) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem mid_39 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (240518168576 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_37 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_38 ref)

private theorem leaf_40 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] ((.split 2 240518168576 (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 223338299392 (.leaf 21) (.split 3 223338299392 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 223338299392 (.split 3 257698037760 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)))) (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 257698037760 (.split 3 223338299392 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_41 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40 ref)

private theorem mid_42 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_36 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_41 ref)

private theorem mid_43 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_42 ref)

private theorem mid_44 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43 ref)

private theorem leaf_45 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] ((.split 2 206158430208 (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.split 2 171798691840 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)))) (by decide +kernel)
  exact h

private theorem mid_46 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_45 ref)

private theorem mid_47 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46 ref)

private theorem mid_48 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_16 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47 ref)

private theorem mid_49 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_48 ref)

private theorem leaf_50 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] (.leaf 8) (by decide +kernel)
  exact h

private theorem mid_51 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_49 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50 ref)

private theorem mid_52 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → lowDomain x → requiredSide (3 : LowRow) + (11 : ℝ) / 100 < lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x := mid_52 ref

end Sphere.Proofs.M728Work.Cert.Low8_1
