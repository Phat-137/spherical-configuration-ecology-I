import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low8_3

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
    lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow8 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow8_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 137438953472 (.split 0 401321744138 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 401321744138 (.leaf 11) (.split 1 203409651138 (.split 2 343597383680 (.split 3 206158430208 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (.split 3 137438953472 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.split 0 401321744138 (.leaf 11) (.leaf 11)))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] ((.split 1 203409651138 (.split 2 343597383680 (.split 3 68719476736 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 68719476736 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨0, 68719476736⟩] ((.split 0 525016802263 (.split 1 178670639513 (.split 2 309237645312 (.leaf 17) (.split 3 34359738368 (.leaf 18) (.leaf 18))) (.split 2 309237645312 (.leaf 17) (.split 3 34359738368 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.split 2 309237645312 (.split 3 34359738368 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.leaf 21) (.split 3 51539607552 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.leaf 21) (.split 3 17179869184 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 326417514496 (.leaf 21) (.split 3 51539607552 (.leaf 22) (.leaf 22))))))) (.split 2 309237645312 (.split 3 34359738368 (.leaf 18) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 326417514496 (.leaf 21) (.leaf 21)) (.leaf 20)))))))) (by decide +kernel)
  exact h

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] ((.split 1 178670639513 (.split 2 309237645312 (.split 3 103079215104 (.leaf 18) (.leaf 18)) (.split 3 103079215104 (.leaf 18) (.leaf 18))) (.split 2 309237645312 (.leaf 17) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 309237645312⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 309237645312⟩, ⟨68719476736, 137438953472⟩] ((.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 292057776128 (.leaf 21) (.split 3 85899345920 (.leaf 22) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 292057776128 (.split 3 120259084288 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem leaf_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨309237645312, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨309237645312, 343597383680⟩, ⟨68719476736, 137438953472⟩] ((.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 326417514496 (.split 3 85899345920 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 326417514496 (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem mid_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (309237645312 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5 ref)

private theorem leaf_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] ((.split 2 309237645312 (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 292057776128 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 292057776128 (.split 3 120259084288 (.leaf 22) (.leaf 22)) (.split 3 120259084288 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 326417514496 (.split 3 85899345920 (.leaf 22) (.leaf 22)) (.split 3 85899345920 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 326417514496 (.leaf 21) (.split 3 120259084288 (.leaf 22) (.leaf 22))) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7 ref)

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)

private theorem mid_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (3 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] ((.split 1 178670639513 (.split 2 377957122048 (.split 3 34359738368 (.leaf 18) (.leaf 18)) (.split 3 34359738368 (.leaf 18) (.leaf 18))) (.split 2 377957122048 (.split 3 34359738368 (.leaf 18) (.leaf 18)) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem leaf_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 377957122048⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 377957122048⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 360777252864 (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 360777252864 (.leaf 21) (.split 3 17179869184 (.leaf 22) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 360777252864 (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 360777252864 (.split 3 51539607552 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem leaf_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨377957122048, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨377957122048, 412316860416⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 395136991232 (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 395136991232 (.split 3 17179869184 (.leaf 22) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 395136991232 (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 395136991232 (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem mid_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13 ref)

private theorem leaf_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] ((.split 2 377957122048 (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 360777252864 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 360777252864 (.split 3 51539607552 (.leaf 22) (.leaf 22)) (.split 3 51539607552 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 395136991232 (.split 3 17179869184 (.leaf 22) (.leaf 22)) (.split 3 17179869184 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 395136991232 (.leaf 21) (.split 3 51539607552 (.leaf 22) (.leaf 22))) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15 ref)

private theorem mid_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_16 ref)

private theorem leaf_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] ((.split 1 178670639513 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.leaf 16))) (by decide +kernel)
  exact h

private theorem leaf_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 377957122048⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 377957122048⟩, ⟨68719476736, 137438953472⟩] ((.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 360777252864 (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 360777252864 (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 360777252864 (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 360777252864 (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 120259084288 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))))) (by decide +kernel)
  exact h

private theorem leaf_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨377957122048, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨377957122048, 412316860416⟩, ⟨68719476736, 137438953472⟩] ((.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 395136991232 (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 395136991232 (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 85899345920 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 395136991232 (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 120259084288 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 395136991232 (.split 3 120259084288 (.leaf 22) (.leaf 22)) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem mid_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_19 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20 ref)

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] ((.split 2 377957122048 (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 360777252864 (.leaf 21) (.split 3 85899345920 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 360777252864 (.split 3 120259084288 (.leaf 22) (.leaf 22)) (.split 3 120259084288 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 395136991232 (.split 3 85899345920 (.leaf 22) (.leaf 22)) (.split 3 85899345920 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)

private theorem mid_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (3 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)

private theorem mid_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25 ref)

private theorem leaf_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] ((.split 2 343597383680 (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.split 2 309237645312 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 68719476736 (.split 0 525016802263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)))) (by decide +kernel)
  exact h

private theorem mid_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_27 ref)

private theorem mid_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28 ref)

private theorem leaf_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] ((.split 1 203409651138 (.split 2 343597383680 (.split 3 206158430208 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 206158430208 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.leaf 15) (.leaf 15)))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_31 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] ((.split 1 178670639513 (.split 2 309237645312 (.split 3 171798691840 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (by decide +kernel)
  exact h

private theorem leaf_32 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 309237645312⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 309237645312⟩, ⟨137438953472, 206158430208⟩] ((.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 292057776128 (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 292057776128 (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 188978561024 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))))) (by decide +kernel)
  exact h

private theorem leaf_33 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨309237645312, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨309237645312, 343597383680⟩, ⟨137438953472, 206158430208⟩] ((.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 326417514496 (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 154618822656 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 326417514496 (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 188978561024 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 326417514496 (.leaf 21) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem mid_34 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (2 : Fin 4) (309237645312 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_32 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33 ref)

private theorem leaf_35 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] ((.split 2 309237645312 (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 292057776128 (.leaf 21) (.split 3 154618822656 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 292057776128 (.split 3 188978561024 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)))) (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 326417514496 (.split 3 154618822656 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_36 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_35 ref)

private theorem mid_37 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 206158430208⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36 ref)

private theorem leaf_38 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨206158430208, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨206158430208, 274877906944⟩] ((.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 309237645312 (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 292057776128 (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 223338299392 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 292057776128 (.leaf 21) (.leaf 21)))) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18))) (.split 2 309237645312 (.split 3 240518168576 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.leaf 18)) (.split 3 240518168576 (.leaf 18) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_39 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 343597383680⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_38 ref)

private theorem leaf_40 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨343597383680, 412316860416⟩, ⟨137438953472, 274877906944⟩] ((.split 3 206158430208 (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 377957122048 (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 360777252864 (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 154618822656 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 360777252864 (.split 3 154618822656 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.leaf 18)) (.split 3 171798691840 (.leaf 18) (.leaf 18))) (.split 2 377957122048 (.split 3 171798691840 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.leaf 18)) (.split 3 171798691840 (.leaf 18) (.leaf 18))))) (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_41 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40 ref)

private theorem leaf_42 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem mid_43 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_41 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42 ref)

private theorem mid_44 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43 ref)

private theorem mid_45 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_29 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44 ref)

private theorem leaf_46 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] ((.split 1 203409651138 (.split 2 481036337152 (.split 3 68719476736 (.split 0 475538779013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_47 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 525016802263⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] ((.split 1 178670639513 (.split 2 446676598784 (.leaf 17) (.leaf 17)) (.leaf 16))) (by decide +kernel)
  exact h

private theorem leaf_48 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨412316860416, 446676598784⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨412316860416, 446676598784⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 429496729600 (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 429496729600 (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 429496729600 (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 429496729600 (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 51539607552 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))))) (by decide +kernel)
  exact h

private theorem leaf_49 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨446676598784, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨446676598784, 481036337152⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 463856467968 (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 463856467968 (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.split 1 172485886606 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.leaf 23))) (.split 3 17179869184 (.split 0 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 463856467968 (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 51539607552 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 463856467968 (.split 3 51539607552 (.leaf 22) (.leaf 22)) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem mid_50 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 178670639513⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_49 ref)

private theorem leaf_51 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨525016802263, 549755813888⟩, ⟨178670639513, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] ((.split 2 446676598784 (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 429496729600 (.leaf 21) (.split 3 17179869184 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 429496729600 (.split 3 51539607552 (.leaf 22) (.leaf 22)) (.split 3 51539607552 (.leaf 22) (.leaf 22))) (.leaf 20)))) (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.split 2 463856467968 (.split 3 17179869184 (.leaf 22) (.leaf 22)) (.split 3 17179869184 (.leaf 22) (.leaf 22))) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_52 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨525016802263, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (1 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_50 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_51 ref)

private theorem mid_53 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (0 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_47 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52 ref)

private theorem leaf_54 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨68719476736, 137438953472⟩] ((.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 446676598784 (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 429496729600 (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 85899345920 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 429496729600 (.split 3 85899345920 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.leaf 18)) (.split 3 103079215104 (.leaf 18) (.leaf 18))) (.split 2 446676598784 (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 103079215104 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_55 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 481036337152⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (3 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_53 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_54 ref)

private theorem leaf_56 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨481036337152, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨481036337152, 549755813888⟩, ⟨0, 137438953472⟩] ((.split 3 68719476736 (.split 0 525016802263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.split 2 515396075520 (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 166301133700 (.split 2 498216206336 (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 0 543571060981 (.split 1 160116380794 (.leaf 24) (.leaf 24)) (.split 1 160116380794 (.leaf 24) (.leaf 24))) (.split 0 543571060981 (.leaf 23) (.split 1 160116380794 (.leaf 24) (.leaf 24))))) (.split 2 498216206336 (.split 3 17179869184 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.leaf 18)) (.split 3 34359738368 (.leaf 18) (.leaf 18))) (.split 2 515396075520 (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20))) (.split 0 537386308075 (.leaf 19) (.leaf 19))) (.split 3 34359738368 (.split 0 537386308075 (.leaf 19) (.leaf 19)) (.leaf 18))))) (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_57 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_55 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_56 ref)

private theorem leaf_58 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨500277790638, 549755813888⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem mid_59 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_57 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_58 ref)

private theorem mid_60 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_46 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_59 ref)

private theorem leaf_61 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨137438953472, 274877906944⟩] ((.split 0 500277790638 (.split 1 203409651138 (.split 2 481036337152 (.split 3 206158430208 (.split 0 475538779013 (.leaf 15) (.leaf 15)) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 3 206158430208 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 481036337152 (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 206158430208 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.split 0 525016802263 (.leaf 15) (.leaf 15)))) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_62 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_60 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_61 ref)

private theorem mid_63 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_45 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_62 ref)

private theorem leaf_64 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] (.leaf 8) (by decide +kernel)
  exact h

private theorem mid_65 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_63 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_64 ref)

private theorem mid_66 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_65 ref)

private theorem leaf_67 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 412316860416 (.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12))) (.split 0 401321744138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 412316860416 (.split 0 401321744138 (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.split 0 401321744138 (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12))))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem leaf_68 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 412316860416 (.split 0 500277790638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.split 0 475538779013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.split 0 525016802263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 525016802263 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.split 0 525016802263 (.leaf 15) (.leaf 15)) (.leaf 14))) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (.split 3 412316860416 (.split 0 500277790638 (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12))) (.split 0 500277790638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.leaf 11)))) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_69 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_67 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_68 ref)

private theorem mid_70 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_66 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_69 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → lowDomain x → requiredSide (3 : LowRow) + (11 : ℝ) / 100 < lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x := mid_70 ref

end Sphere.Proofs.M728Work.Cert.Low8_3
