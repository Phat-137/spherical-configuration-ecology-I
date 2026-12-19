import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low8_0

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (3 : LowRow) + (11 : ℝ) / 100 <
    lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow8 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow8_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] ((.split 0 252887674388 (.split 1 252887674388 (.leaf 8) (.leaf 8)) (.split 1 252887674388 (.split 2 137438953472 (.split 3 137438953472 (.leaf 10) (.leaf 10)) (.split 3 137438953472 (.leaf 10) (.split 0 302365697638 (.leaf 11) (.leaf 11)))) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] ((.split 0 252887674388 (.split 1 252887674388 (.split 2 137438953472 (.leaf 9) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.leaf 11) (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.split 2 206158430208 (.leaf 13) (.leaf 13)))))) (.split 2 137438953472 (.leaf 9) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.split 1 252887674388 (.split 2 137438953472 (.split 3 412316860416 (.split 0 302365697638 (.leaf 11) (.split 1 203409651138 (.split 2 68719476736 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 0 302365697638 (.leaf 11) (.split 1 203409651138 (.split 2 68719476736 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 68719476736 (.leaf 13) (.split 3 481036337152 (.leaf 14) (.leaf 14)))))) (.split 3 412316860416 (.split 0 302365697638 (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 206158430208 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.leaf 12))) (.split 0 302365697638 (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15))))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))))))) (.split 2 137438953472 (.split 3 412316860416 (.leaf 10) (.split 0 302365697638 (.leaf 11) (.leaf 11))) (.split 3 412316860416 (.split 0 302365697638 (.leaf 11) (.leaf 11)) (.split 0 302365697638 (.split 1 302365697638 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11))))))) (by decide +kernel)
  exact h

private theorem mid_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 0 252887674388 (.split 1 252887674388 (.split 2 412316860416 (.split 3 137438953472 (.leaf 10) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.leaf 10) (.leaf 10))) (.split 2 412316860416 (.split 3 137438953472 (.leaf 10) (.split 0 203409651138 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.leaf 10) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.split 1 252887674388 (.split 2 412316860416 (.split 3 137438953472 (.leaf 10) (.split 0 302365697638 (.leaf 11) (.leaf 11))) (.split 3 137438953472 (.leaf 10) (.leaf 10))) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem leaf_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] ((.split 0 203409651138 (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15))))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14)))))) (by decide +kernel)
  exact h

private theorem leaf_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.leaf 17)))) (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18))))))) (.split 2 343597383680 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18))))))))) (by decide +kernel)
  exact h

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.split 3 481036337152 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 481036337152 (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.split 3 446676598784 (.leaf 18) (.leaf 18))))) (.split 0 228148662763 (.split 1 178670639513 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (.split 1 178670639513 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.leaf 19) (.leaf 19))))))))) (by decide +kernel)
  exact h

private theorem leaf_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.split 3 481036337152 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.split 1 228148662763 (.split 2 309237645312 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 309237645312 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 3 481036337152 (.split 0 228148662763 (.split 1 228148662763 (.split 2 377957122048 (.leaf 17) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 377957122048 (.leaf 17) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 228148662763 (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.leaf 19))))) (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 215779156950 (.leaf 20) (.split 2 395136991232 (.leaf 21) (.leaf 21))) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 240518168575 (.leaf 20) (.leaf 20)) (.leaf 19))))))))) (by decide +kernel)
  exact h

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7 ref)

private theorem mid_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)

private theorem mid_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9 ref)

private theorem leaf_11 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] ((.split 0 203409651138 (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15))))) (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 343597383680 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15)))) (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_12 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))))) (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.split 2 515396075520 (.leaf 17) (.leaf 17)))))) (.split 2 481036337152 (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))))) (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)))))))) (by decide +kernel)
  exact h

private theorem leaf_13 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 2 481036337152 (.split 3 481036337152 (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.split 2 446676598784 (.leaf 17) (.split 3 446676598784 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 446676598784 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.split 3 446676598784 (.leaf 18) (.leaf 18))))) (.split 0 228148662763 (.split 1 178670639513 (.split 2 446676598784 (.leaf 17) (.leaf 17)) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 191040145325 (.leaf 20) (.leaf 20)))))) (.split 1 178670639513 (.split 2 446676598784 (.leaf 17) (.leaf 17)) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 191040145325 (.leaf 20) (.leaf 20)) (.leaf 19))))))) (.split 3 481036337152 (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 228148662763 (.split 1 178670639513 (.leaf 16) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 178670639513 (.leaf 16) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17))))))) (by decide +kernel)
  exact h

private theorem leaf_14 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.split 0 228148662763 (.split 1 228148662763 (.split 2 446676598784 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 228148662763 (.split 2 446676598784 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.split 3 446676598784 (.leaf 18) (.leaf 18))) (.leaf 16))) (.split 0 228148662763 (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.split 2 429496729600 (.leaf 21) (.leaf 21))))) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.split 1 215779156950 (.leaf 20) (.leaf 20)) (.split 1 215779156950 (.leaf 20) (.split 2 463856467968 (.leaf 21) (.leaf 21)))))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 240518168575 (.leaf 20) (.leaf 20)))) (.split 3 515396075520 (.leaf 18) (.split 0 215779156950 (.leaf 19) (.split 1 240518168575 (.leaf 20) (.leaf 20)))))) (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.split 0 240518168575 (.leaf 19) (.leaf 19)) (.split 0 240518168575 (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.split 3 532575944704 (.leaf 22) (.leaf 22))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.split 3 532575944704 (.leaf 22) (.leaf 22)))) (.split 1 215779156950 (.leaf 20) (.leaf 20)))) (.split 3 515396075520 (.split 0 240518168575 (.leaf 19) (.leaf 19)) (.split 0 240518168575 (.split 1 215779156950 (.split 2 463856467968 (.leaf 21) (.leaf 21)) (.split 2 463856467968 (.split 3 532575944704 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 215779156950 (.leaf 20) (.leaf 20))))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 240518168575 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.split 1 240518168575 (.leaf 20) (.leaf 20)) (.leaf 19)))))))) (by decide +kernel)
  exact h

private theorem leaf_15 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.split 0 228148662763 (.split 1 228148662763 (.split 2 515396075520 (.split 3 446676598784 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 228148662763 (.split 2 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 0 228148662763 (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.leaf 19) (.leaf 19))) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.split 0 240518168575 (.leaf 19) (.leaf 19))) (.split 3 515396075520 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem mid_16 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15 ref)

private theorem mid_17 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_16 ref)

private theorem mid_18 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17 ref)

private theorem mid_19 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18 ref)

private theorem mid_20 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19 ref)

private theorem leaf_21 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 203409651138 (.split 1 302365697638 (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15)))) (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.leaf 14)))) (.split 1 302365697638 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.split 1 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.split 1 277626686013 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.leaf 16))))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.leaf 15))))) (.split 1 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.split 1 277626686013 (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 277626686013 (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.leaf 16))))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15)))))))) (by decide +kernel)
  exact h

private theorem leaf_22 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 203409651138 (.split 1 302365697638 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 1 302365697638 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.split 1 277626686013 (.leaf 16) (.leaf 16)))) (.split 3 481036337152 (.leaf 14) (.split 0 178670639513 (.leaf 15) (.split 1 277626686013 (.leaf 16) (.leaf 16))))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14)))) (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.split 0 228148662763 (.split 1 277626686013 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.leaf 16)) (.split 1 277626686013 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.leaf 16)))) (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.split 1 277626686013 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 1 277626686013 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14))))))) (by decide +kernel)
  exact h

private theorem mid_23 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_21 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22 ref)

private theorem mid_24 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_20 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23 ref)

private theorem leaf_25 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 302365697638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15)))) (.leaf 12)) (.split 1 203409651138 (.split 2 343597383680 (.split 3 343597383680 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.leaf 12))) (.split 0 302365697638 (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 481036337152 (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 343597383680 (.split 3 481036337152 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 481036337152 (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 277626686013 (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.split 0 265257180200 (.leaf 19) (.leaf 19)))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 377957122048 (.leaf 17) (.leaf 17))))))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.split 0 327104709263 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))) (.split 3 481036337152 (.leaf 14) (.split 0 327104709263 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)))))))) (by decide +kernel)
  exact h

private theorem leaf_26 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] ((.split 0 302365697638 (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15))) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.leaf 12)) (.split 1 203409651138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_27 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 0 302365697638 (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (.split 1 178670639513 (.leaf 16) (.split 2 446676598784 (.leaf 17) (.leaf 17))))) (.split 3 481036337152 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.split 2 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15)))) (.split 2 481036337152 (.split 3 481036337152 (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 277626686013 (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.split 0 265257180200 (.leaf 19) (.leaf 19))) (.split 3 515396075520 (.leaf 18) (.split 0 265257180200 (.leaf 19) (.leaf 19)))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18)))) (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.leaf 16)))) (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.split 3 515396075520 (.leaf 18) (.leaf 18))) (.split 2 515396075520 (.split 3 515396075520 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.split 0 327104709263 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.leaf 14)))))) (by decide +kernel)
  exact h

private theorem mid_28 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_27 ref)

private theorem mid_29 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28 ref)

private theorem leaf_30 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 2 412316860416 (.split 3 412316860416 (.leaf 10) (.split 0 302365697638 (.split 1 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15))) (.split 3 481036337152 (.leaf 14) (.split 0 277626686013 (.split 1 277626686013 (.split 2 377957122048 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)))) (.leaf 12)) (.leaf 11))) (.split 3 412316860416 (.leaf 10) (.split 0 302365697638 (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.leaf 14) (.leaf 14)) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem mid_31 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_29 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30 ref)

private theorem mid_32 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_31 ref)

private theorem mid_33 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_32 ref)

private theorem mid_34 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_33 ref)

private theorem leaf_35 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 252887674388 (.split 1 450799767388 (.split 2 137438953472 (.leaf 9) (.split 3 137438953472 (.leaf 10) (.leaf 10))) (.split 2 137438953472 (.leaf 9) (.split 3 137438953472 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.split 1 450799767388 (.leaf 8) (.leaf 8))) (.split 0 252887674388 (.split 1 450799767388 (.split 2 137438953472 (.leaf 9) (.split 3 412316860416 (.leaf 10) (.leaf 10))) (.split 2 137438953472 (.leaf 9) (.split 3 412316860416 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)))) (.split 1 450799767388 (.split 2 137438953472 (.leaf 9) (.leaf 9)) (.leaf 8))))) (by decide +kernel)
  exact h

private theorem leaf_36 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 2 412316860416 (.split 3 137438953472 (.split 0 203409651138 (.split 1 401321744138 (.leaf 12) (.leaf 12)) (.leaf 11)) (.split 0 203409651138 (.split 1 401321744138 (.leaf 12) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.leaf 11))) (.split 3 137438953472 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.split 0 203409651138 (.split 1 401321744138 (.leaf 12) (.leaf 12)) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem leaf_37 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] ((.split 1 500277790638 (.split 2 343597383680 (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15)))) (.split 2 343597383680 (.split 3 68719476736 (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.leaf 16)) (.split 1 525016802263 (.leaf 16) (.leaf 16))) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.split 3 34359738368 (.leaf 18) (.leaf 18)) (.split 3 34359738368 (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 395136991232 (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24)))))) (.split 1 537386308075 (.leaf 20) (.split 2 395136991232 (.leaf 21) (.leaf 21)))) (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 395136991232 (.leaf 21) (.leaf 21))) (.leaf 19))))) (.split 1 525016802263 (.split 2 377957122048 (.leaf 17) (.split 3 34359738368 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 2 377957122048 (.split 3 34359738368 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 34359738368 (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.split 2 395136991232 (.leaf 21) (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.split 1 537386308075 (.leaf 20) (.split 2 395136991232 (.leaf 21) (.split 3 17179869184 (.leaf 22) (.leaf 22))))) (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.leaf 20)) (.split 1 537386308075 (.leaf 20) (.leaf 20))))))) (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.split 3 103079215104 (.leaf 18) (.leaf 18)))) (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.split 3 103079215104 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))))))))) (by decide +kernel)
  exact h

private theorem leaf_38 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] ((.split 1 500277790638 (.leaf 12) (.split 2 343597383680 (.split 3 68719476736 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 68719476736 (.split 0 228148662763 (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.split 3 34359738368 (.split 0 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 34359738368 (.split 0 215779156950 (.leaf 19) (.leaf 19)) (.split 0 215779156950 (.leaf 19) (.leaf 19))))) (.leaf 15)) (.split 0 228148662763 (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.leaf 17))) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem mid_39 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_37 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_38 ref)

private theorem leaf_40 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨137438953472, 274877906944⟩] ((.split 0 203409651138 (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.split 3 206158430208 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15)))) (.split 2 343597383680 (.split 3 206158430208 (.leaf 14) (.leaf 14)) (.split 3 206158430208 (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.leaf 16)) (.split 1 525016802263 (.leaf 16) (.split 2 377957122048 (.leaf 17) (.leaf 17)))) (.leaf 14)))) (.split 1 500277790638 (.leaf 12) (.split 2 343597383680 (.leaf 13) (.split 3 206158430208 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14)))))) (by decide +kernel)
  exact h

private theorem mid_41 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 412316860416⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40 ref)

private theorem leaf_42 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨450799767388, 500277790638⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨450799767388, 500277790638⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] ((.split 2 481036337152 (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 68719476736 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem leaf_43 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 178670639513⟩, ⟨500277790638, 525016802263⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 178670639513⟩, ⟨500277790638, 525016802263⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] (.leaf 16) (by decide +kernel)
  exact h

private theorem leaf_44 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 178670639513⟩, ⟨525016802263, 549755813888⟩, ⟨412316860416, 446676598784⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 178670639513⟩, ⟨525016802263, 549755813888⟩, ⟨412316860416, 446676598784⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 166301133700 (.split 1 537386308075 (.split 2 429496729600 (.leaf 21) (.leaf 21)) (.split 2 429496729600 (.split 3 17179869184 (.split 1 543571060981 (.split 0 160116380794 (.leaf 24) (.leaf 24)) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 1 543571060981 (.split 0 160116380794 (.leaf 24) (.leaf 24)) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24)))))) (.split 1 537386308075 (.leaf 20) (.split 2 429496729600 (.split 3 17179869184 (.split 0 172485886606 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 3 17179869184 (.split 0 172485886606 (.leaf 23) (.split 1 543571060981 (.leaf 24) (.leaf 24))) (.leaf 22))))) (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 429496729600 (.split 3 51539607552 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 3 51539607552 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.leaf 23))))) (.leaf 19)))) (by decide +kernel)
  exact h

private theorem leaf_45 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 178670639513⟩, ⟨525016802263, 549755813888⟩, ⟨446676598784, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 178670639513⟩, ⟨525016802263, 549755813888⟩, ⟨446676598784, 481036337152⟩, ⟨0, 68719476736⟩] ((.split 3 34359738368 (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 463856467968 (.split 3 17179869184 (.split 1 543571060981 (.split 0 160116380794 (.leaf 24) (.leaf 24)) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24)))) (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24)))))) (.split 1 537386308075 (.leaf 20) (.split 2 463856467968 (.split 3 17179869184 (.split 0 172485886606 (.leaf 23) (.split 1 543571060981 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 3 17179869184 (.split 0 172485886606 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 463856467968 (.split 3 51539607552 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 3 51539607552 (.split 1 543571060981 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.leaf 19)))) (by decide +kernel)
  exact h

private theorem mid_46 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 178670639513⟩, ⟨525016802263, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_44 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_45 ref)

private theorem mid_47 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 178670639513⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (1 : Fin 4) (525016802263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_43 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46 ref)

private theorem leaf_48 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨178670639513, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨178670639513, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] ((.split 1 525016802263 (.split 2 446676598784 (.split 3 34359738368 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 34359738368 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 2 446676598784 (.split 3 34359738368 (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.split 2 429496729600 (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 184855392419 (.split 2 420906795008 (.leaf 25) (.leaf 25)) (.split 2 420906795008 (.leaf 25) (.split 3 8589934592 (.leaf 26) (.leaf 26))))) (.leaf 22)) (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 184855392419 (.split 2 438086664192 (.split 3 8589934592 (.leaf 26) (.leaf 26)) (.split 3 8589934592 (.leaf 26) (.leaf 26))) (.split 2 438086664192 (.split 3 8589934592 (.split 1 546663437434 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 3 8589934592 (.split 1 546663437434 (.leaf 27) (.leaf 27)) (.leaf 26))))) (.split 1 543571060981 (.leaf 23) (.leaf 23))))) (.split 1 537386308075 (.leaf 20) (.split 2 429496729600 (.split 3 17179869184 (.split 0 197224898231 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 3 17179869184 (.split 0 197224898231 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.leaf 20)) (.split 1 537386308075 (.leaf 20) (.leaf 20)))) (.split 3 34359738368 (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.split 2 463856467968 (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 184855392419 (.split 2 455266533376 (.leaf 25) (.leaf 25)) (.split 2 455266533376 (.split 3 8589934592 (.split 1 546663437434 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 3 8589934592 (.leaf 26) (.leaf 26))))) (.split 1 543571060981 (.leaf 23) (.leaf 23))) (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 184855392419 (.leaf 24) (.leaf 24))) (.leaf 22)))) (.split 1 537386308075 (.leaf 20) (.split 2 463856467968 (.split 3 17179869184 (.split 0 197224898231 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 3 17179869184 (.split 0 197224898231 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.leaf 20)) (.split 1 537386308075 (.leaf 20) (.leaf 20))))))) (by decide +kernel)
  exact h

private theorem mid_49 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 68719476736⟩] x → P x := by
  refine split_box (0 : Fin 4) (178670639513 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48 ref)

private theorem leaf_50 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨68719476736, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨68719476736, 137438953472⟩] ((.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.split 2 446676598784 (.split 3 103079215104 (.leaf 18) (.leaf 18)) (.split 3 103079215104 (.leaf 18) (.leaf 18)))) (.split 1 525016802263 (.leaf 16) (.split 2 446676598784 (.split 3 103079215104 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 103079215104 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_51 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 481036337152⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (3 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_49 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50 ref)

private theorem leaf_52 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨481036337152, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨481036337152, 549755813888⟩, ⟨0, 137438953472⟩] ((.split 3 68719476736 (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.split 2 515396075520 (.split 3 34359738368 (.split 0 166301133700 (.split 1 537386308075 (.leaf 20) (.split 2 498216206336 (.split 3 17179869184 (.split 1 543571060981 (.leaf 23) (.split 0 160116380794 (.leaf 24) (.leaf 24))) (.split 1 543571060981 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 1 537386308075 (.leaf 20) (.leaf 20))) (.split 0 166301133700 (.leaf 19) (.leaf 19))) (.split 3 34359738368 (.leaf 18) (.leaf 18)))) (.split 1 525016802263 (.leaf 16) (.split 2 515396075520 (.split 3 34359738368 (.split 0 191040145325 (.split 1 537386308075 (.leaf 20) (.split 2 498216206336 (.split 3 17179869184 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 1 537386308075 (.leaf 20) (.split 2 498216206336 (.leaf 21) (.leaf 21)))) (.split 0 191040145325 (.leaf 19) (.leaf 19))) (.split 3 34359738368 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.split 0 191040145325 (.leaf 19) (.leaf 19)))))) (.split 0 178670639513 (.split 1 525016802263 (.leaf 16) (.split 2 515396075520 (.leaf 17) (.leaf 17))) (.split 1 525016802263 (.leaf 16) (.split 2 515396075520 (.split 3 103079215104 (.split 0 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 3 103079215104 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem mid_53 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨500277790638, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_52 ref)

private theorem mid_54 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 203409651138⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (1 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_53 ref)

private theorem leaf_55 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨203409651138, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨203409651138, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] ((.split 1 500277790638 (.leaf 12) (.split 2 481036337152 (.split 3 68719476736 (.split 0 228148662763 (.split 1 525016802263 (.leaf 16) (.split 2 446676598784 (.split 3 34359738368 (.split 0 215779156950 (.leaf 19) (.leaf 19)) (.split 0 215779156950 (.leaf 19) (.leaf 19))) (.split 3 34359738368 (.split 0 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18)))) (.leaf 15)) (.split 0 228148662763 (.split 1 525016802263 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 3 68719476736 (.split 0 228148662763 (.split 1 525016802263 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14))))) (by decide +kernel)
  exact h

private theorem mid_56 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 137438953472⟩] x → P x := by
  refine split_box (0 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_54 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_55 ref)

private theorem leaf_57 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨137438953472, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨137438953472, 274877906944⟩] ((.split 0 203409651138 (.split 1 500277790638 (.split 2 481036337152 (.split 3 206158430208 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.split 0 178670639513 (.leaf 15) (.leaf 15))) (.split 3 206158430208 (.split 0 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 481036337152 (.split 3 206158430208 (.split 0 178670639513 (.leaf 15) (.split 1 525016802263 (.leaf 16) (.split 2 446676598784 (.leaf 17) (.leaf 17)))) (.leaf 14)) (.split 3 206158430208 (.split 0 178670639513 (.leaf 15) (.split 1 525016802263 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 1 500277790638 (.leaf 12) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_58 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨412316860416, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (3 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_56 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_57 ref)

private theorem mid_59 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_41 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_58 ref)

private theorem mid_60 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (1 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_36 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_59 ref)

private theorem leaf_61 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 1 450799767388 (.leaf 8) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_62 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_60 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_61 ref)

private theorem leaf_63 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 0 252887674388 (.split 1 450799767388 (.split 2 412316860416 (.split 3 412316860416 (.split 0 203409651138 (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.leaf 14)))) (.leaf 11)) (.split 0 203409651138 (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.split 1 401321744138 (.split 2 343597383680 (.leaf 13) (.split 3 481036337152 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 412316860416 (.split 0 203409651138 (.split 1 401321744138 (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 2 481036337152 (.split 3 343597383680 (.leaf 14) (.leaf 14)) (.leaf 13))) (.leaf 11)) (.split 0 203409651138 (.split 1 401321744138 (.split 2 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)))) (.split 2 412316860416 (.split 3 412316860416 (.split 0 203409651138 (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.split 3 343597383680 (.leaf 14) (.leaf 14)))) (.split 1 500277790638 (.leaf 12) (.leaf 12))) (.split 0 203409651138 (.split 1 500277790638 (.split 2 343597383680 (.leaf 13) (.leaf 13)) (.split 2 343597383680 (.leaf 13) (.leaf 13))) (.leaf 11))) (.split 3 412316860416 (.split 0 203409651138 (.split 1 500277790638 (.split 2 481036337152 (.leaf 13) (.leaf 13)) (.split 2 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_64 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_62 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_63 ref)

private theorem mid_65 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_35 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_64 ref)

private theorem mid_66 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_65 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → lowDomain x → requiredSide (3 : LowRow) + (11 : ℝ) / 100 < lowBase (3 : LowRow) x + sixResidueSum (3 : LowRow) x := mid_66 ref

end Sphere.Proofs.M728Work.Cert.Low8_0
