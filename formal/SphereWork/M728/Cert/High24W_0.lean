import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High24W_0

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-1191 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 24 lamHigh24W tgtHigh24W B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh24W_sound tgtHigh24W_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 1 269380848805 (.split 0 252887674388 (.leaf 7) (.leaf 7)) (.leaf 6)) (.split 1 269380848805 (.split 0 252887674388 (.leaf 7) (.split 2 137438953472 (.leaf 8) (.split 3 412316860416 (.split 1 211656238346 (.leaf 10) (.leaf 10)) (.split 1 211656238346 (.split 0 302365697638 (.leaf 11) (.split 2 206158430208 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.split 0 302365697638 (.leaf 11) (.leaf 11)))))) (.split 0 252887674388 (.leaf 7) (.leaf 7))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 1 269380848805 (.split 0 252887674388 (.leaf 7) (.leaf 7)) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 2 412316860416 (.split 3 412316860416 (.split 1 211656238346 (.split 0 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 1 211656238346 (.split 0 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17)))))))) (.split 0 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 1 240518543575 (.split 0 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 0 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.leaf 15)))))))) (.split 3 412316860416 (.split 1 211656238346 (.leaf 10) (.leaf 10)) (.split 1 211656238346 (.split 0 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (.split 0 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 1 240518543575 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13)))))))) (by decide +kernel)
  exact h

private theorem leaf_3  : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 2 412316860416 (.split 3 412316860416 (.split 1 211656238346 (.leaf 10) (.leaf 10)) (.split 1 211656238346 (.split 0 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 277626686013 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.split 0 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.split 1 211656238346 (.split 0 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem mid_4  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)

private theorem leaf_5  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨269380848805, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨269380848805, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 0 252887674388 (.split 2 412316860416 (.split 3 412316860416 (.split 1 327105459263 (.leaf 10) (.leaf 10)) (.split 1 327105459263 (.split 0 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (.split 0 203409651138 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.split 1 327105459263 (.split 0 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.split 0 203409651138 (.leaf 11) (.leaf 11))))) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_6  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)

private theorem mid_7  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6)

private theorem mid_8  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7)

private theorem leaf_9  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨0, 274877906944⟩] ((.split 1 269380848805 (.split 0 450799767388 (.leaf 7) (.split 2 137438953472 (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 68719476736 (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 68719476736 (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 206158430208 (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 206158430208 (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_10  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] ((.split 2 137438953472 (.split 3 412316860416 (.split 1 211656238346 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 1 211656238346 (.split 0 401321744138 (.split 2 68719476736 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 68719476736 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 412316860416 (.split 1 211656238346 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 1 211656238346 (.split 0 401321744138 (.split 2 206158430208 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 206158430208 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem leaf_11  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] ((.split 2 137438953472 (.split 3 412316860416 (.split 1 211656238346 (.split 0 500277790638 (.split 2 68719476736 (.split 3 343597383680 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 68719476736 (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.split 2 68719476736 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 68719476736 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 412316860416 (.split 1 211656238346 (.split 0 500277790638 (.split 2 206158430208 (.split 3 343597383680 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.leaf 13) (.leaf 13))) (.split 2 206158430208 (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.split 2 206158430208 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 206158430208 (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem mid_12  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_10)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11)

private theorem leaf_13  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] (.leaf 6) (by decide +kernel)
  exact h

private theorem mid_14  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13)

private theorem mid_15  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14)

private theorem leaf_16  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 1 269380848805 (.split 0 450799767388 (.leaf 7) (.split 2 412316860416 (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 343597383680 (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 343597383680 (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 481036337152 (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 481036337152 (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10))))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_17  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 1 269380848805 (.split 0 450799767388 (.split 2 412316860416 (.split 3 412316860416 (.split 1 211656238346 (.leaf 10) (.leaf 10)) (.split 1 211656238346 (.split 0 401321744138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (.leaf 10))) (.split 3 412316860416 (.leaf 9) (.split 1 211656238346 (.split 0 401321744138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (.split 2 412316860416 (.split 3 412316860416 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 343597383680 (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10))) (.split 3 412316860416 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem mid_18  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17)

private theorem mid_19  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18)

private theorem mid_20  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19)

private theorem leaf_21  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] ((.split 3 824633720832 (.split 1 269380848805 (.split 0 252887674388 (.leaf 7) (.split 2 137438953472 (.leaf 8) (.split 3 687194767360 (.split 1 211656238346 (.split 0 302365697638 (.leaf 11) (.split 2 206158430208 (.leaf 12) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15))) (.leaf 13)))) (.split 0 302365697638 (.leaf 11) (.split 2 206158430208 (.leaf 12) (.split 3 618475290624 (.split 1 240518543575 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13))))) (.leaf 9)))) (.split 0 252887674388 (.leaf 7) (.split 2 137438953472 (.leaf 8) (.split 3 687194767360 (.split 1 327105459263 (.split 0 302365697638 (.leaf 11) (.split 2 206158430208 (.leaf 12) (.leaf 12))) (.split 0 302365697638 (.leaf 11) (.leaf 11))) (.leaf 9))))) (.leaf 5))) (by decide +kernel)
  exact h

private theorem leaf_22  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 269380848805⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 0 252887674388 (.split 2 412316860416 (.split 3 687194767360 (.split 1 211656238346 (.split 0 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 228148662763 (.leaf 15) (.leaf 15))) (.leaf 13)))) (.split 0 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 1 240518543575 (.split 0 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 228148662763 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.leaf 16)))) (.leaf 13))))) (.leaf 9)) (.leaf 8)) (.split 2 412316860416 (.split 3 687194767360 (.split 1 211656238346 (.split 0 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15))) (.leaf 13)) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 343597383680 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.split 0 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.split 1 240518543575 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.split 3 618475290624 (.split 1 240518543575 (.split 0 277626686013 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 0 277626686013 (.leaf 15) (.leaf 15))) (.leaf 13))) (.split 2 343597383680 (.split 3 618475290624 (.split 1 240518543575 (.split 0 327104709263 (.split 2 309237645312 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13))))) (.leaf 9)) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem leaf_23  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨269380848805, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨269380848805, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 0 252887674388 (.split 2 412316860416 (.split 3 687194767360 (.split 1 327105459263 (.split 0 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 1 298243154034 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14)) (.leaf 13)))) (.split 0 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.leaf 13) (.leaf 13))))) (.leaf 9)) (.leaf 8)) (.split 2 412316860416 (.split 3 687194767360 (.split 1 327105459263 (.split 0 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.split 3 618475290624 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 0 302365697638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.leaf 11))) (.leaf 9)) (.leaf 8)))) (by decide +kernel)
  exact h

private theorem mid_24  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_23)

private theorem leaf_25  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] (.leaf 5) (by decide +kernel)
  exact h

private theorem mid_26  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25)

private theorem mid_27  : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_21)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26)

private theorem leaf_28  : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 34359738368 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 34359738368 (.split 3 652835028992 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.leaf 16))))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 103079215104 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 103079215104 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_29  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨549755813888, 618475290624⟩] ((.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 34359738368 (.split 3 584115552256 (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 1 197225085731 (.split 0 413691249950 (.split 2 17179869184 (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 17179869184 (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 413691249950 (.leaf 19) (.leaf 19)))) (.split 3 584115552256 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.split 1 197225085731 (.split 0 413691249950 (.split 2 51539607552 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 51539607552 (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.leaf 19))))) (.split 2 34359738368 (.split 3 584115552256 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.split 1 197225085731 (.split 0 438430261575 (.split 2 17179869184 (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem leaf_30  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] (.leaf 14) (by decide +kernel)
  exact h

private theorem leaf_31  : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 2 34359738368 (.split 3 652835028992 (.split 1 197225085731 (.split 0 413691249950 (.split 2 17179869184 (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.leaf 18)) (.split 1 197225085731 (.split 0 413691249950 (.split 2 17179869184 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.split 3 670014898176 (.leaf 21) (.leaf 21)))))) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem leaf_32  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨618475290624, 687194767360⟩] ((.split 3 652835028992 (.split 1 197225085731 (.split 0 438430261575 (.split 2 17179869184 (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 17179869184 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 1 197225085731 (.split 0 438430261575 (.split 2 17179869184 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 17179869184 (.split 3 670014898176 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.split 1 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 670014898176 (.leaf 21) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem leaf_33  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨618475290624, 687194767360⟩] ((.split 3 652835028992 (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 635655159808 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 51539607552 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 51539607552 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_34  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_32)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33)

private theorem mid_35  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34)

private theorem mid_36  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (182793933117 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35)

private theorem mid_37  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36)

private theorem leaf_38  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 103079215104 (.split 3 584115552256 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.split 2 103079215104 (.split 3 584115552256 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18)))))) (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 2 103079215104 (.split 3 652835028992 (.split 1 197225085731 (.split 0 438430261575 (.split 2 85899345920 (.split 3 635655159808 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.split 2 85899345920 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18)) (.split 1 197225085731 (.split 0 438430261575 (.split 2 85899345920 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 85899345920 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.leaf 21)))) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 1 197225085731 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17))))))) (by decide +kernel)
  exact h

private theorem mid_39  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_38)

private theorem mid_40  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_28)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39)

private theorem leaf_41  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 0 401321744138 (.split 2 68719476736 (.split 3 618475290624 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.split 2 34359738368 (.split 3 652835028992 (.leaf 17) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.split 3 618475290624 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.split 2 103079215104 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15))))) (.split 2 68719476736 (.split 3 618475290624 (.leaf 13) (.split 1 240518543575 (.split 0 426060755763 (.split 2 34359738368 (.split 3 652835028992 (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.split 1 226087390960 (.leaf 18) (.leaf 18)))) (.split 2 34359738368 (.split 3 652835028992 (.leaf 17) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.split 1 240518543575 (.split 0 426060755763 (.split 2 103079215104 (.split 3 652835028992 (.leaf 17) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14)))))) (by decide +kernel)
  exact h

private theorem mid_42  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_40)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_41)

private theorem leaf_43  : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 401321744138⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 34359738368 (.split 3 721554505728 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 721554505728 (.leaf 17) (.leaf 17))))) (.leaf 13)) (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 103079215104 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_44  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] (.leaf 14) (by decide +kernel)
  exact h

private theorem leaf_45  : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 755914244096⟩] ((.split 3 721554505728 (.split 1 197225085731 (.split 0 413691249950 (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 704374636544 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.leaf 21) (.leaf 21))))) (.split 1 197225085731 (.split 0 413691249950 (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.split 0 419876002856 (.leaf 23) (.leaf 23))) (.split 1 190009509424 (.leaf 22) (.split 0 419876002856 (.leaf 23) (.leaf 23)))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 738734374912 (.split 1 204440662038 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.split 0 419876002856 (.leaf 23) (.split 2 8589934592 (.leaf 24) (.leaf 24)))) (.split 1 204440662038 (.split 0 419876002856 (.leaf 23) (.split 2 8589934592 (.split 3 747324309504 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.split 2 8589934592 (.split 3 747324309504 (.leaf 25) (.leaf 25)) (.leaf 24))))) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem leaf_46  : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 3 721554505728 (.split 1 197225085731 (.split 0 413691249950 (.split 2 51539607552 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 51539607552 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.leaf 18)) (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.split 2 51539607552 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_47  : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_45)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_46)

private theorem leaf_48  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 721554505728⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 721554505728⟩] ((.split 1 197225085731 (.split 0 438430261575 (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 17179869184 (.split 3 704374636544 (.split 1 204440662038 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 1 204440662038 (.split 0 432245508669 (.leaf 23) (.split 2 8589934592 (.split 3 712964571136 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.split 2 8589934592 (.split 3 712964571136 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)))) (.split 3 704374636544 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 704374636544 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 704374636544 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))))))) (by decide +kernel)
  exact h

private theorem leaf_49  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 197225085731⟩, ⟨0, 34359738368⟩, ⟨721554505728, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 197225085731⟩, ⟨0, 34359738368⟩, ⟨721554505728, 755914244096⟩] ((.split 0 438430261575 (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.split 0 432245508669 (.split 2 8589934592 (.split 3 747324309504 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))))) (by decide +kernel)
  exact h

private theorem leaf_50  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨197225085731, 211656238346⟩, ⟨0, 34359738368⟩, ⟨721554505728, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨197225085731, 211656238346⟩, ⟨0, 34359738368⟩, ⟨721554505728, 755914244096⟩] ((.split 0 438430261575 (.split 2 17179869184 (.split 3 738734374912 (.split 1 204440662038 (.split 0 432245508669 (.leaf 23) (.split 2 8589934592 (.split 3 730144440320 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.split 2 8589934592 (.split 3 730144440320 (.leaf 25) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 730144440320 (.leaf 25) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24)))) (.split 1 204440662038 (.split 0 432245508669 (.split 2 8589934592 (.split 3 747324309504 (.leaf 25) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 747324309504 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.split 2 8589934592 (.split 3 747324309504 (.split 1 208048450192 (.leaf 26) (.leaf 26)) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 747324309504 (.split 1 208048450192 (.leaf 26) (.leaf 26)) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24))))) (.split 3 738734374912 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 738734374912 (.split 1 204440662038 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.leaf 23) (.leaf 23))) (.split 1 204440662038 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 2 8589934592 (.split 3 747324309504 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)))) (.split 3 738734374912 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22)))))) (by decide +kernel)
  exact h

private theorem mid_51  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨721554505728, 755914244096⟩] x → P x := by
  refine split_box (1 : Fin 4) (197225085731 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_49)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50)

private theorem mid_52  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (3 : Fin 4) (721554505728 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51)

private theorem leaf_53  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 3 721554505728 (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 51539607552 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 51539607552 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20)))) (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.leaf 19) (.split 2 51539607552 (.split 3 738734374912 (.leaf 21) (.leaf 21)) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem mid_54  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_53)

private theorem mid_55  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_54)

private theorem mid_56  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (1 : Fin 4) (182793933117 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_44)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_55)

private theorem leaf_57  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] (.leaf 14) (by decide +kernel)
  exact h

private theorem leaf_58  : ∀ x, inBox ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 426060755763⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 2 34359738368 (.split 3 790273982464 (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 773094113280 (.split 1 204440662038 (.split 0 419876002856 (.leaf 23) (.split 2 8589934592 (.split 3 764504178688 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.leaf 23))) (.split 1 204440662038 (.split 0 419876002856 (.leaf 23) (.split 2 8589934592 (.split 3 781684047872 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))) (.split 0 419876002856 (.leaf 23) (.leaf 23)))) (.leaf 20)))) (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 807453851648 (.split 1 204440662038 (.split 0 419876002856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.leaf 20))))) (.split 3 790273982464 (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.split 2 51539607552 (.split 3 773094113280 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.split 1 197225085731 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem leaf_59  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 197225085731⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 197225085731⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] ((.split 0 438430261575 (.split 2 17179869184 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.split 0 432245508669 (.leaf 23) (.leaf 23))) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))))) (by decide +kernel)
  exact h

private theorem leaf_60  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨197225085731, 211656238346⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨197225085731, 211656238346⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] ((.split 0 438430261575 (.split 2 17179869184 (.split 3 773094113280 (.split 1 204440662038 (.split 0 432245508669 (.split 2 8589934592 (.split 3 764504178688 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 764504178688 (.leaf 25) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24))) (.split 0 432245508669 (.split 2 8589934592 (.split 3 764504178688 (.split 1 208048450192 (.leaf 26) (.leaf 26)) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 764504178688 (.split 1 208048450192 (.split 0 435337885122 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 1 208048450192 (.leaf 26) (.leaf 26))) (.leaf 24)))) (.split 1 204440662038 (.split 0 432245508669 (.split 2 8589934592 (.split 3 781684047872 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.split 1 200832873884 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 8589934592 (.split 3 781684047872 (.split 1 200832873884 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))) (.split 0 432245508669 (.leaf 23) (.split 2 8589934592 (.split 3 781684047872 (.split 1 208048450192 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))))) (.leaf 20)) (.split 2 17179869184 (.split 3 773094113280 (.split 1 204440662038 (.split 0 444615014481 (.leaf 23) (.leaf 23)) (.split 0 444615014481 (.split 2 8589934592 (.split 3 764504178688 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.split 1 204440662038 (.leaf 22) (.split 0 444615014481 (.split 2 8589934592 (.leaf 24) (.leaf 24)) (.leaf 23)))) (.split 3 773094113280 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem mid_61  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨755914244096, 790273982464⟩] x → P x := by
  refine split_box (1 : Fin 4) (197225085731 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_59)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_60)

private theorem leaf_62  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨790273982464, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨790273982464, 824633720832⟩] ((.split 1 197225085731 (.split 0 438430261575 (.split 2 17179869184 (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 17179869184 (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 438430261575 (.split 2 17179869184 (.split 3 807453851648 (.split 1 204440662038 (.split 0 432245508669 (.split 2 8589934592 (.split 3 798863917056 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.leaf 20)) (.split 2 17179869184 (.split 3 807453851648 (.split 1 204440662038 (.leaf 22) (.split 0 444615014481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_63  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (790273982464 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_61)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_62)

private theorem leaf_64  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 3 790273982464 (.split 1 197225085731 (.split 0 438430261575 (.split 2 51539607552 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 51539607552 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.leaf 18)) (.split 1 197225085731 (.split 0 438430261575 (.leaf 19) (.split 2 51539607552 (.split 3 807453851648 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18)))) (by decide +kernel)
  exact h

private theorem mid_65  : ∀ x, inBox ![⟨426060755763, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_63)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_64)

private theorem mid_66  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (426060755763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_58)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_65)

private theorem mid_67  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (182793933117 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_57)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_66)

private theorem mid_68  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_56)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_67)

private theorem leaf_69  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 103079215104 (.split 3 721554505728 (.leaf 17) (.split 1 197225085731 (.split 0 413691249950 (.leaf 19) (.split 2 85899345920 (.split 3 738734374912 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18))) (.leaf 16)) (.split 2 103079215104 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 103079215104 (.split 3 790273982464 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 790273982464 (.leaf 17) (.leaf 17))) (.split 2 103079215104 (.split 3 790273982464 (.leaf 17) (.leaf 17)) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_70  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_68)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_69)

private theorem mid_71  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_43)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_70)

private theorem leaf_72  : ∀ x, inBox ![⟨351843720888, 401321744138⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 401321744138⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.split 2 34359738368 (.split 3 721554505728 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.leaf 13)) (.split 3 755914244096 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.split 2 103079215104 (.leaf 16) (.leaf 16))) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_73  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 1 240518543575 (.split 0 426060755763 (.split 2 34359738368 (.split 3 721554505728 (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.split 3 704374636544 (.leaf 21) (.leaf 21)))) (.leaf 18)) (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 738734374912 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.leaf 18))) (.split 3 721554505728 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.split 1 226087390960 (.leaf 18) (.leaf 18)))) (.split 2 34359738368 (.split 3 721554505728 (.split 1 226087390960 (.split 0 438430261575 (.split 2 17179869184 (.split 3 704374636544 (.leaf 21) (.split 1 218871814653 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18)) (.split 1 226087390960 (.split 0 438430261575 (.split 2 17179869184 (.split 3 738734374912 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 738734374912 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 738734374912 (.leaf 21) (.split 1 218871814653 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.leaf 21) (.leaf 21)))) (.leaf 18))) (.split 3 721554505728 (.split 1 226087390960 (.split 0 438430261575 (.split 2 51539607552 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 1 226087390960 (.split 0 438430261575 (.split 2 51539607552 (.split 3 738734374912 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))))) (.split 0 426060755763 (.split 2 34359738368 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)))) (by decide +kernel)
  exact h

private theorem leaf_74  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 240518543575 (.split 0 426060755763 (.split 2 34359738368 (.split 3 790273982464 (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.split 2 17179869184 (.split 3 773094113280 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.leaf 18)) (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 3 790273982464 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 34359738368 (.split 3 790273982464 (.split 1 226087390960 (.split 0 438430261575 (.split 2 17179869184 (.split 3 773094113280 (.split 1 218871814653 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 1 218871814653 (.split 0 432245508669 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 773094113280 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 773094113280 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.leaf 21) (.leaf 21)))) (.split 0 438430261575 (.split 2 17179869184 (.split 3 773094113280 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))) (.split 1 226087390960 (.split 0 438430261575 (.split 2 17179869184 (.split 3 807453851648 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.leaf 22) (.leaf 22))) (.leaf 20)) (.split 2 17179869184 (.split 3 807453851648 (.split 1 218871814653 (.leaf 22) (.leaf 22)) (.split 1 218871814653 (.leaf 22) (.leaf 22))) (.split 3 807453851648 (.leaf 21) (.leaf 21)))) (.split 0 438430261575 (.leaf 19) (.leaf 19)))) (.split 3 790273982464 (.split 1 226087390960 (.split 0 438430261575 (.leaf 19) (.split 2 51539607552 (.split 3 773094113280 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18)) (.split 1 226087390960 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18))))) (.split 0 426060755763 (.split 2 34359738368 (.split 3 790273982464 (.split 1 254949696190 (.leaf 18) (.leaf 18)) (.split 1 254949696190 (.leaf 18) (.leaf 18))) (.split 3 790273982464 (.leaf 17) (.leaf 17))) (.leaf 15)))) (by decide +kernel)
  exact h

private theorem mid_75  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_73)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_74)

private theorem leaf_76  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 1 240518543575 (.split 0 426060755763 (.split 2 103079215104 (.split 3 721554505728 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 721554505728 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 103079215104 (.split 3 721554505728 (.leaf 17) (.split 1 226087390960 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 3 721554505728 (.leaf 17) (.leaf 17)))) (.leaf 14)) (.split 1 240518543575 (.split 0 426060755763 (.leaf 15) (.split 2 103079215104 (.split 3 790273982464 (.split 1 226087390960 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 790273982464 (.leaf 17) (.leaf 17)))) (.split 0 426060755763 (.leaf 15) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_77  : ∀ x, inBox ![⟨401321744138, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_75)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_76)

private theorem mid_78  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (401321744138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_72)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_77)

private theorem mid_79  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_71)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_78)

private theorem mid_80  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_42)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_79)

private theorem leaf_81  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 211656238346⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 0 401321744138 (.split 2 206158430208 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.split 2 171798691840 (.leaf 16) (.leaf 16)) (.split 2 171798691840 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 240518168576 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 206158430208 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 171798691840 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.split 2 171798691840 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.split 2 171798691840 (.split 3 652835028992 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.leaf 17)))))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 240518168576 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.split 2 240518168576 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_82  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨211656238346, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 0 401321744138 (.split 2 206158430208 (.split 3 618475290624 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.split 2 171798691840 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (.split 0 376582732513 (.leaf 15) (.leaf 15)))) (.split 3 618475290624 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 376582732513 (.split 2 240518168576 (.leaf 16) (.leaf 16)) (.split 2 240518168576 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 2 206158430208 (.split 3 618475290624 (.leaf 13) (.split 1 240518543575 (.split 0 426060755763 (.split 2 171798691840 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem mid_83  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_81)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_82)

private theorem leaf_84  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 1 211656238346 (.split 0 401321744138 (.split 2 206158430208 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.leaf 13)) (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 206158430208 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.split 0 401321744138 (.split 2 206158430208 (.split 3 755914244096 (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.split 0 376582732513 (.leaf 15) (.leaf 15))) (.leaf 13)) (.split 3 755914244096 (.split 1 240518543575 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 206158430208 (.split 3 755914244096 (.split 1 240518543575 (.split 0 426060755763 (.split 2 171798691840 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.split 3 721554505728 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 426060755763 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 3 755914244096 (.leaf 13) (.leaf 13)))))) (by decide +kernel)
  exact h

private theorem mid_85  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_83)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_84)

private theorem mid_86  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_80)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_85)

private theorem leaf_87  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 34359738368 (.split 3 584115552256 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.leaf 15))) (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 34359738368 (.split 3 652835028992 (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 635655159808 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.leaf 19)) (.leaf 18)) (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 670014898176 (.leaf 21) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.leaf 21)))) (.split 0 463169273200 (.split 2 17179869184 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)))) (.split 3 652835028992 (.split 1 197225085731 (.split 0 463169273200 (.split 2 51539607552 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 1 197225085731 (.split 0 463169273200 (.split 2 51539607552 (.split 3 670014898176 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18)))) (.split 2 34359738368 (.split 3 652835028992 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.leaf 17)))))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 103079215104 (.split 3 652835028992 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.split 1 197225085731 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 3 652835028992 (.leaf 17) (.split 1 197225085731 (.leaf 18) (.leaf 18)))) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem leaf_88  : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 2 68719476736 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (by decide +kernel)
  exact h

private theorem mid_89  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_87)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_88)

private theorem leaf_90  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 549755813888⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] (.leaf 10) (by decide +kernel)
  exact h

private theorem mid_91  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_89)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_90)

private theorem leaf_92  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 182793933117⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] (.leaf 14) (by decide +kernel)
  exact h

private theorem leaf_93  : ∀ x, inBox ![⟨450799767388, 475538779013⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 475538779013⟩, ⟨182793933117, 211656238346⟩, ⟨0, 34359738368⟩, ⟨687194767360, 755914244096⟩] ((.split 3 721554505728 (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 463169273200 (.split 2 17179869184 (.split 3 704374636544 (.leaf 21) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 463169273200 (.split 2 17179869184 (.split 3 738734374912 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.leaf 21) (.leaf 21))) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem leaf_94  : ∀ x, inBox ![⟨450799767388, 475538779013⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 475538779013⟩, ⟨182793933117, 211656238346⟩, ⟨34359738368, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 3 721554505728 (.split 1 197225085731 (.split 0 463169273200 (.split 2 51539607552 (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 704374636544 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.split 1 197225085731 (.split 0 463169273200 (.split 2 51539607552 (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 738734374912 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 51539607552 (.split 3 738734374912 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 0 463169273200 (.leaf 19) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem mid_95  : ∀ x, inBox ![⟨450799767388, 475538779013⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (2 : Fin 4) (34359738368 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_93)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_94)

private theorem leaf_96  : ∀ x, inBox ![⟨475538779013, 500277790638⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨475538779013, 500277790638⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] ((.split 2 34359738368 (.split 3 721554505728 (.split 1 197225085731 (.split 0 487908284825 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 1 197225085731 (.split 0 487908284825 (.split 2 17179869184 (.split 3 738734374912 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 721554505728 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.split 1 197225085731 (.leaf 18) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem mid_97  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨182793933117, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (0 : Fin 4) (475538779013 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_95)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_96)

private theorem mid_98  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 755914244096⟩] x → P x := by
  refine split_box (1 : Fin 4) (182793933117 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_92)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_97)

private theorem leaf_99  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨755914244096, 824633720832⟩] ((.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 34359738368 (.split 3 790273982464 (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22)))) (.split 2 17179869184 (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 773094113280 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))))) (.split 0 463169273200 (.split 2 17179869184 (.split 3 773094113280 (.split 1 204440662038 (.leaf 22) (.leaf 22)) (.split 1 204440662038 (.leaf 22) (.leaf 22))) (.leaf 20)) (.leaf 19))) (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 17179869184 (.split 3 807453851648 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.split 1 190009509424 (.leaf 22) (.leaf 22))) (.split 3 807453851648 (.leaf 21) (.leaf 21)))) (.split 0 463169273200 (.leaf 19) (.leaf 19)))) (.leaf 16)) (.split 2 34359738368 (.split 3 790273982464 (.split 1 197225085731 (.split 0 487908284825 (.split 2 17179869184 (.split 3 773094113280 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 790273982464 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_100  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 68719476736⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (755914244096 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_98)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_99)

private theorem leaf_101  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨68719476736, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 103079215104 (.split 3 721554505728 (.split 1 197225085731 (.split 0 463169273200 (.split 2 85899345920 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.split 3 721554505728 (.leaf 17) (.leaf 17))) (.split 2 103079215104 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.split 2 103079215104 (.split 3 790273982464 (.leaf 17) (.leaf 17)) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem mid_102  : ∀ x, inBox ![⟨450799767388, 500277790638⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (68719476736 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_100)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_101)

private theorem leaf_103  : ∀ x, inBox ![⟨500277790638, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨500277790638, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 2 68719476736 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))))) (by decide +kernel)
  exact h

private theorem mid_104  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 211656238346⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (500277790638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_102)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_103)

private theorem leaf_105  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 549755813888⟩, ⟨211656238346, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 0 500277790638 (.split 2 68719476736 (.split 3 755914244096 (.split 1 240518543575 (.split 0 475538779013 (.split 2 34359738368 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 1 240518543575 (.split 0 475538779013 (.split 2 34359738368 (.split 3 790273982464 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.split 1 226087390960 (.split 0 463169273200 (.split 2 17179869184 (.split 3 807453851648 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 790273982464 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14))) (.split 3 755914244096 (.leaf 13) (.leaf 13))) (.leaf 11))) (by decide +kernel)
  exact h

private theorem mid_106  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_104)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_105)

private theorem mid_107  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_91)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_106)

private theorem leaf_108  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 1 211656238346 (.split 0 500277790638 (.split 2 206158430208 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 171798691840 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 206158430208 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13)))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.split 2 206158430208 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.leaf 15))) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 206158430208 (.split 3 755914244096 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.leaf 10)))) (by decide +kernel)
  exact h

private theorem mid_109  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_107)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_108)

private theorem mid_110  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_86)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_109)

private theorem leaf_111  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 0 450799767388 (.split 2 137438953472 (.split 3 687194767360 (.split 1 327105459263 (.split 0 401321744138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 1 327105459263 (.split 0 401321744138 (.split 2 68719476736 (.split 3 755914244096 (.leaf 13) (.leaf 13)) (.split 3 755914244096 (.leaf 13) (.leaf 13))) (.leaf 11)) (.leaf 10))) (.split 3 687194767360 (.leaf 9) (.split 1 327105459263 (.split 0 401321744138 (.split 2 206158430208 (.split 3 755914244096 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_112  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_110)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_111)

private theorem leaf_113  : ∀ x, inBox ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 450799767388⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 2 137438953472 (.split 3 962072674304 (.split 1 211656238346 (.split 0 401321744138 (.leaf 11) (.split 2 68719476736 (.split 3 893353197568 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.split 2 34359738368 (.split 3 858993459200 (.split 1 197225085731 (.leaf 18) (.split 0 413691249950 (.leaf 19) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.split 2 34359738368 (.split 3 858993459200 (.split 1 197225085731 (.split 0 438430261575 (.leaf 19) (.split 2 17179869184 (.split 3 841813590016 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.leaf 18)) (.split 1 197225085731 (.leaf 18) (.leaf 18))) (.split 3 858993459200 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17))))) (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.split 2 34359738368 (.split 3 927712935936 (.split 1 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16))))) (.split 3 893353197568 (.split 1 182793933117 (.leaf 14) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.leaf 13)))) (.split 0 401321744138 (.leaf 11) (.split 2 68719476736 (.split 3 893353197568 (.split 1 240518543575 (.split 0 426060755763 (.split 2 34359738368 (.split 3 858993459200 (.split 1 226087390960 (.split 0 413691249950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 2 34359738368 (.split 3 858993459200 (.split 1 226087390960 (.split 0 438430261575 (.leaf 19) (.leaf 19)) (.split 0 438430261575 (.leaf 19) (.leaf 19))) (.split 1 226087390960 (.leaf 18) (.leaf 18))) (.split 3 858993459200 (.split 1 226087390960 (.leaf 18) (.leaf 18)) (.leaf 17)))) (.split 0 426060755763 (.leaf 15) (.leaf 15))) (.split 1 240518543575 (.split 0 426060755763 (.leaf 15) (.split 2 34359738368 (.leaf 16) (.leaf 16))) (.split 0 426060755763 (.leaf 15) (.leaf 15)))) (.split 3 893353197568 (.split 1 240518543575 (.leaf 14) (.leaf 14)) (.leaf 13))))) (.leaf 9)) (.leaf 8))) (by decide +kernel)
  exact h

private theorem leaf_114  : ∀ x, inBox ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨450799767388, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 2 137438953472 (.split 3 962072674304 (.split 1 211656238346 (.split 0 500277790638 (.split 2 68719476736 (.split 3 893353197568 (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.split 2 34359738368 (.split 3 858993459200 (.split 1 197225085731 (.split 0 463169273200 (.split 2 17179869184 (.split 3 841813590016 (.split 1 190009509424 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.split 0 463169273200 (.leaf 19) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 1 182793933117 (.leaf 14) (.split 0 475538779013 (.leaf 15) (.leaf 15)))) (.split 3 893353197568 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 68719476736 (.split 3 893353197568 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.split 0 500277790638 (.split 2 68719476736 (.split 3 893353197568 (.split 1 240518543575 (.split 0 475538779013 (.split 2 34359738368 (.split 3 858993459200 (.split 1 226087390960 (.split 0 463169273200 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.leaf 9)) (.leaf 8))) (by decide +kernel)
  exact h

private theorem mid_115  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 269380848805⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (0 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_113)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_114)

private theorem leaf_116  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨269380848805, 384830069722⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 450799767388 (.split 2 137438953472 (.split 3 962072674304 (.split 1 327105459263 (.split 0 401321744138 (.leaf 11) (.split 2 68719476736 (.split 3 893353197568 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10)) (.leaf 9)) (.leaf 8)) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_117  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  refine split_box (1 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_115)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_116)

private theorem mid_118  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_112)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_117)

private theorem leaf_119  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] ((.split 3 824633720832 (.split 1 269380848805 (.split 0 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.split 1 211656238346 (.split 0 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.split 0 376582732513 (.leaf 15) (.split 2 309237645312 (.leaf 16) (.leaf 16)))) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 343597383680 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13)))) (.split 0 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.split 1 240518543575 (.split 0 376582732513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13))) (.leaf 11))) (.leaf 9)) (.leaf 8)) (.split 2 412316860416 (.split 3 687194767360 (.split 1 211656238346 (.split 0 500277790638 (.split 2 343597383680 (.split 3 618475290624 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.split 0 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.leaf 9) (.leaf 9)) (.leaf 8)) (.leaf 7))) (.leaf 5))) (by decide +kernel)
  exact h

private theorem mid_120  : ∀ x, inBox ![⟨351843720888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_118)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_119)

private theorem mid_121  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (0 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_120)

private theorem mid_122  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 549755813888⟩, ⟨0, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (549755813888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_20)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_121)

private theorem leaf_123  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] ((.split 3 549755813888 (.split 0 351843720888 (.split 2 824633720832 (.split 3 274877906944 (.split 1 269380848805 (.leaf 6) (.leaf 6)) (.split 1 269380848805 (.split 0 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.leaf 9)) (.leaf 8)) (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.leaf 9)) (.leaf 8))) (.split 0 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.leaf 9)) (.leaf 8)) (.leaf 7)))) (.split 3 274877906944 (.split 1 269380848805 (.leaf 6) (.leaf 6)) (.leaf 5))) (.split 2 824633720832 (.split 3 274877906944 (.split 1 269380848805 (.split 0 450799767388 (.leaf 7) (.split 2 687194767360 (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.split 2 618475290624 (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.split 1 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 1 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10))) (.split 3 137438953472 (.split 1 211656238346 (.split 0 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)))) (.leaf 6)) (.split 1 269380848805 (.split 0 450799767388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.leaf 9)) (.leaf 8)) (.leaf 7)) (.leaf 6))) (.split 3 274877906944 (.split 1 269380848805 (.split 0 450799767388 (.leaf 7) (.leaf 7)) (.leaf 6)) (.leaf 5)))) (.leaf 2))) (by decide +kernel)
  exact h

private theorem mid_124  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (549755813888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_122)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_123)

theorem cover  : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x → (-1191 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1) := mid_124

end Sphere.Proofs.M728Work.Cert.High24W_0
