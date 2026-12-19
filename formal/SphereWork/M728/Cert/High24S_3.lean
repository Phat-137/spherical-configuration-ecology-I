import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High24S_3

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 24 lamHigh24S tgtHigh24S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh24S_sound tgtHigh24S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] ((.split 3 824633720832 (.split 0 269380848805 (.leaf 6) (.split 1 450799767388 (.split 2 137438953472 (.split 3 687194767360 (.leaf 9) (.split 0 327105459263 (.leaf 10) (.leaf 10))) (.split 3 687194767360 (.leaf 9) (.split 0 327105459263 (.leaf 10) (.leaf 10)))) (.leaf 7))) (.split 0 269380848805 (.leaf 6) (.split 1 450799767388 (.split 2 137438953472 (.leaf 8) (.split 3 962072674304 (.split 0 327105459263 (.leaf 10) (.leaf 10)) (.leaf 9))) (.leaf 7))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨351843720888, 450799767388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.split 0 211656238346 (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 376582732513 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))) (.split 0 182793933117 (.leaf 14) (.split 1 376582732513 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.split 1 401321744138 (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.split 3 618475290624 (.leaf 13) (.split 0 240518543575 (.split 1 376582732513 (.split 2 377957122048 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.leaf 13) (.leaf 13))))) (.split 0 211656238346 (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 755914244096 (.split 0 240518543575 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (.split 3 687194767360 (.split 0 211656238346 (.split 1 401321744138 (.split 2 481036337152 (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 376582732513 (.leaf 15) (.leaf 15))) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.split 1 401321744138 (.split 2 481036337152 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.leaf 9)))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨450799767388, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 2 412316860416 (.split 3 687194767360 (.split 0 211656238346 (.split 1 500277790638 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10))) (.split 3 687194767360 (.split 0 211656238346 (.split 1 500277790638 (.split 2 481036337152 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.leaf 9)))) (by decide +kernel)
  exact h

private theorem mid_3  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (450799767388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)

private theorem leaf_4  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 1 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.leaf 9) (.split 0 327105459263 (.split 1 401321744138 (.split 2 343597383680 (.split 3 755914244096 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10))) (.split 3 687194767360 (.leaf 9) (.leaf 9))) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_5  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)

private theorem leaf_6  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] (.leaf 5) (by decide +kernel)
  exact h

private theorem mid_7  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_5)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6)

private theorem mid_8  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → highDomain4 x → (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1) := mid_8

end Sphere.Proofs.M728Work.Cert.High24S_3
