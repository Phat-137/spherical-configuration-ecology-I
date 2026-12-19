import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High24S_4

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 24 lamHigh24S tgtHigh24S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh24S_sound tgtHigh24S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] ((.split 2 824633720832 (.split 3 274877906944 (.split 0 269380848805 (.split 1 252887674388 (.leaf 7) (.leaf 7)) (.leaf 6)) (.split 0 269380848805 (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 211656238346 (.leaf 10) (.leaf 10)) (.split 0 211656238346 (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))))) (.split 3 412316860416 (.leaf 9) (.leaf 9))) (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 302365697638 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10))) (.split 3 412316860416 (.leaf 9) (.leaf 9)))) (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.split 0 327105459263 (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.split 1 203409651138 (.leaf 11) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.leaf 9))) (.leaf 7)))) (.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.leaf 5)))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] ((.split 2 824633720832 (.split 3 274877906944 (.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.split 2 687194767360 (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 618475290624 (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 618475290624 (.split 3 206158430208 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10))) (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 755914244096 (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10))))) (.leaf 6)) (.split 0 269380848805 (.split 1 450799767388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.leaf 10) (.leaf 10))) (.split 3 412316860416 (.leaf 9) (.leaf 9))) (.split 2 687194767360 (.split 3 412316860416 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.leaf 6))) (.split 3 274877906944 (.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.split 2 962072674304 (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)) (.leaf 8))) (.leaf 6)) (.leaf 5)))) (by decide +kernel)
  exact h

private theorem mid_2  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)

private theorem leaf_3  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨549755813888, 1099511627776⟩] (.leaf 2) (by decide +kernel)
  exact h

private theorem mid_4  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (549755813888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x → (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1) := mid_4

end Sphere.Proofs.M728Work.Cert.High24S_4
