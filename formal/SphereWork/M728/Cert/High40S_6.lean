import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High40S_6

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 40 lamHigh40S tgtHigh40S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh40S_sound tgtHigh40S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] ((.split 3 549755813888 (.split 1 351843720888 (.split 2 824633720832 (.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.split 0 269380848805 (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.split 0 211656238346 (.leaf 10) (.leaf 10)) (.split 0 211656238346 (.split 1 203409651138 (.leaf 11) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.split 1 203409651138 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))))) (.split 3 412316860416 (.leaf 9) (.leaf 9))) (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 302365697638 (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.split 2 618475290624 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10))) (.split 3 412316860416 (.leaf 9) (.leaf 9)))) (.split 1 252887674388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.split 0 327105459263 (.split 1 203409651138 (.leaf 11) (.leaf 11)) (.split 1 203409651138 (.leaf 11) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.leaf 9))) (.leaf 7)))) (.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.leaf 5))) (.split 2 824633720832 (.split 3 274877906944 (.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.split 2 687194767360 (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 618475290624 (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10))) (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.leaf 9)))) (.leaf 6)) (.split 0 269380848805 (.split 1 450799767388 (.split 2 687194767360 (.split 3 412316860416 (.leaf 9) (.leaf 9)) (.leaf 8)) (.leaf 7)) (.leaf 6))) (.split 3 274877906944 (.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.leaf 7)) (.leaf 6)) (.leaf 5)))) (.leaf 2))) (by decide +kernel)
  exact h

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨549755813888, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x → (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1) := leaf_0

end Sphere.Proofs.M728Work.Cert.High40S_6
