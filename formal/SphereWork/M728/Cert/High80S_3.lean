import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High80S_3

open FastCheckers SideCover ParamsData Sphere.Work.M728
set_option maxRecDepth 4096

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 80 lamHigh80S tgtHigh80S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh80S_sound tgtHigh80S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] ((.split 2 274877906944 (.split 3 824633720832 (.split 0 269380848805 (.leaf 6) (.split 1 450799767388 (.split 2 137438953472 (.leaf 8) (.split 3 687194767360 (.leaf 9) (.split 0 327105459263 (.leaf 10) (.leaf 10)))) (.leaf 7))) (.split 0 269380848805 (.leaf 6) (.split 1 450799767388 (.split 2 137438953472 (.leaf 8) (.split 3 962072674304 (.split 0 327105459263 (.leaf 10) (.leaf 10)) (.leaf 9))) (.leaf 7)))) (.split 3 824633720832 (.split 0 269380848805 (.split 1 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.split 0 211656238346 (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 376582732513 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.leaf 15))) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.leaf 13) (.split 0 240518543575 (.split 1 376582732513 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14)))) (.leaf 11))) (.split 0 211656238346 (.leaf 10) (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (.split 3 687194767360 (.split 0 211656238346 (.leaf 10) (.split 1 401321744138 (.split 2 481036337152 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11))) (.leaf 9))) (.split 2 412316860416 (.split 3 687194767360 (.split 0 211656238346 (.split 1 500277790638 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.leaf 13) (.leaf 13))) (.leaf 11)) (.leaf 10)) (.split 0 211656238346 (.leaf 10) (.leaf 10))) (.split 3 687194767360 (.split 0 211656238346 (.leaf 10) (.leaf 10)) (.leaf 9)))) (.split 1 450799767388 (.split 2 412316860416 (.split 3 687194767360 (.leaf 9) (.split 0 327105459263 (.split 1 401321744138 (.split 2 343597383680 (.split 3 755914244096 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10))) (.split 3 687194767360 (.leaf 9) (.leaf 9))) (.leaf 7))) (.leaf 5)))) (by decide +kernel)
  exact h

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → highDomain4 x → (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1) := leaf_0

end Sphere.Proofs.M728Work.Cert.High80S_3
