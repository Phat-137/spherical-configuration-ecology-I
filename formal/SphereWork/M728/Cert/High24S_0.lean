import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High24S_0

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 24 lamHigh24S tgtHigh24S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh24S_sound tgtHigh24S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.split 0 269380848805 (.leaf 6) (.split 1 252887674388 (.split 2 137438953472 (.split 3 412316860416 (.split 0 327105459263 (.leaf 10) (.leaf 10)) (.split 0 327105459263 (.leaf 10) (.split 1 203409651138 (.split 2 68719476736 (.split 3 481036337152 (.split 0 355967764492 (.leaf 14) (.leaf 14)) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.split 0 355967764492 (.leaf 14) (.leaf 14)) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 103079215104 (.leaf 16) (.leaf 16)))))) (.split 2 68719476736 (.leaf 12) (.leaf 12))))) (.split 3 412316860416 (.split 0 327105459263 (.leaf 10) (.leaf 10)) (.split 0 327105459263 (.split 1 203409651138 (.split 2 206158430208 (.leaf 12) (.split 3 481036337152 (.split 0 298243154034 (.leaf 14) (.leaf 14)) (.split 0 298243154034 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15))))) (.split 2 206158430208 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.leaf 14) (.leaf 14))))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 481036337152 (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.split 2 171798691840 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.leaf 17)))))) (.split 3 481036337152 (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.split 0 341536611877 (.leaf 18) (.leaf 18))))) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 515396075520 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))))))) (.split 2 206158430208 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.split 3 481036337152 (.leaf 13) (.leaf 13))))))) (.leaf 7))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 0 269380848805 (.split 1 252887674388 (.leaf 7) (.leaf 7)) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] ((.split 0 211656238346 (.split 1 203409651138 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.leaf 11)) (.split 1 203409651138 (.leaf 11) (.leaf 11)))) (by decide +kernel)
  exact h

private theorem leaf_3  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.split 3 446676598784 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18)))))) (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 446676598784 (.leaf 17) (.leaf 17))) (.leaf 15))) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21))))))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19))))))))))) (by decide +kernel)
  exact h

private theorem leaf_4  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.split 3 481036337152 (.split 0 240518543575 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 240518543575 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 309237645312 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17)))))) (.split 3 481036337152 (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.split 3 446676598784 (.leaf 17) (.leaf 17)))) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.leaf 20) (.leaf 20))))))) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))))))) (by decide +kernel)
  exact h

private theorem leaf_5  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.leaf 14) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.split 2 309237645312 (.leaf 16) (.leaf 16)))))) (by decide +kernel)
  exact h

private theorem leaf_6  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 481036337152⟩] ((.split 0 240518543575 (.split 1 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14))) (by decide +kernel)
  exact h

private theorem leaf_7  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))))) (.split 3 515396075520 (.split 0 226087390960 (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 0 226087390960 (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22)))))))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.leaf 19) (.leaf 19)) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))))) (by decide +kernel)
  exact h

private theorem leaf_8  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))))) (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)))))) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_9  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8)

private theorem mid_10  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9)

private theorem mid_11  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10)

private theorem mid_12  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_11)

private theorem mid_13  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12)

private theorem mid_14  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13)

private theorem leaf_15  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] ((.split 0 211656238346 (.split 1 203409651138 (.leaf 11) (.leaf 11)) (.leaf 10))) (by decide +kernel)
  exact h

private theorem leaf_16  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 446676598784 (.leaf 17) (.leaf 17)) (.split 3 446676598784 (.leaf 17) (.leaf 17))))) (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 197225085731 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))))) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)))))) (.split 2 481036337152 (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 446676598784 (.split 3 446676598784 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.split 2 429496729600 (.leaf 20) (.leaf 20))))) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.leaf 18)))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18))))))) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_17  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 2 481036337152 (.split 3 481036337152 (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 446676598784 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 515396075520 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.split 2 429496729600 (.leaf 20) (.leaf 20))))) (.split 3 515396075520 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))) (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 515396075520 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))))) (.split 3 481036337152 (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17)))) (.split 1 178670639513 (.leaf 15) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_18  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 481036337152⟩] ((.split 0 240518543575 (.leaf 14) (.leaf 14))) (by decide +kernel)
  exact h

private theorem leaf_19  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.split 0 226087390960 (.split 1 215779156950 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.split 2 429496729600 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 226087390960 (.split 1 215779156950 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22))))))) (.split 3 515396075520 (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))))))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.leaf 20) (.leaf 20))))) (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 240518168575 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))))))) (by decide +kernel)
  exact h

private theorem leaf_20  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 463856467968 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.leaf 17))))) (by decide +kernel)
  exact h

private theorem mid_21  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_19)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20)

private theorem mid_22  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21)

private theorem leaf_23  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17)))) (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_24  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_22)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_23)

private theorem mid_25  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24)

private theorem mid_26  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25)

private theorem mid_27  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26)

private theorem mid_28  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27)

private theorem leaf_29  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 211656238346 (.split 1 302365697638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 0 211656238346 (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18)))) (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))))))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15)))))) (.split 1 302365697638 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.split 1 277626686013 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)))) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 2 343597383680 (.leaf 12) (.leaf 12)))))) (by decide +kernel)
  exact h

private theorem leaf_30  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 211656238346 (.leaf 10) (.leaf 10)) (.split 0 211656238346 (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18)))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.leaf 17)))))) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.split 1 277626686013 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 265257180200 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem mid_31  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30)

private theorem mid_32  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_31)

private theorem leaf_33  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] ((.split 0 327105459263 (.leaf 10) (.leaf 10))) (by decide +kernel)
  exact h

private theorem leaf_34  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.split 3 481036337152 (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.split 2 309237645312 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))) (.split 1 178670639513 (.leaf 15) (.split 2 309237645312 (.split 3 515396075520 (.leaf 17) (.split 0 312674306648 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 312674306648 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))))) (.split 3 481036337152 (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.split 0 283812001419 (.leaf 18) (.leaf 18)) (.split 0 283812001419 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 312674306648 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 312674306648 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))))))))) (by decide +kernel)
  exact h

private theorem leaf_35  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.leaf 18) (.leaf 18)))) (.leaf 15)) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)))) (.leaf 15)) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.leaf 15)))))) (by decide +kernel)
  exact h

private theorem mid_36  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_34)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_35)

private theorem leaf_37  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.leaf 15))) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 309237645312 (.split 3 515396075520 (.leaf 17) (.split 0 341536611877 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 341536611877 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))))) (.split 1 178670639513 (.leaf 15) (.split 2 309237645312 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))))) (.split 3 481036337152 (.split 0 355967764492 (.leaf 14) (.leaf 14)) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 341536611877 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17)))) (.split 1 178670639513 (.leaf 15) (.leaf 15))))) (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_38  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (327105459263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_37)

private theorem mid_39  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_38)

private theorem leaf_40  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 3 412316860416 (.split 0 327105459263 (.leaf 10) (.leaf 10)) (.split 0 327105459263 (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.leaf 18))))) (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))))) (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.split 1 178670639513 (.leaf 15) (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 178670639513 (.leaf 15) (.leaf 15))))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 283812001419 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (.split 1 203409651138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem mid_41  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40)

private theorem leaf_42  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] (.leaf 7) (by decide +kernel)
  exact h

private theorem mid_43  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_41)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42)

private theorem mid_44  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_32)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43)

private theorem mid_45  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44)

private theorem mid_46  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_45)

private theorem leaf_47  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.split 0 269380848805 (.leaf 6) (.leaf 6)))) (by decide +kernel)
  exact h

private theorem leaf_48  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.split 2 412316860416 (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 343597383680 (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 206158430208 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 137438953472 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 481036337152 (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 68719476736 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 481036337152 (.split 3 206158430208 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 206158430208 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_49  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 0 269380848805 (.split 1 450799767388 (.split 2 412316860416 (.split 3 412316860416 (.split 0 211656238346 (.split 1 401321744138 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 0 211656238346 (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14)))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10))) (.split 3 412316860416 (.split 0 211656238346 (.leaf 10) (.leaf 10)) (.split 0 211656238346 (.split 1 401321744138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10)))) (.split 2 412316860416 (.split 3 412316860416 (.split 0 211656238346 (.split 1 500277790638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.split 3 343597383680 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.leaf 10))) (.split 3 412316860416 (.split 0 211656238346 (.split 1 500277790638 (.leaf 11) (.split 2 481036337152 (.split 3 343597383680 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 343597383680 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13)))) (.leaf 10)) (.split 0 211656238346 (.split 1 500277790638 (.split 2 481036337152 (.leaf 12) (.leaf 12)) (.leaf 11)) (.leaf 10))))) (.leaf 6))) (by decide +kernel)
  exact h

private theorem mid_50  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_49)

private theorem mid_51  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_47)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_50)

private theorem mid_52  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → highDomain4 x → (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1) := mid_52

end Sphere.Proofs.M728Work.Cert.High24S_0
