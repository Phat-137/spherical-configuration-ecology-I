import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High80S_0

open FastCheckers SideCover ParamsData Sphere.Work.M728
set_option maxRecDepth 4096

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 80 lamHigh80S tgtHigh80S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh80S_sound tgtHigh80S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨0, 549755813888⟩] ((.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.split 0 269380848805 (.leaf 6) (.split 1 252887674388 (.split 2 137438953472 (.leaf 8) (.split 3 412316860416 (.leaf 9) (.split 0 327105459263 (.leaf 10) (.split 1 203409651138 (.split 2 206158430208 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.split 3 481036337152 (.leaf 13) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15))))) (.leaf 11))))) (.leaf 7))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 274877906944⟩] ((.split 0 269380848805 (.leaf 6) (.leaf 6))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 412316860416⟩] ((.split 0 211656238346 (.leaf 10) (.leaf 10))) (by decide +kernel)
  exact h

private theorem leaf_3  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 532575944704 (.split 0 204440662038 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.leaf 24) (.leaf 24)))) (.split 0 204440662038 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.split 0 208048450192 (.leaf 26) (.leaf 26)) (.leaf 25))))))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.split 1 221963909856 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.leaf 25))))))))))) (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.split 3 532575944704 (.leaf 21) (.split 0 204440662038 (.leaf 22) (.split 1 234333415669 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23))))) (.split 2 395136991232 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.split 0 204440662038 (.leaf 22) (.leaf 22)))))))))))))) (by decide +kernel)
  exact h

private theorem leaf_4  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] ((.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_5  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨412316860416, 549755813888⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem leaf_6  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 481036337152⟩] (.leaf 13) (by decide +kernel)
  exact h

private theorem leaf_7  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨481036337152, 549755813888⟩] ((.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.leaf 18) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem leaf_8  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨481036337152, 515396075520⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨481036337152, 515396075520⟩] (.leaf 17) (by decide +kernel)
  exact h

private theorem leaf_9  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] ((.split 2 395136991232 (.split 3 532575944704 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 218871814653 (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))))) (.split 3 532575944704 (.split 0 218871814653 (.split 1 209594404044 (.split 2 403726925824 (.split 3 523986010112 (.leaf 25) (.leaf 25)) (.split 3 523986010112 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 523986010112 (.leaf 25) (.leaf 25)) (.split 3 523986010112 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 218871814653 (.split 1 209594404044 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.split 1 206502027591 (.leaf 27) (.leaf 27)))) (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.split 1 206502027591 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 206502027591 (.leaf 27) (.leaf 27)) (.split 1 206502027591 (.leaf 27) (.leaf 27)))) (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 206502027591 (.leaf 27) (.leaf 27)) (.leaf 26)))) (.split 2 403726925824 (.split 3 541165879296 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.leaf 26))))))))) (by decide +kernel)
  exact h

private theorem leaf_10  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] ((.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.leaf 26)))) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))))) (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 221963909856 (.split 2 403726925824 (.split 3 541165879296 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.split 0 215264026499 (.leaf 26) (.split 1 218871533403 (.leaf 27) (.leaf 27)))) (.split 3 541165879296 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.split 0 215264026499 (.leaf 26) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.split 1 225056286309 (.leaf 27) (.leaf 27)))))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 545460846592 (.leaf 29) (.leaf 29))) (.split 2 399431958528 (.leaf 28) (.split 3 545460846592 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 545460846592 (.leaf 29) (.leaf 29))) (.leaf 27)))) (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 218871533403 (.split 2 408021893120 (.split 3 545460846592 (.leaf 29) (.leaf 29)) (.split 3 545460846592 (.leaf 29) (.leaf 29))) (.split 2 408021893120 (.split 3 545460846592 (.leaf 29) (.leaf 29)) (.split 3 545460846592 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 408021893120 (.split 3 545460846592 (.leaf 29) (.leaf 29)) (.split 3 545460846592 (.leaf 29) (.leaf 29))) (.leaf 27))))) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25)))))))) (by decide +kernel)
  exact h

private theorem mid_11  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_10)

private theorem leaf_12  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] ((.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25)))))) (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 209594404044 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))))) (.split 1 209594404044 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.leaf 25))))))) (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.leaf 23)) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 221963909856 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.leaf 23)) (.leaf 22)))))) (by decide +kernel)
  exact h

private theorem mid_13  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_11)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_12)

private theorem mid_14  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (515396075520 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13)

private theorem mid_15  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14)

private theorem leaf_16  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] ((.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 234333415669 (.split 2 403726925824 (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.leaf 26)))) (.leaf 23)) (.leaf 22)))) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.leaf 18))))) (by decide +kernel)
  exact h

private theorem mid_17  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_15)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16)

private theorem leaf_18  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 377957122048 (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 395136991232 (.split 3 532575944704 (.leaf 21) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.leaf 19)) (.leaf 18)))) (.leaf 15))) (by decide +kernel)
  exact h

private theorem mid_19  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18)

private theorem mid_20  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19)

private theorem mid_21  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_20)

private theorem mid_22  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21)

private theorem mid_23  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_22)

private theorem mid_24  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23)

private theorem leaf_25  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 412316860416⟩] (.leaf 9) (by decide +kernel)
  exact h

private theorem leaf_26  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 1 203409651138 (.leaf 11) (.split 2 481036337152 (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24))))) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 532575944704 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.split 1 221963909856 (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.leaf 24) (.leaf 24))))) (.split 3 532575944704 (.leaf 21) (.leaf 21)))))) (.split 3 515396075520 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.split 0 204440662038 (.leaf 22) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20))))) (.split 3 515396075520 (.leaf 17) (.leaf 17)))))) (.split 3 481036337152 (.split 0 182793933117 (.leaf 14) (.leaf 14)) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_27  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] (.leaf 11) (by decide +kernel)
  exact h

private theorem leaf_28  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 481036337152⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 481036337152⟩] (.leaf 13) (by decide +kernel)
  exact h

private theorem leaf_29  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨481036337152, 515396075520⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨481036337152, 515396075520⟩] (.leaf 17) (by decide +kernel)
  exact h

private theorem leaf_30  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨515396075520, 549755813888⟩] ((.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 218871814653 (.split 1 209594404044 (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.leaf 25)))))) (.split 3 532575944704 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 438086664192 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)))))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 221963909856 (.split 2 420906795008 (.split 3 541165879296 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.split 0 215264026499 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.split 0 222479602806 (.split 1 218871533403 (.split 2 416611827712 (.split 3 545460846592 (.leaf 29) (.leaf 29)) (.leaf 28)) (.leaf 27)) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24))))) (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 221963909856 (.split 2 438086664192 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22)))))) (by decide +kernel)
  exact h

private theorem leaf_31  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨515396075520, 549755813888⟩] ((.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 541165879296 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 532575944704 (.leaf 21) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem mid_32  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨515396075520, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_31)

private theorem mid_33  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (515396075520 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_32)

private theorem leaf_34  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨481036337152, 549755813888⟩] ((.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 215779156950 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 463856467968 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem mid_35  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_33)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_34)

private theorem leaf_36  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] ((.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 226087390960 (.split 1 240518168575 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.split 0 218871814653 (.split 1 234333415669 (.split 2 420906795008 (.split 3 541165879296 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22))) (.split 3 532575944704 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem mid_37  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_36)

private theorem leaf_38  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] ((.split 1 228148662763 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 254949696190 (.split 1 215779156950 (.split 2 429496729600 (.split 3 532575944704 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.leaf 15))) (by decide +kernel)
  exact h

private theorem mid_39  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨481036337152, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_38)

private theorem mid_40  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_28)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39)

private theorem leaf_41  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨412316860416, 549755813888⟩] ((.split 3 481036337152 (.leaf 13) (.split 0 240518543575 (.split 1 228148662763 (.split 2 515396075520 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)))) (by decide +kernel)
  exact h

private theorem mid_42  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_40)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_41)

private theorem mid_43  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_27)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_42)

private theorem mid_44  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨412316860416, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43)

private theorem mid_45  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_44)

private theorem mid_46  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_45)

private theorem leaf_47  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 2 412316860416 (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19))))) (.split 2 377957122048 (.leaf 16) (.split 3 515396075520 (.leaf 17) (.leaf 17))))))) (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14))))) (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 302365697638 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.split 0 197225085731 (.leaf 18) (.leaf 18))) (.split 3 515396075520 (.leaf 17) (.leaf 17))) (.split 2 446676598784 (.split 3 515396075520 (.leaf 17) (.leaf 17)) (.leaf 16))))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13)))) (.leaf 10))))) (by decide +kernel)
  exact h

private theorem mid_48  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_47)

private theorem leaf_49  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] ((.split 1 252887674388 (.split 2 412316860416 (.split 3 412316860416 (.leaf 9) (.split 0 327105459263 (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 0 298243154034 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.leaf 15)))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.split 1 203409651138 (.split 2 343597383680 (.split 3 481036337152 (.leaf 13) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 3 481036337152 (.leaf 13) (.leaf 13))) (.leaf 11)))) (.split 3 412316860416 (.leaf 9) (.split 0 327105459263 (.split 1 203409651138 (.leaf 11) (.leaf 11)) (.split 1 203409651138 (.leaf 11) (.leaf 11))))) (.leaf 7))) (by decide +kernel)
  exact h

private theorem mid_50  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨274877906944, 549755813888⟩] x → P x := by
  refine split_box (0 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_48)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_49)

private theorem mid_51  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (3 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_50)

private theorem mid_52  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (2 : Fin 4) (274877906944 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51)

private theorem leaf_53  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨351843720888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] ((.split 2 274877906944 (.split 3 274877906944 (.split 0 269380848805 (.leaf 6) (.leaf 6)) (.split 0 269380848805 (.leaf 6) (.leaf 6))) (.split 3 274877906944 (.split 0 269380848805 (.split 1 450799767388 (.leaf 7) (.leaf 7)) (.leaf 6)) (.split 0 269380848805 (.split 1 450799767388 (.split 2 412316860416 (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 401321744138 (.split 2 343597383680 (.leaf 12) (.split 3 481036337152 (.leaf 13) (.split 0 182793933117 (.leaf 14) (.leaf 14)))) (.leaf 11)) (.leaf 10))) (.split 3 412316860416 (.leaf 9) (.split 0 211656238346 (.split 1 401321744138 (.split 2 481036337152 (.split 3 481036337152 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)))) (.leaf 7)) (.leaf 6))))) (by decide +kernel)
  exact h

private theorem mid_54  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → P x := by
  refine split_box (1 : Fin 4) (351843720888 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_53)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩, ⟨0, 549755813888⟩, ⟨0, 549755813888⟩] x → highDomain4 x → (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1) := mid_54

end Sphere.Proofs.M728Work.Cert.High80S_0
