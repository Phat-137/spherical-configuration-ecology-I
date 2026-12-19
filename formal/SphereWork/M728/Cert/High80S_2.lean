import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High80S_2

open FastCheckers SideCover ParamsData Sphere.Work.M728
set_option maxRecDepth 4096

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 80 lamHigh80S tgtHigh80S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh80S_sound tgtHigh80S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.leaf 24) (.leaf 24)))) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.leaf 24) (.leaf 24)))) (.leaf 21))))) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.split 1 234333415669 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.leaf 24) (.leaf 24)))) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.split 1 246702921481 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21))))) (.leaf 17))))) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] (.leaf 11) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem leaf_3  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] (.leaf 16) (by decide +kernel)
  exact h

private theorem leaf_4  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] ((.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))))))) (.split 0 218871814653 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))))))) (by decide +kernel)
  exact h

private theorem leaf_5  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.split 3 558345748480 (.split 0 215264026499 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28)))) (.split 0 215264026499 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))))) (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.split 0 215264026499 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27)))))) (.split 1 209594404044 (.split 2 403726925824 (.split 3 558345748480 (.split 0 222479602806 (.leaf 26) (.split 1 206502027591 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))) (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28)))) (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))) (.split 1 212686780497 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))))) (.split 3 558345748480 (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.split 2 408021893120 (.leaf 28) (.leaf 28)))) (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.leaf 27))))))) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25))))))) (by decide +kernel)
  exact h

private theorem mid_6  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (2 : Fin 4) (395136991232 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)

private theorem leaf_7  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] ((.split 3 566935683072 (.split 0 218871814653 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.split 1 221963909856 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.leaf 24)))))) (by decide +kernel)
  exact h

private theorem leaf_8  : ∀ x, inBox ![⟨211656238346, 218871814653⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 218871814653⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] ((.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.leaf 28)) (.split 2 399431958528 (.leaf 28) (.leaf 28)))) (.split 0 215264026499 (.leaf 26) (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.leaf 28)) (.split 2 399431958528 (.leaf 28) (.leaf 28))))) (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.split 1 218871533403 (.leaf 27) (.leaf 27))) (.split 0 215264026499 (.leaf 26) (.leaf 26)))) (.split 2 403726925824 (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.split 1 225056286309 (.leaf 27) (.leaf 27))) (.split 0 215264026499 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25))))) (by decide +kernel)
  exact h

private theorem leaf_9  : ∀ x, inBox ![⟨218871814653, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨218871814653, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] ((.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.split 0 222479602806 (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))))) (.split 0 222479602806 (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.leaf 28)) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.split 0 222479602806 (.split 1 218871533403 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))))) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.split 0 222479602806 (.split 1 225056286309 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.leaf 27)) (.split 1 225056286309 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.leaf 27))) (.split 0 222479602806 (.leaf 26) (.split 1 225056286309 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.split 0 222479602806 (.split 1 225056286309 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.leaf 27)) (.split 1 225056286309 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.leaf 27))) (.split 0 222479602806 (.leaf 26) (.split 1 225056286309 (.leaf 27) (.leaf 27))))))) (by decide +kernel)
  exact h

private theorem mid_10  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  refine split_box (0 : Fin 4) (218871814653 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9)

private theorem leaf_11  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨566935683072, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨566935683072, 584115552256⟩] ((.split 0 218871814653 (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))))) (by decide +kernel)
  exact h

private theorem mid_12  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (3 : Fin 4) (566935683072 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11)

private theorem mid_13  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (2 : Fin 4) (395136991232 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12)

private theorem mid_14  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13)

private theorem leaf_15  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.split 0 229695179113 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25)))))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.split 2 403726925824 (.split 3 558345748480 (.split 0 229695179113 (.split 1 206502027591 (.leaf 27) (.leaf 27)) (.split 1 206502027591 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26))) (.split 3 558345748480 (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26))))) (.split 1 209594404044 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 575525617664 (.split 0 229695179113 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26)) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))))))) (by decide +kernel)
  exact h

private theorem leaf_16  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 395136991232⟩, ⟨549755813888, 584115552256⟩] ((.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.split 0 229695179113 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.split 1 225056286309 (.leaf 27) (.leaf 27))))))) (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24)))))) (by decide +kernel)
  exact h

private theorem leaf_17  : ∀ x, inBox ![⟨226087390960, 233302967267⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 233302967267⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] ((.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.split 0 229695179113 (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 399431958528 (.leaf 28) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 399431958528 (.leaf 28) (.leaf 28)))) (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))) (.split 1 218871533403 (.leaf 27) (.split 2 399431958528 (.leaf 28) (.leaf 28))))) (.split 3 558345748480 (.split 0 229695179113 (.split 1 218871533403 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29))) (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.split 3 554050781184 (.leaf 29) (.leaf 29)))) (.split 1 218871533403 (.split 2 408021893120 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.leaf 28)) (.split 2 408021893120 (.leaf 28) (.leaf 28)))) (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.split 2 408021893120 (.leaf 28) (.leaf 28))) (.split 1 218871533403 (.leaf 27) (.split 2 408021893120 (.leaf 28) (.leaf 28)))))) (.split 2 403726925824 (.split 3 558345748480 (.split 0 229695179113 (.split 1 225056286309 (.split 2 399431958528 (.leaf 28) (.leaf 28)) (.leaf 27)) (.leaf 26)) (.split 0 229695179113 (.split 1 225056286309 (.split 2 399431958528 (.leaf 28) (.leaf 28)) (.leaf 27)) (.split 1 225056286309 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.split 0 229695179113 (.split 1 225056286309 (.split 2 408021893120 (.leaf 28) (.leaf 28)) (.leaf 27)) (.leaf 26)) (.split 0 229695179113 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.split 1 225056286309 (.leaf 27) (.leaf 27))))))) (by decide +kernel)
  exact h

private theorem leaf_18  : ∀ x, inBox ![⟨233302967267, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨233302967267, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] ((.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 236910755421 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.split 1 225056286309 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.leaf 26)))))) (by decide +kernel)
  exact h

private theorem mid_19  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 566935683072⟩] x → P x := by
  refine split_box (0 : Fin 4) (233302967267 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_17)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18)

private theorem leaf_20  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨566935683072, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨566935683072, 584115552256⟩] ((.split 0 233302967267 (.leaf 22) (.leaf 22))) (by decide +kernel)
  exact h

private theorem mid_21  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨395136991232, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (3 : Fin 4) (566935683072 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20)

private theorem mid_22  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (2 : Fin 4) (395136991232 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21)

private theorem mid_23  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_22)

private theorem mid_24  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_14)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_23)

private theorem leaf_25  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 226087390960 (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.leaf 20)) (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_26  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_24)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_25)

private theorem mid_27  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_26)

private theorem leaf_28  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] (.leaf 16) (by decide +kernel)
  exact h

private theorem leaf_29  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨228148662763, 240518168575⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨228148662763, 240518168575⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 218871814653 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.leaf 22) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 218871814653 (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.split 0 222479602806 (.split 1 231241039216 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.split 1 231241039216 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.split 0 222479602806 (.split 1 231241039216 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.split 1 231241039216 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.leaf 26)))))) (.split 0 218871814653 (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22))))) (by decide +kernel)
  exact h

private theorem leaf_30  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨240518168575, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨240518168575, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 218871814653 (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 0 218871814653 (.leaf 22) (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 218871814653 (.split 1 246702921481 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 246702921481 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.leaf 21)))) (by decide +kernel)
  exact h

private theorem mid_31  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (240518168575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30)

private theorem leaf_32  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨228148662763, 240518168575⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨228148662763, 240518168575⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26)))) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.split 0 233302967267 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.split 1 231241039216 (.leaf 27) (.leaf 27)) (.split 1 231241039216 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.split 1 231241039216 (.leaf 27) (.leaf 27)) (.leaf 26)))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.split 0 233302967267 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))))) (by decide +kernel)
  exact h

private theorem leaf_33  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨240518168575, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨240518168575, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.split 1 246702921481 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 246702921481 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)))))) (by decide +kernel)
  exact h

private theorem mid_34  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (240518168575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_32)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_33)

private theorem mid_35  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_31)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_34)

private theorem leaf_36  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 226087390960 (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.leaf 20)) (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.split 1 246702921481 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 246702921481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_37  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_36)

private theorem mid_38  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_28)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37)

private theorem mid_39  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_38)

private theorem leaf_40  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.split 0 247734119882 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24)))) (.split 0 247734119882 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24)))))) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.split 0 247734119882 (.leaf 22) (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.leaf 23)))))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.leaf 24)))))) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 369367187456 (.leaf 24) (.leaf 24)))))))) (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24)))) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 262165272497 (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.leaf 24)))) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem leaf_41  : ∀ x, inBox ![⟨240518543575, 254949696190⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 254949696190⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.split 0 244126331728 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 247734119882 (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 209594404044 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.split 3 558345748480 (.split 0 244126331728 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23)))))) (by decide +kernel)
  exact h

private theorem leaf_42  : ∀ x, inBox ![⟨240518543575, 254949696190⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 254949696190⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.split 0 244126331728 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.split 0 247734119882 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.split 0 244126331728 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.split 0 251341908036 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 244126331728 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.leaf 25) (.split 0 244126331728 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.leaf 26)))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.split 0 247734119882 (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.split 3 575525617664 (.split 0 244126331728 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.split 0 251341908036 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))))) (by decide +kernel)
  exact h

private theorem mid_43  : ∀ x, inBox ![⟨240518543575, 254949696190⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_41)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42)

private theorem leaf_44  : ∀ x, inBox ![⟨254949696190, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨254949696190, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 395136991232 (.split 3 566935683072 (.split 0 262165272497 (.split 1 209594404044 (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 386547056640 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))) (.split 3 566935683072 (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 221963909856 (.split 2 386547056640 (.split 3 575525617664 (.split 0 258557484343 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.split 0 258557484343 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.split 0 265773060651 (.leaf 26) (.leaf 26))) (.split 3 575525617664 (.leaf 25) (.split 0 265773060651 (.leaf 26) (.leaf 26)))) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))))))) (by decide +kernel)
  exact h

private theorem mid_45  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (254949696190 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_43)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_44)

private theorem leaf_46  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 254949696190 (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.leaf 21)) (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21))) (.leaf 19)) (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.split 0 262165272497 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21))) (.leaf 19)))) (by decide +kernel)
  exact h

private theorem mid_47  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_45)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_46)

private theorem mid_48  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_40)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47)

private theorem leaf_49  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.leaf 22) (.leaf 22)))) (.leaf 19))) (.split 0 254949696190 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 262165272497 (.split 1 234333415669 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 234333415669 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem leaf_50  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.split 1 234333415669 (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 234333415669 (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 0 254949696190 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.split 0 262165272497 (.split 1 234333415669 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 386547056640 (.split 3 592705486848 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem mid_51  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_49)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50)

private theorem mid_52  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_48)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51)

private theorem mid_53  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_39)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_52)

private theorem leaf_54  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] ((.split 0 240518543575 (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_55  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_53)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_54)

private theorem mid_56  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_55)

private theorem mid_57  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_56)

private theorem mid_58  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_57)

private theorem leaf_59  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 211656238346 (.leaf 10) (.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_60  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_58)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_59)

private theorem leaf_61  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] (.leaf 10) (by decide +kernel)
  exact h

private theorem leaf_62  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] (.leaf 11) (by decide +kernel)
  exact h

private theorem leaf_63  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.split 0 215264026499 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26)) (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.leaf 26))) (.leaf 24)))) (.split 0 218871814653 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.split 0 215264026499 (.leaf 26) (.leaf 26))) (.leaf 24)) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.split 0 222479602806 (.split 1 218871533403 (.split 2 416611827712 (.leaf 28) (.leaf 28)) (.split 2 416611827712 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.leaf 28))) (.split 1 218871533403 (.split 2 416611827712 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.leaf 28)) (.split 2 416611827712 (.split 3 554050781184 (.leaf 29) (.leaf 29)) (.leaf 28)))) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.split 3 558345748480 (.split 0 222479602806 (.split 1 225056286309 (.split 2 416611827712 (.leaf 28) (.leaf 28)) (.leaf 27)) (.split 1 225056286309 (.leaf 27) (.leaf 27))) (.split 0 222479602806 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.leaf 22) (.leaf 22))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem leaf_64  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem mid_65  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_63)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_64)

private theorem leaf_66  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨584115552256, 618475290624⟩] (.leaf 17) (by decide +kernel)
  exact h

private theorem mid_67  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_65)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_66)

private theorem leaf_68  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] (.leaf 16) (by decide +kernel)
  exact h

private theorem mid_69  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_67)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_68)

private theorem leaf_70  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 2 446676598784 (.split 3 584115552256 (.split 0 226087390960 (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.leaf 21)) (.leaf 20)) (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 246702921481 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.split 0 233302967267 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)))) (.leaf 17)) (.leaf 16))) (by decide +kernel)
  exact h

private theorem mid_71  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_69)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_70)

private theorem leaf_72  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 1 228148662763 (.leaf 15) (.split 2 446676598784 (.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (by decide +kernel)
  exact h

private theorem mid_73  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_71)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_72)

private theorem leaf_74  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨618475290624, 687194767360⟩] (.leaf 13) (by decide +kernel)
  exact h

private theorem mid_75  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_73)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_74)

private theorem leaf_76  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem mid_77  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_75)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_76)

private theorem mid_78  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_62)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_77)

private theorem mid_79  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_61)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_78)

private theorem leaf_80  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] (.leaf 9) (by decide +kernel)
  exact h

private theorem mid_81  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_79)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_80)

private theorem mid_82  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_60)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_81)

private theorem leaf_83  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20)))) (.leaf 17))))) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_84  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem leaf_85  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 226087390960 (.split 1 265257180200 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 218871814653 (.leaf 22) (.split 1 259072427294 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)))) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.split 0 218871814653 (.leaf 22) (.split 1 259072427294 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.split 0 218871814653 (.split 1 271441933106 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22))))) (.split 1 265257180200 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 0 226087390960 (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 265257180200 (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 226087390960 (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 226087390960 (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 289996191825 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))))))) (by decide +kernel)
  exact h

private theorem leaf_86  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 1 277626686013 (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.split 0 254949696190 (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.leaf 19)))) (.split 3 584115552256 (.leaf 17) (.split 0 254949696190 (.split 1 265257180200 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 265257180200 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))))) (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (by decide +kernel)
  exact h

private theorem mid_87  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_85)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_86)

private theorem leaf_88  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] ((.split 0 240518543575 (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_89  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_87)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_88)

private theorem mid_90  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_84)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_89)

private theorem leaf_91  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨302365697638, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨302365697638, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 240518543575 (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.split 0 226087390960 (.split 1 314735203450 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)))) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 0 240518543575 (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem mid_92  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (302365697638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_90)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_91)

private theorem mid_93  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_83)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_92)

private theorem leaf_94  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 211656238346 (.leaf 10) (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_95  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_93)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_94)

private theorem leaf_96  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 211656238346 (.leaf 10) (.split 1 302365697638 (.split 2 481036337152 (.split 3 618475290624 (.split 0 240518543575 (.split 1 277626686013 (.split 2 446676598784 (.split 3 584115552256 (.split 0 226087390960 (.split 1 265257180200 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 277626686013 (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 618475290624 (.split 0 240518543575 (.split 1 327104709263 (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (.leaf 9))) (by decide +kernel)
  exact h

private theorem mid_97  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_95)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_96)

private theorem mid_98  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_82)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_97)

private theorem leaf_99  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] (.leaf 11) (by decide +kernel)
  exact h

private theorem leaf_100  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 618475290624⟩] ((.split 0 298243154034 (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 584115552256 (.split 0 283812001419 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 309237645312 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17)))) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 584115552256 (.split 0 312674306648 (.split 1 215779156950 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 312674306648 (.split 1 215779156950 (.split 2 326417514496 (.leaf 20) (.split 3 601295421440 (.split 0 305458730341 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 305458730341 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 335007449088 (.leaf 24) (.leaf 24)))))) (.split 2 326417514496 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.split 0 305458730341 (.leaf 22) (.leaf 22))))) (.split 1 215779156950 (.split 2 326417514496 (.split 3 601295421440 (.leaf 21) (.split 0 319889882955 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.split 0 319889882955 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 319889882955 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.split 2 335007449088 (.leaf 24) (.leaf 24)))))) (.split 2 326417514496 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (.split 2 309237645312 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.split 0 312674306648 (.leaf 18) (.leaf 18))))))) (by decide +kernel)
  exact h

private theorem leaf_101  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] ((.split 0 298243154034 (.leaf 14) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.split 3 652835028992 (.split 0 312674306648 (.split 1 215779156950 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.split 2 326417514496 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 326417514496 (.leaf 20) (.split 3 635655159808 (.split 0 319889882955 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 319889882955 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 326417514496 (.leaf 20) (.split 3 635655159808 (.split 0 319889882955 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.split 1 221963909856 (.split 2 335007449088 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 0 319889882955 (.leaf 22) (.leaf 22)))))) (.split 0 312674306648 (.leaf 18) (.split 1 215779156950 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.split 2 326417514496 (.leaf 20) (.leaf 20)))))) (.split 2 309237645312 (.leaf 16) (.split 3 652835028992 (.split 0 312674306648 (.split 1 240518168575 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.split 2 326417514496 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 326417514496 (.leaf 20) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 0 312674306648 (.leaf 18) (.split 1 240518168575 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.split 2 326417514496 (.leaf 20) (.leaf 20))))))))) (by decide +kernel)
  exact h

private theorem mid_102  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_100)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_101)

private theorem leaf_103  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 584115552256⟩] ((.split 0 283812001419 (.split 1 215779156950 (.split 2 360777252864 (.split 3 566935683072 (.leaf 21) (.split 0 276596425112 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.split 0 276596425112 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 276596425112 (.split 1 209594404044 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))))))) (.split 2 360777252864 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.split 0 276596425112 (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.leaf 23)) (.leaf 22))))) (.split 1 215779156950 (.split 2 360777252864 (.split 3 566935683072 (.leaf 21) (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.leaf 19)))) (by decide +kernel)
  exact h

private theorem leaf_104  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨584115552256, 618475290624⟩] ((.split 0 283812001419 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 276596425112 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 276596425112 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 276596425112 (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.split 2 369367187456 (.leaf 24) (.split 3 592705486848 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.split 3 592705486848 (.leaf 25) (.leaf 25))) (.split 2 369367187456 (.leaf 24) (.leaf 24)))) (.split 0 276596425112 (.split 1 221963909856 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22))))) (.split 1 215779156950 (.split 2 360777252864 (.split 3 601295421440 (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.split 2 352187318272 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 0 291027577726 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 601295421440 (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.leaf 22)) (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 360777252864 (.split 3 601295421440 (.split 0 291027577726 (.split 1 221963909856 (.split 2 352187318272 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.split 0 291027577726 (.leaf 22) (.split 1 221963909856 (.split 2 352187318272 (.leaf 24) (.leaf 24)) (.split 2 352187318272 (.leaf 24) (.leaf 24))))) (.split 3 601295421440 (.split 0 291027577726 (.split 1 221963909856 (.split 2 369367187456 (.split 3 592705486848 (.leaf 25) (.leaf 25)) (.split 3 592705486848 (.leaf 25) (.leaf 25))) (.leaf 23)) (.leaf 22)) (.split 0 291027577726 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.split 1 221963909856 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))))))))) (by decide +kernel)
  exact h

private theorem mid_105  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_103)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_104)

private theorem leaf_106  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 283812001419 (.split 1 215779156950 (.split 2 395136991232 (.split 3 566935683072 (.split 0 276596425112 (.leaf 22) (.leaf 22)) (.split 0 276596425112 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))))) (.split 3 566935683072 (.leaf 21) (.split 0 276596425112 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 276596425112 (.split 1 221963909856 (.split 2 386547056640 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 0 283812001419 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 291027577726 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.split 0 291027577726 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.split 0 291027577726 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem mid_107  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_105)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_106)

private theorem leaf_108  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 298243154034⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.split 0 283812001419 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 276596425112 (.split 1 234333415669 (.split 2 369367187456 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.split 0 276596425112 (.leaf 22) (.split 1 234333415669 (.leaf 23) (.leaf 23))))) (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 360777252864 (.split 3 601295421440 (.leaf 21) (.split 0 291027577726 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.split 0 291027577726 (.leaf 22) (.leaf 22)))) (.leaf 19)))) (.split 3 584115552256 (.leaf 17) (.split 0 283812001419 (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)))))) (by decide +kernel)
  exact h

private theorem mid_109  : ∀ x, inBox ![⟨269380848805, 298243154034⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_107)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_108)

private theorem leaf_110  : ∀ x, inBox ![⟨298243154034, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨298243154034, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 1 228148662763 (.split 2 377957122048 (.split 3 584115552256 (.split 0 312674306648 (.split 1 215779156950 (.split 2 360777252864 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 312674306648 (.split 1 215779156950 (.split 2 360777252864 (.split 3 601295421440 (.split 0 305458730341 (.split 1 209594404044 (.leaf 23) (.split 2 352187318272 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 305458730341 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 601295421440 (.split 0 305458730341 (.split 1 209594404044 (.leaf 23) (.split 2 369367187456 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 305458730341 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.split 2 360777252864 (.split 3 601295421440 (.leaf 21) (.split 0 305458730341 (.split 1 221963909856 (.split 2 352187318272 (.leaf 24) (.split 3 609885356032 (.leaf 25) (.leaf 25))) (.leaf 23)) (.split 1 221963909856 (.split 2 352187318272 (.leaf 24) (.leaf 24)) (.leaf 23)))) (.split 3 601295421440 (.leaf 21) (.split 0 305458730341 (.split 1 221963909856 (.split 2 369367187456 (.split 3 609885356032 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.leaf 22))))) (.split 1 215779156950 (.split 2 360777252864 (.split 3 601295421440 (.split 0 319889882955 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 319889882955 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 601295421440 (.leaf 21) (.split 0 319889882955 (.leaf 22) (.leaf 22)))) (.split 2 360777252864 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))))) (.split 3 584115552256 (.leaf 17) (.split 0 312674306648 (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 305458730341 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))))) (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)))) (by decide +kernel)
  exact h

private theorem mid_111  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (298243154034 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_109)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_110)

private theorem leaf_112  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] ((.split 0 298243154034 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.split 2 377957122048 (.split 3 652835028992 (.split 0 312674306648 (.split 1 240518168575 (.split 2 360777252864 (.split 3 635655159808 (.split 0 305458730341 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.split 2 360777252864 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 240518168575 (.split 2 360777252864 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))) (.leaf 17)) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_113  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_111)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_112)

private theorem mid_114  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_102)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_113)

private theorem mid_115  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_99)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_114)

private theorem leaf_116  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] (.leaf 11) (by decide +kernel)
  exact h

private theorem leaf_117  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 618475290624⟩] ((.split 0 355967764492 (.split 1 228148662763 (.split 2 309237645312 (.split 3 584115552256 (.leaf 17) (.split 0 341536611877 (.split 1 215779156950 (.split 2 292057776128 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.leaf 19)) (.split 1 215779156950 (.split 2 292057776128 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.split 3 584115552256 (.leaf 17) (.split 0 341536611877 (.split 1 215779156950 (.split 2 326417514496 (.split 3 601295421440 (.leaf 21) (.split 0 334321035570 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.split 0 334321035570 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.leaf 19)) (.leaf 18)))) (.leaf 15)) (.leaf 14))) (by decide +kernel)
  exact h

private theorem leaf_118  : ∀ x, inBox ![⟨327105459263, 355967764492⟩, ⟨203409651138, 228148662763⟩, ⟨274877906944, 309237645312⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 355967764492⟩, ⟨203409651138, 228148662763⟩, ⟨274877906944, 309237645312⟩, ⟨618475290624, 687194767360⟩] ((.split 3 652835028992 (.split 0 341536611877 (.split 1 215779156950 (.split 2 292057776128 (.leaf 20) (.split 3 635655159808 (.split 0 334321035570 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 292057776128 (.leaf 20) (.split 3 635655159808 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 292057776128 (.split 3 635655159808 (.split 0 348752188184 (.leaf 22) (.leaf 22)) (.split 0 348752188184 (.leaf 22) (.leaf 22))) (.split 3 635655159808 (.split 0 348752188184 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 292057776128 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.split 3 635655159808 (.leaf 21) (.split 0 348752188184 (.leaf 22) (.leaf 22)))))) (.split 0 341536611877 (.leaf 18) (.split 1 215779156950 (.split 2 292057776128 (.leaf 20) (.split 3 670014898176 (.split 0 348752188184 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 348752188184 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 292057776128 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.split 3 670014898176 (.split 0 348752188184 (.leaf 22) (.split 1 221963909856 (.split 2 300647710720 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 0 348752188184 (.leaf 22) (.leaf 22)))))))) (by decide +kernel)
  exact h

private theorem leaf_119  : ∀ x, inBox ![⟨327105459263, 355967764492⟩, ⟨203409651138, 228148662763⟩, ⟨309237645312, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 355967764492⟩, ⟨203409651138, 228148662763⟩, ⟨309237645312, 343597383680⟩, ⟨618475290624, 687194767360⟩] ((.split 3 652835028992 (.split 0 341536611877 (.split 1 215779156950 (.split 2 326417514496 (.split 3 635655159808 (.leaf 21) (.split 0 334321035570 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.split 2 326417514496 (.split 3 635655159808 (.split 0 334321035570 (.leaf 22) (.leaf 22)) (.split 0 334321035570 (.leaf 22) (.split 1 221963909856 (.split 2 317827579904 (.leaf 24) (.leaf 24)) (.leaf 23)))) (.split 3 635655159808 (.leaf 21) (.split 0 334321035570 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 1 215779156950 (.split 2 326417514496 (.split 3 635655159808 (.split 0 348752188184 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 635655159808 (.split 0 348752188184 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21))) (.split 2 326417514496 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.split 3 635655159808 (.leaf 21) (.leaf 21))))) (.leaf 17))) (by decide +kernel)
  exact h

private theorem mid_120  : ∀ x, inBox ![⟨327105459263, 355967764492⟩, ⟨203409651138, 228148662763⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (309237645312 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_118)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_119)

private theorem leaf_121  : ∀ x, inBox ![⟨327105459263, 355967764492⟩, ⟨228148662763, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 355967764492⟩, ⟨228148662763, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] ((.split 2 309237645312 (.split 3 652835028992 (.split 0 341536611877 (.leaf 18) (.leaf 18)) (.split 0 341536611877 (.leaf 18) (.split 1 240518168575 (.split 2 292057776128 (.leaf 20) (.split 3 670014898176 (.leaf 21) (.leaf 21))) (.leaf 19)))) (.split 3 652835028992 (.split 0 341536611877 (.split 1 240518168575 (.split 2 326417514496 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 341536611877 (.split 1 240518168575 (.split 2 326417514496 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 326417514496 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 326417514496 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)))))) (by decide +kernel)
  exact h

private theorem mid_122  : ∀ x, inBox ![⟨327105459263, 355967764492⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_120)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_121)

private theorem leaf_123  : ∀ x, inBox ![⟨355967764492, 384830069722⟩, ⟨203409651138, 228148662763⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨355967764492, 384830069722⟩, ⟨203409651138, 228148662763⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] ((.split 2 309237645312 (.split 3 652835028992 (.split 0 370398917107 (.split 1 215779156950 (.split 2 292057776128 (.split 3 635655159808 (.leaf 21) (.split 0 363183340799 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 635655159808 (.leaf 21) (.split 0 363183340799 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.leaf 19)) (.split 1 215779156950 (.split 2 292057776128 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))) (.split 0 370398917107 (.split 1 215779156950 (.split 2 292057776128 (.split 3 670014898176 (.leaf 21) (.split 0 363183340799 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 670014898176 (.leaf 21) (.leaf 21))) (.split 2 292057776128 (.split 3 670014898176 (.split 0 363183340799 (.leaf 22) (.leaf 22)) (.split 0 363183340799 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.split 1 221963909856 (.split 2 283467841536 (.leaf 24) (.leaf 24)) (.leaf 23)))) (.split 3 670014898176 (.leaf 21) (.split 0 363183340799 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 1 215779156950 (.split 2 292057776128 (.split 3 670014898176 (.split 0 377614493414 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 670014898176 (.split 0 377614493414 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21))) (.split 2 292057776128 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20))))) (.split 3 652835028992 (.split 0 370398917107 (.split 1 215779156950 (.split 2 326417514496 (.split 3 635655159808 (.leaf 21) (.split 0 363183340799 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 635655159808 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18)) (.split 0 370398917107 (.split 1 215779156950 (.split 2 326417514496 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 326417514496 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 326417514496 (.split 3 670014898176 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)))))) (by decide +kernel)
  exact h

private theorem leaf_124  : ∀ x, inBox ![⟨355967764492, 384830069722⟩, ⟨228148662763, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨355967764492, 384830069722⟩, ⟨228148662763, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] ((.split 2 309237645312 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16))) (by decide +kernel)
  exact h

private theorem mid_125  : ∀ x, inBox ![⟨355967764492, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_123)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_124)

private theorem mid_126  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (355967764492 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_122)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_125)

private theorem mid_127  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_117)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_126)

private theorem leaf_128  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 355967764492 (.split 1 228148662763 (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.split 0 341536611877 (.split 1 215779156950 (.split 2 360777252864 (.split 3 601295421440 (.leaf 21) (.split 0 334321035570 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14)) (.split 0 355967764492 (.split 1 228148662763 (.split 2 377957122048 (.split 3 652835028992 (.split 0 341536611877 (.split 1 215779156950 (.split 2 360777252864 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 360777252864 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.split 3 635655159808 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 228148662763 (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (by decide +kernel)
  exact h

private theorem mid_129  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_127)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_128)

private theorem mid_130  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_116)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_129)

private theorem mid_131  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (327105459263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_115)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_130)

private theorem leaf_132  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 327105459263 (.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.split 3 755914244096 (.split 0 298243154034 (.leaf 14) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.leaf 16)) (.split 2 309237645312 (.leaf 16) (.leaf 16)))) (.leaf 13)) (.leaf 12))) (.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.split 3 755914244096 (.split 0 355967764492 (.split 1 228148662763 (.split 2 309237645312 (.split 3 721554505728 (.split 0 341536611877 (.leaf 18) (.split 1 215779156950 (.split 2 292057776128 (.leaf 20) (.leaf 20)) (.split 2 292057776128 (.leaf 20) (.leaf 20)))) (.leaf 17)) (.leaf 16)) (.split 2 309237645312 (.split 3 721554505728 (.split 0 341536611877 (.leaf 18) (.split 1 240518168575 (.split 2 292057776128 (.leaf 20) (.leaf 20)) (.leaf 19))) (.leaf 17)) (.leaf 16))) (.split 1 228148662763 (.split 2 309237645312 (.leaf 16) (.leaf 16)) (.split 2 309237645312 (.split 3 721554505728 (.split 0 370398917107 (.split 1 240518168575 (.split 2 292057776128 (.split 3 704374636544 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_133  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_131)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_132)

private theorem leaf_134  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 327105459263 (.split 1 203409651138 (.leaf 11) (.split 2 481036337152 (.split 3 618475290624 (.split 0 298243154034 (.split 1 228148662763 (.split 2 446676598784 (.split 3 584115552256 (.split 0 283812001419 (.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 228148662763 (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.leaf 13)) (.leaf 12))) (.split 1 203409651138 (.leaf 11) (.split 2 481036337152 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12)))) (.leaf 9))) (by decide +kernel)
  exact h

private theorem mid_135  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_133)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_134)

private theorem leaf_136  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 327105459263 (.split 1 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.split 0 298243154034 (.leaf 14) (.leaf 14)) (.split 0 298243154034 (.leaf 14) (.split 1 277626686013 (.split 2 309237645312 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.split 0 312674306648 (.leaf 18) (.leaf 18)))) (.leaf 15)))) (.split 3 618475290624 (.split 0 298243154034 (.split 1 277626686013 (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.split 0 298243154034 (.split 1 277626686013 (.split 2 377957122048 (.split 3 652835028992 (.split 0 283812001419 (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16))) (.split 1 277626686013 (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))))) (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.split 0 298243154034 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13)))) (.split 1 302365697638 (.split 2 343597383680 (.split 3 618475290624 (.leaf 13) (.split 0 355967764492 (.split 1 277626686013 (.split 2 309237645312 (.leaf 16) (.leaf 16)) (.leaf 15)) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.leaf 13))) (.leaf 11))) (.split 0 327105459263 (.split 1 302365697638 (.split 2 343597383680 (.split 3 755914244096 (.split 0 298243154034 (.leaf 14) (.split 1 277626686013 (.split 2 309237645312 (.leaf 16) (.leaf 16)) (.split 2 309237645312 (.leaf 16) (.leaf 16)))) (.leaf 13)) (.leaf 12)) (.split 2 343597383680 (.split 3 755914244096 (.split 0 298243154034 (.leaf 14) (.leaf 14)) (.leaf 13)) (.leaf 12))) (.split 1 302365697638 (.split 2 343597383680 (.split 3 755914244096 (.split 0 355967764492 (.split 1 277626686013 (.split 2 309237645312 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.leaf 12)) (.leaf 11))))) (by decide +kernel)
  exact h

private theorem leaf_137  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 327105459263 (.split 1 302365697638 (.split 2 481036337152 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.leaf 12)) (.leaf 11)) (.leaf 10)) (.leaf 9))) (by decide +kernel)
  exact h

private theorem mid_138  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_136)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_137)

private theorem mid_139  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_135)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_138)

private theorem mid_140  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_98)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_139)

private theorem leaf_141  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨824633720832, 1099511627776⟩] (.leaf 5) (by decide +kernel)
  exact h

private theorem mid_142  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_140)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_141)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 1099511627776⟩] x → highDomain4 x → (-143 : ℝ) / 10 < sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((136 : ℝ) / 1) * (x 2 + x 3 - 1) := mid_142

end Sphere.Proofs.M728Work.Cert.High80S_2
