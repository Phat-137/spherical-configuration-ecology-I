import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High40S_2

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 40 lamHigh40S tgtHigh40S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh40S_sound tgtHigh40S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.leaf 16)))) (.leaf 13))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 395136991232 (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.leaf 22)))))) (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.leaf 22)))))) (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))))) (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21)))) (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.leaf 22) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 566935683072 (.split 0 233302967267 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21))))) (.leaf 17)))) (.split 1 178670639513 (.leaf 15) (.split 2 377957122048 (.split 3 584115552256 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 191040145325 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 254949696190 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.leaf 20))))) (.split 3 584115552256 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 566935683072 (.split 0 247734119882 (.split 1 197224898231 (.leaf 23) (.leaf 23)) (.split 1 197224898231 (.leaf 23) (.leaf 23))) (.leaf 21)))) (.split 1 191040145325 (.leaf 19) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.leaf 17))))) (.leaf 13)))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem leaf_3  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 226087390960 (.leaf 18) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem leaf_4  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.leaf 26)))))) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.split 0 222479602806 (.split 1 212686780497 (.leaf 27) (.leaf 27)) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.split 0 222479602806 (.leaf 26) (.leaf 26))))))))) (by decide +kernel)
  exact h

private theorem leaf_5  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 218871814653 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.split 0 218871814653 (.leaf 22) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 218871814653 (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.split 0 222479602806 (.leaf 26) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.split 0 215264026499 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 403726925824 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.leaf 26))) (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.split 0 222479602806 (.leaf 26) (.leaf 26)))) (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))))) (by decide +kernel)
  exact h

private theorem mid_6  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)

private theorem leaf_7  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.leaf 23)))))) (by decide +kernel)
  exact h

private theorem leaf_8  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.split 0 229695179113 (.leaf 26) (.leaf 26)) (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27))))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.leaf 26))))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.leaf 26) (.leaf 26)))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.split 0 229695179113 (.leaf 26) (.leaf 26)) (.leaf 25)))) (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25)))))))) (by decide +kernel)
  exact h

private theorem mid_9  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_7)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8)

private theorem mid_10  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_6)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_9)

private theorem leaf_11  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 226087390960 (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.split 1 221963909856 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.split 2 403726925824 (.leaf 24) (.leaf 24)))) (.leaf 21)))) (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24)))) (.split 0 233302967267 (.leaf 22) (.leaf 22))) (.split 3 601295421440 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 403726925824 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.split 0 233302967267 (.split 1 221963909856 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23)) (.leaf 22)) (.leaf 21)))))) (by decide +kernel)
  exact h

private theorem mid_12  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_11)

private theorem mid_13  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12)

private theorem leaf_14  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 226087390960 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19)) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 226087390960 (.leaf 18) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem leaf_15  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.split 1 234333415669 (.leaf 23) (.leaf 23))) (.split 0 218871814653 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.split 0 218871814653 (.split 1 234333415669 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.leaf 22) (.split 1 234333415669 (.split 2 403726925824 (.leaf 24) (.leaf 24)) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.split 1 246702921481 (.leaf 23) (.leaf 23))) (.leaf 21))))) (by decide +kernel)
  exact h

private theorem leaf_16  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23))) (.split 0 233302967267 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 234333415669 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.split 0 233302967267 (.split 1 234333415669 (.split 2 403726925824 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.leaf 24) (.leaf 24)))))) (.split 2 395136991232 (.split 3 566935683072 (.split 0 233302967267 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 233302967267 (.leaf 22) (.split 1 246702921481 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 233302967267 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.split 1 246702921481 (.leaf 23) (.leaf 23))))))) (by decide +kernel)
  exact h

private theorem mid_17  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_16)

private theorem leaf_18  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 226087390960 (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.split 0 233302967267 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_19  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_18)

private theorem mid_20  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19)

private theorem mid_21  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_13)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_20)

private theorem leaf_22  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.leaf 22) (.leaf 22)))) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 360777252864 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.split 0 262165272497 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 262165272497 (.leaf 22) (.split 1 221963909856 (.leaf 23) (.leaf 23))))))) (.split 0 254949696190 (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.split 0 262165272497 (.leaf 22) (.leaf 22)) (.split 0 262165272497 (.leaf 22) (.leaf 22)))) (.split 2 360777252864 (.leaf 20) (.leaf 20)))))) (by decide +kernel)
  exact h

private theorem leaf_23  : ∀ x, inBox ![⟨240518543575, 254949696190⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 254949696190⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.split 0 247734119882 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.leaf 23))) (.split 0 247734119882 (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))))))))) (by decide +kernel)
  exact h

private theorem leaf_24  : ∀ x, inBox ![⟨254949696190, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨254949696190, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 395136991232 (.split 3 566935683072 (.split 0 262165272497 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.split 0 262165272497 (.leaf 22) (.leaf 22)) (.split 0 262165272497 (.leaf 22) (.leaf 22)))) (.split 2 395136991232 (.split 3 566935683072 (.split 0 262165272497 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 262165272497 (.split 1 221963909856 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 262165272497 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 262165272497 (.split 1 221963909856 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 403726925824 (.leaf 24) (.leaf 24))) (.split 1 221963909856 (.leaf 23) (.leaf 23))))))) (by decide +kernel)
  exact h

private theorem mid_25  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (254949696190 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_23)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_24)

private theorem leaf_26  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨584115552256, 618475290624⟩] ((.split 0 254949696190 (.split 1 215779156950 (.split 2 395136991232 (.split 3 601295421440 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.split 2 386547056640 (.leaf 24) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.split 0 247734119882 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 601295421440 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))) (.leaf 18))) (by decide +kernel)
  exact h

private theorem mid_27  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_25)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_26)

private theorem mid_28  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_22)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_27)

private theorem leaf_29  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 377957122048⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.leaf 22) (.leaf 22)))) (.split 2 360777252864 (.leaf 20) (.leaf 20)))) (.split 0 254949696190 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem leaf_30  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨377957122048, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.split 0 247734119882 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 247734119882 (.split 1 234333415669 (.split 2 386547056640 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 247734119882 (.split 1 234333415669 (.split 2 403726925824 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25))) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23))))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.leaf 22))))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.leaf 22)))) (.split 2 395136991232 (.leaf 20) (.leaf 20)))) (.split 0 254949696190 (.split 1 240518168575 (.leaf 19) (.split 2 395136991232 (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 1 240518168575 (.split 2 395136991232 (.split 3 601295421440 (.split 0 262165272497 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 601295421440 (.split 0 262165272497 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.split 0 262165272497 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (by decide +kernel)
  exact h

private theorem mid_31  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (377957122048 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_29)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_30)

private theorem mid_32  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_28)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_31)

private theorem mid_33  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_32)

private theorem leaf_34  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] ((.split 0 240518543575 (.split 1 228148662763 (.split 2 377957122048 (.leaf 16) (.split 3 652835028992 (.split 0 226087390960 (.split 1 215779156950 (.leaf 19) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.split 3 652835028992 (.split 0 226087390960 (.split 1 240518168575 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.leaf 18)) (.leaf 17)))) (.split 1 228148662763 (.split 2 377957122048 (.split 3 652835028992 (.split 0 254949696190 (.split 1 215779156950 (.leaf 19) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 215779156950 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20)))) (.leaf 17)) (.split 3 652835028992 (.split 0 254949696190 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17))) (.split 2 377957122048 (.split 3 652835028992 (.split 0 254949696190 (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 240518168575 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20)))) (.leaf 17)) (.leaf 16))))) (by decide +kernel)
  exact h

private theorem mid_35  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_33)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_34)

private theorem mid_36  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_35)

private theorem mid_37  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_36)

private theorem mid_38  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_37)

private theorem leaf_39  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 211656238346 (.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.split 1 203409651138 (.leaf 11) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_40  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_38)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_39)

private theorem leaf_41  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.leaf 11) (.split 2 481036337152 (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 228148662763 (.split 2 446676598784 (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21))))) (.leaf 17)) (.leaf 16)) (.split 2 446676598784 (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.split 0 204440662038 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 204440662038 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_42  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨153931627888, 203409651138⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] ((.split 2 481036337152 (.split 3 618475290624 (.split 0 240518543575 (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 584115552256 (.split 0 226087390960 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.split 2 429496729600 (.leaf 20) (.leaf 20)))) (.leaf 17)) (.leaf 16))) (.split 1 178670639513 (.leaf 15) (.split 2 446676598784 (.split 3 584115552256 (.split 0 254949696190 (.split 1 191040145325 (.leaf 19) (.split 2 429496729600 (.leaf 20) (.leaf 20))) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12))) (by decide +kernel)
  exact h

private theorem leaf_43  : ∀ x, inBox ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 226087390960⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] ((.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 575525617664 (.split 0 222479602806 (.leaf 26) (.split 1 212686780497 (.leaf 27) (.leaf 27))) (.leaf 25)) (.split 3 575525617664 (.leaf 25) (.leaf 25)))))) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.split 0 218871814653 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 221963909856 (.split 2 420906795008 (.leaf 24) (.leaf 24)) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.split 0 222479602806 (.leaf 26) (.leaf 26)) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 218871814653 (.split 1 221963909856 (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)) (.split 1 221963909856 (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.leaf 24) (.leaf 24))))) (.leaf 20)))) (by decide +kernel)
  exact h

private theorem leaf_44  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨203409651138, 215779156950⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] ((.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 209594404044 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.split 0 233302967267 (.leaf 22) (.leaf 22)) (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))))) (by decide +kernel)
  exact h

private theorem leaf_45  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨226087390960, 240518543575⟩, ⟨215779156950, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] ((.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.split 0 229695179113 (.leaf 26) (.leaf 26)) (.split 0 229695179113 (.split 1 218871533403 (.leaf 27) (.leaf 27)) (.split 1 218871533403 (.leaf 27) (.leaf 27)))) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 229695179113 (.split 1 225056286309 (.leaf 27) (.leaf 27)) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25)))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.split 0 236910755421 (.leaf 26) (.leaf 26))) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))))) (.split 0 233302967267 (.split 1 221963909856 (.split 2 420906795008 (.leaf 24) (.leaf 24)) (.split 2 420906795008 (.split 3 575525617664 (.split 0 229695179113 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 420906795008 (.leaf 24) (.leaf 24)) (.split 2 420906795008 (.split 3 575525617664 (.split 0 236910755421 (.leaf 26) (.leaf 26)) (.leaf 25)) (.leaf 24))))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 221963909856 (.split 2 438086664192 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 438086664192 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.leaf 23) (.leaf 23))) (.leaf 21)))) (by decide +kernel)
  exact h

private theorem mid_46  : ∀ x, inBox ![⟨226087390960, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (1 : Fin 4) (215779156950 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_44)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_45)

private theorem mid_47  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 584115552256⟩] x → P x := by
  refine split_box (0 : Fin 4) (226087390960 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_43)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_46)

private theorem leaf_48  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨584115552256, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨584115552256, 618475290624⟩] ((.split 0 226087390960 (.split 1 215779156950 (.split 2 429496729600 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20)) (.split 2 429496729600 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 1 215779156950 (.split 2 429496729600 (.split 3 601295421440 (.split 0 233302967267 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.split 1 209594404044 (.leaf 23) (.leaf 23))) (.leaf 21)) (.leaf 20)) (.split 2 429496729600 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))))) (by decide +kernel)
  exact h

private theorem mid_49  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (3 : Fin 4) (584115552256 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_47)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_48)

private theorem leaf_50  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.leaf 17) (.leaf 17))) (by decide +kernel)
  exact h

private theorem mid_51  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_49)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_50)

private theorem leaf_52  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 446676598784⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 226087390960 (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)))) (.split 0 218871814653 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.split 1 234333415669 (.leaf 23) (.leaf 23))) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.split 1 246702921481 (.leaf 23) (.leaf 23))) (.leaf 21)) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)))) (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 234333415669 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.split 0 233302967267 (.split 1 234333415669 (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.split 2 420906795008 (.leaf 24) (.leaf 24))) (.split 1 234333415669 (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23)))) (.split 3 566935683072 (.split 0 233302967267 (.split 1 234333415669 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 233302967267 (.leaf 22) (.leaf 22)))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.split 1 246702921481 (.leaf 23) (.leaf 23)) (.split 1 246702921481 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 226087390960 (.split 1 240518168575 (.split 2 429496729600 (.split 3 601295421440 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.split 1 240518168575 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.leaf 19))))) (by decide +kernel)
  exact h

private theorem leaf_53  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨446676598784, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 3 584115552256 (.split 0 226087390960 (.split 1 240518168575 (.leaf 19) (.leaf 19)) (.split 1 240518168575 (.split 2 463856467968 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.split 2 463856467968 (.leaf 20) (.leaf 20)))) (.leaf 17))) (by decide +kernel)
  exact h

private theorem mid_54  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (2 : Fin 4) (446676598784 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_52)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_53)

private theorem mid_55  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_51)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_54)

private theorem leaf_56  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨203409651138, 228148662763⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 2 446676598784 (.split 3 584115552256 (.split 0 254949696190 (.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.split 3 558345748480 (.leaf 25) (.leaf 25))) (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.split 2 420906795008 (.split 3 558345748480 (.leaf 25) (.leaf 25)) (.leaf 24)) (.leaf 23))) (.split 0 247734119882 (.split 1 221963909856 (.split 2 420906795008 (.leaf 24) (.leaf 24)) (.split 2 420906795008 (.split 3 575525617664 (.leaf 25) (.leaf 25)) (.leaf 24))) (.split 1 221963909856 (.leaf 23) (.split 2 420906795008 (.leaf 24) (.leaf 24))))) (.split 3 566935683072 (.split 0 247734119882 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.leaf 22)) (.split 0 247734119882 (.leaf 22) (.leaf 22))))) (.split 1 215779156950 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.split 0 262165272497 (.split 1 221963909856 (.leaf 23) (.leaf 23)) (.split 1 221963909856 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 254949696190 (.split 1 215779156950 (.split 2 429496729600 (.split 3 601295421440 (.split 0 247734119882 (.split 1 209594404044 (.leaf 23) (.leaf 23)) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.leaf 16))) (by decide +kernel)
  exact h

private theorem leaf_57  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨228148662763, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] ((.split 2 446676598784 (.split 3 584115552256 (.split 0 254949696190 (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.split 0 247734119882 (.split 1 234333415669 (.split 2 420906795008 (.leaf 24) (.leaf 24)) (.leaf 23)) (.split 1 234333415669 (.leaf 23) (.leaf 23)))) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20))) (.split 1 240518168575 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19))) (.split 0 254949696190 (.split 1 240518168575 (.leaf 19) (.split 2 429496729600 (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20))) (.split 1 240518168575 (.split 2 429496729600 (.split 3 601295421440 (.split 0 262165272497 (.leaf 22) (.leaf 22)) (.leaf 21)) (.leaf 20)) (.split 2 429496729600 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))))) (.split 3 584115552256 (.leaf 17) (.leaf 17)))) (by decide +kernel)
  exact h

private theorem mid_58  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (1 : Fin 4) (228148662763 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_56)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_57)

private theorem mid_59  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_55)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_58)

private theorem leaf_60  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨618475290624, 687194767360⟩] (.leaf 13) (by decide +kernel)
  exact h

private theorem mid_61  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 481036337152⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_59)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_60)

private theorem leaf_62  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨481036337152, 549755813888⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem mid_63  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨203409651138, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (481036337152 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_61)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_62)

private theorem mid_64  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_42)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_63)

private theorem mid_65  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_41)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_64)

private theorem leaf_66  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] (.leaf 9) (by decide +kernel)
  exact h

private theorem mid_67  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_65)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_66)

private theorem mid_68  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 252887674388⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_40)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_67)

private theorem leaf_69  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.split 0 204440662038 (.leaf 22) (.leaf 22)))) (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))))) (.split 0 197225085731 (.leaf 18) (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.leaf 20)))) (.split 0 197225085731 (.leaf 18) (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))))) (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))))) (.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.split 0 197225085731 (.leaf 18) (.leaf 18)))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_70  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 343597383680⟩, ⟨549755813888, 687194767360⟩] (.leaf 12) (by decide +kernel)
  exact h

private theorem leaf_71  : ∀ x, inBox ![⟨211656238346, 240518543575⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 240518543575⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 1 277626686013 (.split 2 377957122048 (.split 3 584115552256 (.split 0 226087390960 (.leaf 18) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19))) (.split 0 226087390960 (.leaf 18) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.split 3 584115552256 (.split 0 226087390960 (.split 1 265257180200 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21))) (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 265257180200 (.split 2 395136991232 (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22))) (.split 3 566935683072 (.leaf 21) (.split 0 233302967267 (.leaf 22) (.leaf 22)))) (.split 2 395136991232 (.leaf 20) (.leaf 20)))) (.split 0 226087390960 (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.split 2 395136991232 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))))))) (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.split 0 226087390960 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.split 0 226087390960 (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.leaf 19)) (.leaf 18)) (.split 0 226087390960 (.split 1 289996191825 (.leaf 19) (.split 2 395136991232 (.leaf 20) (.leaf 20))) (.split 1 289996191825 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.leaf 20) (.leaf 20)))))))) (by decide +kernel)
  exact h

private theorem leaf_72  : ∀ x, inBox ![⟨240518543575, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨240518543575, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] ((.split 1 277626686013 (.split 2 377957122048 (.split 3 584115552256 (.split 0 254949696190 (.leaf 18) (.leaf 18)) (.split 0 254949696190 (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.split 2 360777252864 (.leaf 20) (.leaf 20))) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.leaf 19)))) (.split 3 584115552256 (.split 0 254949696190 (.split 1 265257180200 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 254949696190 (.split 1 265257180200 (.split 2 395136991232 (.split 3 601295421440 (.split 0 247734119882 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21)))) (.split 1 265257180200 (.split 2 395136991232 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.split 3 601295421440 (.leaf 21) (.leaf 21))) (.leaf 19))))) (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.split 0 254949696190 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.split 0 254949696190 (.split 1 289996191825 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)))))) (by decide +kernel)
  exact h

private theorem mid_73  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 618475290624⟩] x → P x := by
  refine split_box (0 : Fin 4) (240518543575 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_71)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_72)

private theorem leaf_74  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨618475290624, 687194767360⟩] ((.split 0 240518543575 (.split 1 277626686013 (.split 2 377957122048 (.leaf 16) (.split 3 652835028992 (.split 0 226087390960 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.leaf 16))) (.split 1 277626686013 (.split 2 377957122048 (.split 3 652835028992 (.split 0 254949696190 (.leaf 18) (.split 1 265257180200 (.split 2 360777252864 (.leaf 20) (.leaf 20)) (.leaf 19))) (.leaf 17)) (.leaf 16)) (.split 2 377957122048 (.split 3 652835028992 (.split 0 254949696190 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 652835028992 (.split 0 254949696190 (.split 1 289996191825 (.leaf 19) (.leaf 19)) (.leaf 18)) (.leaf 17)))))) (by decide +kernel)
  exact h

private theorem mid_75  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨343597383680, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (3 : Fin 4) (618475290624 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_73)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_74)

private theorem mid_76  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 302365697638⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (343597383680 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_70)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_75)

private theorem leaf_77  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨302365697638, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨302365697638, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] ((.split 2 343597383680 (.leaf 12) (.split 3 618475290624 (.split 0 240518543575 (.split 1 327104709263 (.split 2 377957122048 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.split 0 226087390960 (.split 1 314735203450 (.split 2 395136991232 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)))) (.split 2 377957122048 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17)))) (.leaf 14)) (.split 0 240518543575 (.split 1 327104709263 (.split 2 377957122048 (.leaf 16) (.leaf 16)) (.split 2 377957122048 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.leaf 17)))) (.split 1 327104709263 (.split 2 377957122048 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.leaf 17))) (.split 2 377957122048 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem mid_78  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (302365697638 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_76)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_77)

private theorem mid_79  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_69)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_78)

private theorem leaf_80  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨687194767360, 824633720832⟩] ((.split 0 211656238346 (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.leaf 12))) (.split 1 302365697638 (.split 2 343597383680 (.leaf 12) (.leaf 12)) (.split 2 343597383680 (.leaf 12) (.leaf 12))))) (by decide +kernel)
  exact h

private theorem mid_81  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 412316860416⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_79)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_80)

private theorem leaf_82  : ∀ x, inBox ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 211656238346⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] ((.split 1 302365697638 (.split 2 481036337152 (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 277626686013 (.split 2 446676598784 (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 265257180200 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)))) (.leaf 17)) (.leaf 16)) (.split 2 446676598784 (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.split 1 289996191825 (.leaf 19) (.leaf 19))) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 618475290624 (.split 0 182793933117 (.leaf 14) (.split 1 327104709263 (.split 2 446676598784 (.split 3 584115552256 (.split 0 197225085731 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem leaf_83  : ∀ x, inBox ![⟨211656238346, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨211656238346, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] ((.split 1 302365697638 (.split 2 481036337152 (.split 3 618475290624 (.split 0 240518543575 (.split 1 277626686013 (.split 2 446676598784 (.split 3 584115552256 (.split 0 226087390960 (.split 1 265257180200 (.split 2 429496729600 (.split 3 566935683072 (.split 0 218871814653 (.leaf 22) (.leaf 22)) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21)))) (.split 1 265257180200 (.split 2 429496729600 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.split 3 566935683072 (.leaf 21) (.leaf 21))) (.leaf 19))) (.split 0 226087390960 (.leaf 18) (.split 1 265257180200 (.leaf 19) (.split 2 429496729600 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20))))) (.split 3 584115552256 (.split 0 226087390960 (.split 1 265257180200 (.split 2 463856467968 (.split 3 566935683072 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 17))) (.split 2 446676598784 (.split 3 584115552256 (.split 0 226087390960 (.split 1 289996191825 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.split 0 226087390960 (.split 1 289996191825 (.leaf 19) (.leaf 19)) (.split 1 289996191825 (.split 2 429496729600 (.leaf 20) (.leaf 20)) (.leaf 19)))) (.split 3 584115552256 (.leaf 17) (.leaf 17)))) (.split 1 277626686013 (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.split 0 254949696190 (.split 1 265257180200 (.split 2 429496729600 (.split 3 601295421440 (.leaf 21) (.leaf 21)) (.leaf 20)) (.leaf 19)) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.leaf 17))) (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)))) (.leaf 13)) (.leaf 12)) (.split 2 481036337152 (.split 3 618475290624 (.split 0 240518543575 (.split 1 327104709263 (.split 2 446676598784 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15)) (.leaf 14)) (.leaf 13)) (.leaf 12)))) (by decide +kernel)
  exact h

private theorem mid_84  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (211656238346 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_82)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_83)

private theorem leaf_85  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨687194767360, 824633720832⟩] (.leaf 9) (by decide +kernel)
  exact h

private theorem mid_86  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨412316860416, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_84)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_85)

private theorem mid_87  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨252887674388, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (412316860416 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_81)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_86)

private theorem mid_88  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_68)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_87)

theorem cover  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨274877906944, 549755813888⟩, ⟨549755813888, 824633720832⟩] x → highDomain4 x → (-99 : ℝ) / 20 < sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((68 : ℝ) / 1) * (x 2 + x 3 - 1) := mid_88

end Sphere.Proofs.M728Work.Cert.High40S_2
