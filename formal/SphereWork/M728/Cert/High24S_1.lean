import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.High24S_1

open FastCheckers SideCover ParamsData Sphere.Work.M728

def P (x : AngularPoint) : Prop := highDomain4 x →
  (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1)

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : fhighLeafCheck 24 lamHigh24S tgtHigh24S B dep = true) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => fhighLeafCheck_sound (by decide) (by decide) lamHigh24S_sound tgtHigh24S_sound h hx hd

private theorem leaf_0  : ∀ x, inBox ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 269380848805⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] (.leaf 6) (by decide +kernel)
  exact h

private theorem leaf_1  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 687194767360⟩] ((.split 0 327105459263 (.leaf 10) (.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 34359738368 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.leaf 17))))) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 34359738368 (.leaf 16) (.leaf 16))))) (.split 3 618475290624 (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 103079215104 (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 103079215104 (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))))) (.split 2 68719476736 (.split 3 618475290624 (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 34359738368 (.leaf 16) (.leaf 16)) (.leaf 15))) (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 34359738368 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.leaf 17))) (.leaf 15)))) (.split 3 618475290624 (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 103079215104 (.split 3 584115552256 (.leaf 17) (.leaf 17)) (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.leaf 18)))) (.leaf 15))) (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 103079215104 (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18)))) (.split 2 103079215104 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.leaf 17)))))))))) (by decide +kernel)
  exact h

private theorem leaf_2  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨687194767360, 824633720832⟩] ((.split 0 327105459263 (.leaf 10) (.split 1 203409651138 (.split 2 68719476736 (.leaf 12) (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 103079215104 (.leaf 16) (.leaf 16)))) (.leaf 13))) (.split 2 68719476736 (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.leaf 14)) (.leaf 13)) (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 103079215104 (.leaf 16) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 103079215104 (.leaf 16) (.split 3 721554505728 (.leaf 17) (.leaf 17))))) (.leaf 13)))))) (by decide +kernel)
  exact h

private theorem mid_3  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2)

private theorem leaf_4  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 1 203409651138 (.split 2 206158430208 (.leaf 12) (.split 3 618475290624 (.split 0 298243154034 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.leaf 16) (.leaf 16)))) (.leaf 13))) (.split 2 206158430208 (.leaf 12) (.split 3 618475290624 (.split 0 298243154034 (.leaf 14) (.split 1 228148662763 (.split 2 240518168576 (.leaf 16) (.leaf 16)) (.leaf 15))) (.leaf 13))))) (by decide +kernel)
  exact h

private theorem leaf_5  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 206158430208⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.leaf 15)) (.split 1 178670639513 (.leaf 15) (.split 2 171798691840 (.split 3 584115552256 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 584115552256 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 171798691840 (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))))) (by decide +kernel)
  exact h

private theorem leaf_6  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨206158430208, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 584115552256 (.split 0 341536611877 (.leaf 18) (.leaf 18)) (.split 0 341536611877 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 584115552256 (.split 0 341536611877 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 341536611877 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 584115552256 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 584115552256 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))) (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.split 0 341536611877 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 341536611877 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))))) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 652835028992 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))))) (by decide +kernel)
  exact h

private theorem mid_7  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_5)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6)

private theorem leaf_8  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 206158430208⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 206158430208⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 171798691840 (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.leaf 15))) (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 171798691840 (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.split 2 171798691840 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.leaf 17))))))) (by decide +kernel)
  exact h

private theorem leaf_9  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨206158430208, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨206158430208, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 3 618475290624 (.split 0 355967764492 (.split 1 228148662763 (.split 2 240518168576 (.split 3 584115552256 (.leaf 17) (.split 0 341536611877 (.leaf 18) (.leaf 18))) (.split 3 584115552256 (.split 0 341536611877 (.leaf 18) (.leaf 18)) (.split 0 341536611877 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.split 2 240518168576 (.leaf 16) (.split 3 584115552256 (.leaf 17) (.leaf 17)))) (.split 1 228148662763 (.split 2 240518168576 (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19)))) (.split 3 584115552256 (.leaf 17) (.split 0 370398917107 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.leaf 15))) (.split 0 355967764492 (.split 1 228148662763 (.split 2 240518168576 (.split 3 652835028992 (.split 0 341536611877 (.leaf 18) (.leaf 18)) (.leaf 17)) (.split 3 652835028992 (.split 0 341536611877 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 341536611877 (.leaf 18) (.leaf 18)))) (.split 2 240518168576 (.split 3 652835028992 (.leaf 17) (.leaf 17)) (.split 3 652835028992 (.leaf 17) (.split 0 341536611877 (.leaf 18) (.leaf 18))))) (.split 1 228148662763 (.split 2 240518168576 (.split 3 652835028992 (.split 0 370398917107 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 0 370398917107 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.split 1 215779156950 (.leaf 19) (.leaf 19)) (.split 1 215779156950 (.leaf 19) (.leaf 19))))) (.split 2 240518168576 (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.split 1 240518168575 (.leaf 19) (.leaf 19)))) (.split 3 652835028992 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.split 1 240518168575 (.leaf 19) (.leaf 19)) (.split 1 240518168575 (.leaf 19) (.leaf 19))))))))) (by decide +kernel)
  exact h

private theorem mid_10  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (2 : Fin 4) (206158430208 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_8)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9)

private theorem mid_11  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_10)

private theorem mid_12  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  refine split_box (0 : Fin 4) (327105459263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_4)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_11)

private theorem leaf_13  : ∀ x, inBox ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 327105459263⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] (.leaf 10) (by decide +kernel)
  exact h

private theorem leaf_14  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨153931627888, 203409651138⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 2 206158430208 (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 171798691840 (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.leaf 17)) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 171798691840 (.leaf 16) (.leaf 16))))) (.split 3 755914244096 (.split 0 355967764492 (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.leaf 16) (.leaf 16))) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.split 3 721554505728 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19)))) (.split 3 721554505728 (.split 0 370398917107 (.split 1 191040145325 (.leaf 19) (.leaf 19)) (.split 1 191040145325 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.split 1 191040145325 (.leaf 19) (.leaf 19))))))) (.split 0 355967764492 (.leaf 14) (.split 1 178670639513 (.leaf 15) (.split 2 240518168576 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem leaf_15  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨327105459263, 384830069722⟩, ⟨203409651138, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 2 206158430208 (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 171798691840 (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18)))) (.split 2 171798691840 (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.split 0 370398917107 (.leaf 18) (.leaf 18)))))) (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 171798691840 (.leaf 16) (.split 3 790273982464 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 171798691840 (.leaf 16) (.split 3 790273982464 (.leaf 17) (.leaf 17)))))) (.split 3 755914244096 (.split 0 355967764492 (.split 1 228148662763 (.split 2 240518168576 (.leaf 16) (.split 3 721554505728 (.split 0 341536611877 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 240518168576 (.leaf 16) (.leaf 16))) (.split 1 228148662763 (.split 2 240518168576 (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.split 1 215779156950 (.leaf 19) (.leaf 19))) (.split 0 370398917107 (.leaf 18) (.leaf 18))) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.leaf 17))) (.split 2 240518168576 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.split 3 721554505728 (.split 0 370398917107 (.leaf 18) (.split 1 240518168575 (.leaf 19) (.leaf 19))) (.leaf 17))))) (.split 0 355967764492 (.leaf 14) (.split 1 228148662763 (.split 2 240518168576 (.split 3 790273982464 (.split 0 370398917107 (.leaf 18) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.split 2 240518168576 (.leaf 16) (.leaf 16))))))) (by decide +kernel)
  exact h

private theorem mid_16  : ∀ x, inBox ![⟨327105459263, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (203409651138 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_14)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_15)

private theorem mid_17  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (327105459263 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_13)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_16)

private theorem mid_18  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_12)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_17)

private theorem mid_19  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_3)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_18)

private theorem leaf_20  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨269380848805, 384830069722⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 2 137438953472 (.split 3 687194767360 (.split 0 327105459263 (.leaf 10) (.split 1 302365697638 (.split 2 68719476736 (.split 3 618475290624 (.leaf 13) (.leaf 13)) (.split 3 618475290624 (.leaf 13) (.split 0 355967764492 (.leaf 14) (.leaf 14)))) (.leaf 11))) (.split 0 327105459263 (.leaf 10) (.split 1 302365697638 (.split 2 68719476736 (.leaf 12) (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 277626686013 (.split 2 103079215104 (.leaf 16) (.leaf 16)) (.leaf 15))) (.leaf 13))) (.split 2 68719476736 (.leaf 12) (.split 3 755914244096 (.leaf 13) (.leaf 13)))))) (.split 3 687194767360 (.split 0 327105459263 (.split 1 302365697638 (.split 2 206158430208 (.leaf 12) (.split 3 618475290624 (.leaf 13) (.leaf 13))) (.split 2 206158430208 (.leaf 12) (.leaf 12))) (.split 1 302365697638 (.split 2 206158430208 (.split 3 618475290624 (.leaf 13) (.split 0 355967764492 (.leaf 14) (.leaf 14))) (.split 3 618475290624 (.leaf 13) (.split 0 355967764492 (.split 1 277626686013 (.split 2 240518168576 (.leaf 16) (.split 3 652835028992 (.leaf 17) (.leaf 17))) (.leaf 15)) (.leaf 14)))) (.leaf 11))) (.split 0 327105459263 (.leaf 10) (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.split 0 355967764492 (.leaf 14) (.split 1 277626686013 (.split 2 171798691840 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.split 0 355967764492 (.leaf 14) (.split 1 277626686013 (.split 2 171798691840 (.leaf 16) (.leaf 16)) (.leaf 15)))) (.split 3 755914244096 (.split 0 355967764492 (.split 1 277626686013 (.split 2 240518168576 (.leaf 16) (.leaf 16)) (.split 2 240518168576 (.leaf 16) (.leaf 16))) (.split 1 277626686013 (.split 2 240518168576 (.split 3 721554505728 (.leaf 17) (.leaf 17)) (.split 3 721554505728 (.leaf 17) (.leaf 17))) (.leaf 15))) (.split 0 355967764492 (.leaf 14) (.split 1 277626686013 (.leaf 15) (.leaf 15))))) (.split 2 206158430208 (.split 3 755914244096 (.leaf 13) (.leaf 13)) (.split 3 755914244096 (.leaf 13) (.split 0 355967764492 (.leaf 14) (.leaf 14))))))))) (by decide +kernel)
  exact h

private theorem mid_21  : ∀ x, inBox ![⟨269380848805, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_19)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_20)

private theorem mid_22  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (269380848805 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_21)

private theorem leaf_23  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh) ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 269380848805 (.leaf 6) (.split 1 252887674388 (.split 2 137438953472 (.leaf 8) (.split 3 962072674304 (.split 0 327105459263 (.leaf 10) (.split 1 203409651138 (.split 2 206158430208 (.leaf 12) (.leaf 12)) (.split 2 206158430208 (.leaf 12) (.leaf 12)))) (.leaf 9))) (.split 2 137438953472 (.leaf 8) (.split 3 962072674304 (.split 0 327105459263 (.leaf 10) (.split 1 302365697638 (.split 2 206158430208 (.leaf 12) (.leaf 12)) (.split 2 206158430208 (.leaf 12) (.leaf 12)))) (.leaf 9)))))) (by decide +kernel)
  exact h

private theorem mid_24  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_22)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_23)

theorem cover  : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → highDomain4 x → (-251 : ℝ) / 200 < sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) + ((204 : ℝ) / 5) * (x 2 + x 3 - 1) := mid_24

end Sphere.Proofs.M728Work.Cert.High24S_1
