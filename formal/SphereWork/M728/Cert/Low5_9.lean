import SphereWork.M728.LowParamsData

namespace Sphere.Proofs.M728Work.Cert.Low5_9

open FastCheckers SideCover ParamsData Sphere.Tasks Sphere.Work.M728

def P (x : AngularPoint) : Prop := lowDomain x →
  requiredSide (0 : LowRow) + (25 : ℝ) / 1000 <
    lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x

private theorem chk_sound (B : AngularBox) (dep : Nat) (h : flowLeafCheck pLow5 B dep = true)
    (ref : ∀ n, normalizedJ n = referenceRadical n) :
    ∀ x, inBox B x → P x :=
  fun x hx hd => flowLeafCheck_sound (pLow5_sound ref) h hx hd

private theorem leaf_0 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 252887674388⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 1 252887674388 (.split 2 137438953472 (.leaf 9) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.split 3 618475290624 (.split 0 228148662763 (.leaf 15) (.leaf 15)) (.leaf 14))))) (.split 0 203409651138 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))))) (.split 2 137438953472 (.leaf 9) (.split 3 687194767360 (.split 0 203409651138 (.leaf 11) (.split 1 302365697638 (.split 2 206158430208 (.leaf 13) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.leaf 13)))) (.split 0 203409651138 (.leaf 11) (.leaf 11)))))) (by decide +kernel)
  exact h

private theorem leaf_1 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 137438953472⟩, ⟨549755813888, 824633720832⟩] ((.split 3 687194767360 (.split 0 302365697638 (.leaf 11) (.split 1 203409651138 (.split 2 68719476736 (.split 3 618475290624 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.split 0 327104709263 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.split 2 68719476736 (.split 3 618475290624 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))))) (.split 0 302365697638 (.leaf 11) (.split 1 203409651138 (.split 2 68719476736 (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 68719476736 (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.leaf 14)) (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14))))))) (by decide +kernel)
  exact h

private theorem leaf_2 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 687194767360⟩] ((.split 0 302365697638 (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.split 0 277626686013 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.leaf 15)) (.split 0 277626686013 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.split 0 277626686013 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 277626686013 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 618475290624 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.split 0 327104709263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16)))) (.split 3 618475290624 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.split 0 327104709263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))))) (.split 2 206158430208 (.split 3 618475290624 (.split 0 327104709263 (.leaf 15) (.leaf 15)) (.split 0 327104709263 (.leaf 15) (.leaf 15))) (.split 3 618475290624 (.split 0 327104709263 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 327104709263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem leaf_3 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨687194767360, 824633720832⟩] ((.split 0 302365697638 (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.split 3 755914244096 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.split 3 755914244096 (.split 0 277626686013 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.leaf 14)))) (.split 1 203409651138 (.split 2 206158430208 (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.leaf 14)) (.split 3 755914244096 (.split 0 327104709263 (.split 1 178670639513 (.leaf 16) (.leaf 16)) (.split 1 178670639513 (.leaf 16) (.leaf 16))) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.split 2 206158430208 (.split 3 755914244096 (.split 0 327104709263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 327104709263 (.leaf 15) (.leaf 15))) (.split 3 755914244096 (.split 0 327104709263 (.split 1 228148662763 (.leaf 16) (.leaf 16)) (.split 1 228148662763 (.leaf 16) (.leaf 16))) (.split 0 327104709263 (.leaf 15) (.split 1 228148662763 (.leaf 16) (.leaf 16)))))))) (by decide +kernel)
  exact h

private theorem mid_4 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨137438953472, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (3 : Fin 4) (687194767360 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_2 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_3 ref)

private theorem mid_5 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 252887674388⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (2 : Fin 4) (137438953472 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_1 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_4 ref)

private theorem leaf_6 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨252887674388, 351843720888⟩, ⟨252887674388, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] ((.split 2 137438953472 (.split 3 687194767360 (.split 0 302365697638 (.leaf 11) (.split 1 302365697638 (.split 2 68719476736 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 68719476736 (.leaf 13) (.leaf 13)))) (.split 0 302365697638 (.leaf 11) (.split 1 302365697638 (.split 2 68719476736 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.leaf 14))) (.leaf 12)))) (.split 3 687194767360 (.split 0 302365697638 (.split 1 302365697638 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.split 0 277626686013 (.leaf 15) (.leaf 15)))) (.split 2 206158430208 (.leaf 13) (.split 3 618475290624 (.leaf 14) (.leaf 14)))) (.split 1 302365697638 (.split 2 206158430208 (.split 3 618475290624 (.leaf 14) (.leaf 14)) (.split 3 618475290624 (.leaf 14) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.split 3 618475290624 (.leaf 14) (.leaf 14))))) (.split 0 302365697638 (.split 1 302365697638 (.split 2 206158430208 (.leaf 13) (.split 3 755914244096 (.split 0 277626686013 (.leaf 15) (.leaf 15)) (.leaf 14))) (.split 2 206158430208 (.leaf 13) (.leaf 13))) (.split 1 302365697638 (.split 2 206158430208 (.split 3 755914244096 (.leaf 14) (.leaf 14)) (.split 3 755914244096 (.leaf 14) (.split 0 327104709263 (.leaf 15) (.leaf 15)))) (.split 2 206158430208 (.leaf 13) (.leaf 13))))))) (by decide +kernel)
  exact h

private theorem mid_7 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨252887674388, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (1 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_5 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_6 ref)

private theorem mid_8 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 824633720832⟩] x → P x := by
  refine split_box (0 : Fin 4) (252887674388 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_0 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_7 ref)

private theorem leaf_9 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] x → P x := by
  have h := checkSTree_sound (fun B d hh => chk_sound B d hh ref) ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨824633720832, 1099511627776⟩] ((.split 0 252887674388 (.split 1 252887674388 (.split 2 137438953472 (.leaf 9) (.leaf 9)) (.split 2 137438953472 (.leaf 9) (.leaf 9))) (.split 1 252887674388 (.split 2 137438953472 (.split 3 962072674304 (.split 0 302365697638 (.leaf 11) (.split 1 203409651138 (.leaf 12) (.leaf 12))) (.leaf 10)) (.split 3 962072674304 (.split 0 302365697638 (.split 1 203409651138 (.leaf 12) (.leaf 12)) (.split 1 203409651138 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.split 2 206158430208 (.leaf 13) (.leaf 13)))) (.leaf 10))) (.split 2 137438953472 (.split 3 962072674304 (.split 0 302365697638 (.leaf 11) (.leaf 11)) (.leaf 10)) (.split 3 962072674304 (.split 0 302365697638 (.leaf 11) (.split 1 302365697638 (.split 2 206158430208 (.leaf 13) (.leaf 13)) (.leaf 12))) (.leaf 10)))))) (by decide +kernel)
  exact h

private theorem mid_10 (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → P x := by
  refine split_box (3 : Fin 4) (824633720832 : Int) ?_ ?_
  · exact box_congr (fun i => by fin_cases i <;> rfl) (mid_8 ref)
  · exact box_congr (fun i => by fin_cases i <;> rfl) (leaf_9 ref)

theorem cover (ref : ∀ n, normalizedJ n = referenceRadical n) : ∀ x, inBox ![⟨153931627888, 351843720888⟩, ⟨153931627888, 351843720888⟩, ⟨0, 274877906944⟩, ⟨549755813888, 1099511627776⟩] x → lowDomain x → requiredSide (0 : LowRow) + (25 : ℝ) / 1000 < lowBase (0 : LowRow) x + sixResidueSum (0 : LowRow) x := mid_10 ref

end Sphere.Proofs.M728Work.Cert.Low5_9
