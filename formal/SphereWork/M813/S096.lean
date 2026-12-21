import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S096 : MTree := (.split 99024215 (.split 98703716 (.split 98553999 (.split 98468404 (.split 98425594 .leaf (.split 98447000 .leaf .leaf)) (.split 98511205 (.split 98489806 .leaf .leaf) (.split 98532603 .leaf .leaf))) (.split 98618175 (.split 98575393 .leaf (.split 98596785 .leaf .leaf)) (.split 98660949 (.split 98639563 .leaf .leaf) (.split 98682333 .leaf .leaf)))) (.split 98853336 (.split 98767850 (.split 98725096 .leaf (.split 98746474 .leaf .leaf)) (.split 98810598 (.split 98789225 .leaf .leaf) (.split 98831968 .leaf .leaf))) (.split 98938791 (.split 98896067 (.split 98874703 .leaf .leaf) (.split 98917430 .leaf .leaf)) (.split 98981507 (.split 98960150 .leaf .leaf) (.split 99002861 .leaf .leaf))))) (.split 99344279 (.split 99173632 (.split 99088263 (.split 99045567 .leaf (.split 99066916 .leaf .leaf)) (.split 99130951 (.split 99109608 .leaf .leaf) (.split 99152292 .leaf .leaf))) (.split 99258970 (.split 99216305 (.split 99194969 .leaf .leaf) (.split 99237639 .leaf .leaf)) (.split 99301629 (.split 99280300 .leaf .leaf) (.split 99322955 .leaf .leaf)))) (.split 99493492 (.split 99408240 (.split 99365602 .leaf (.split 99386922 .leaf .leaf)) (.split 99450870 (.split 99429556 .leaf .leaf) (.split 99472182 .leaf .leaf))) (.split 99578716 (.split 99536108 (.split 99514801 .leaf .leaf) (.split 99557413 .leaf .leaf)) (.split 99621316 (.split 99600017 .leaf .leaf) (.split 99642614 .leaf .leaf))))))

private theorem ok_S096 : checkMTree witness_S096 98404186 99663909 = true := by
  decide +kernel

theorem sound_S096 {v : ℝ} (hv : (98404186 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (99663909 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S096 hv

end Sphere.Work.M813
