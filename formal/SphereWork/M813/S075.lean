import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S075 : MTree := (.split 70480900 (.split 70103303 (.split 69926736 (.split 69825740 (.split 69775214 .leaf (.split 69800480 .leaf .leaf)) (.split 69876247 (.split 69850996 .leaf .leaf) (.split 69901494 .leaf .leaf))) (.split 70002435 (.split 69951974 .leaf (.split 69977207 .leaf .leaf)) (.split 70052879 (.split 70027659 .leaf .leaf) (.split 70078093 .leaf .leaf)))) (.split 70279641 (.split 70178903 (.split 70128507 .leaf (.split 70153707 .leaf .leaf)) (.split 70229281 (.split 70204094 .leaf .leaf) (.split 70254463 .leaf .leaf))) (.split 70380307 (.split 70329983 (.split 70304815 .leaf .leaf) (.split 70355147 .leaf .leaf)) (.split 70430612 (.split 70405462 .leaf .leaf) (.split 70455758 .leaf .leaf))))) (.split 70857474 (.split 70656761 (.split 70556297 (.split 70506037 .leaf (.split 70531169 .leaf .leaf)) (.split 70606538 (.split 70581420 .leaf .leaf) (.split 70631652 .leaf .leaf))) (.split 70757155 (.split 70706968 (.split 70681867 .leaf .leaf) (.split 70732063 .leaf .leaf)) (.split 70807324 (.split 70782242 .leaf .leaf) (.split 70832401 .leaf .leaf)))) (.split 71032861 (.split 70932668 (.split 70882544 .leaf (.split 70907608 .leaf .leaf)) (.split 70982773 (.split 70957723 .leaf .leaf) (.split 71007819 .leaf .leaf))) (.split 71132983 (.split 71082931 (.split 71057898 .leaf .leaf) (.split 71107960 .leaf .leaf)) (.split 71183018 (.split 71158003 .leaf .leaf) (.split 71208030 .leaf .leaf))))))

private theorem ok_S075 : checkMTree witness_S075 69749945 71233036 = true := by
  decide +kernel

theorem sound_S075 {v : ℝ} (hv : (69749945 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (71233036 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S075 hv

end Sphere.Work.M813
