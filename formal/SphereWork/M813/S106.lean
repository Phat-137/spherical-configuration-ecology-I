import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S106 : MTree := (.split 111346564 (.split 111040203 (.split 110897137 (.split 110815356 (.split 110774459 .leaf (.split 110794908 .leaf .leaf)) (.split 110856249 (.split 110835803 .leaf .leaf) (.split 110876694 .leaf .leaf))) (.split 110958459 (.split 110917579 .leaf (.split 110938020 .leaf .leaf)) (.split 110999334 (.split 110978898 .leaf .leaf) (.split 111019769 .leaf .leaf)))) (.split 111183206 (.split 111101498 (.split 111060636 .leaf (.split 111081068 .leaf .leaf)) (.split 111142354 (.split 111121927 .leaf .leaf) (.split 111162781 .leaf .leaf))) (.split 111264896 (.split 111224053 (.split 111203630 .leaf .leaf) (.split 111244475 .leaf .leaf)) (.split 111305733 (.split 111285315 .leaf .leaf) (.split 111326149 .leaf .leaf))))) (.split 111652638 (.split 111489433 (.split 111407800 (.split 111366977 .leaf (.split 111387389 .leaf .leaf)) (.split 111448619 (.split 111428210 .leaf .leaf) (.split 111469026 .leaf .leaf))) (.split 111571046 (.split 111530242 (.split 111509838 .leaf .leaf) (.split 111550645 .leaf .leaf)) (.split 111611843 (.split 111591445 .leaf .leaf) (.split 111632241 .leaf .leaf)))) (.split 111795377 (.split 111713819 (.split 111673033 .leaf (.split 111693427 .leaf .leaf)) (.split 111754601 (.split 111734210 .leaf .leaf) (.split 111774989 .leaf .leaf))) (.split 111876914 (.split 111836148 (.split 111815763 .leaf .leaf) (.split 111856531 .leaf .leaf)) (.split 111917675 (.split 111897295 .leaf .leaf) (.split 111938054 .leaf .leaf))))))

private theorem ok_S106 : checkMTree witness_S106 110754008 111958432 = true := by
  decide +kernel

theorem sound_S106 {v : ℝ} (hv : (110754008 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (111958432 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S106 hv

end Sphere.Work.M813
