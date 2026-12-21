import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S119 : MTree := (.split 126740274 (.split 126444641 (.split 126286913 (.split 126208033 (.split 126168590 .leaf (.split 126188311 .leaf .leaf)) (.split 126247474 (.split 126227754 .leaf .leaf) (.split 126267193 .leaf .leaf))) (.split 126365781 (.split 126326348 (.split 126306631 .leaf .leaf) (.split 126346065 .leaf .leaf)) (.split 126405212 (.split 126385497 .leaf .leaf) (.split 126424927 .leaf .leaf)))) (.split 126582619 (.split 126503778 (.split 126464354 .leaf (.split 126484067 .leaf .leaf)) (.split 126543200 (.split 126523489 .leaf .leaf) (.split 126562910 .leaf .leaf))) (.split 126661451 (.split 126622036 (.split 126602328 .leaf .leaf) (.split 126641744 .leaf .leaf)) (.split 126700863 (.split 126681157 .leaf .leaf) (.split 126720569 .leaf .leaf))))) (.split 127035769 (.split 126878187 (.split 126799383 (.split 126759978 .leaf (.split 126779681 .leaf .leaf)) (.split 126838786 (.split 126819085 .leaf .leaf) (.split 126858486 .leaf .leaf))) (.split 126956983 (.split 126917586 (.split 126897887 .leaf .leaf) (.split 126937285 .leaf .leaf)) (.split 126996376 (.split 126976680 .leaf .leaf) (.split 127016073 .leaf .leaf)))) (.split 127173621 (.split 127094852 (.split 127055464 .leaf (.split 127075158 .leaf .leaf)) (.split 127134238 (.split 127114545 .leaf .leaf) (.split 127153930 .leaf .leaf))) (.split 127252378 (.split 127213001 (.split 127193311 .leaf .leaf) (.split 127232690 .leaf .leaf)) (.split 127291754 (.split 127272066 .leaf .leaf) (.split 127311441 .leaf .leaf))))))

private theorem ok_S119 : checkMTree witness_S119 126148867 127331128 = true := by
  decide +kernel

theorem sound_S119 {v : ℝ} (hv : (126148867 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (127331128 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S119 hv

end Sphere.Work.M813
