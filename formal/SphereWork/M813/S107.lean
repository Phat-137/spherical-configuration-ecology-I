import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S107 : MTree := (.split 112548849 (.split 112243589 (.split 112101040 (.split 112019557 (.split 111978808 .leaf (.split 111999183 .leaf .leaf)) (.split 112060301 (.split 112039930 .leaf .leaf) (.split 112080672 .leaf .leaf))) (.split 112162139 (.split 112121407 .leaf (.split 112141774 .leaf .leaf)) (.split 112202866 (.split 112182503 .leaf .leaf) (.split 112223229 .leaf .leaf)))) (.split 112386078 (.split 112304663 (.split 112263948 .leaf (.split 112284306 .leaf .leaf)) (.split 112345373 (.split 112325018 .leaf .leaf) (.split 112365726 .leaf .leaf))) (.split 112467474 (.split 112426778 (.split 112406429 .leaf .leaf) (.split 112447126 .leaf .leaf)) (.split 112508164 (.split 112487820 .leaf .leaf) (.split 112528507 .leaf .leaf))))) (.split 112853838 (.split 112691212 (.split 112609869 (.split 112569190 .leaf (.split 112589530 .leaf .leaf)) (.split 112650543 (.split 112630207 .leaf .leaf) (.split 112670878 .leaf .leaf))) (.split 112772534 (.split 112731876 (.split 112711544 .leaf .leaf) (.split 112752206 .leaf .leaf)) (.split 112813189 (.split 112792862 .leaf .leaf) (.split 112833514 .leaf .leaf)))) (.split 112996075 (.split 112914805 (.split 112874162 .leaf (.split 112894484 .leaf .leaf)) (.split 112955443 (.split 112935124 .leaf .leaf) (.split 112975760 .leaf .leaf))) (.split 113077327 (.split 113036703 (.split 113016390 .leaf .leaf) (.split 113057015 .leaf .leaf)) (.split 113117946 (.split 113097637 .leaf .leaf) (.split 113138254 .leaf .leaf))))))

private theorem ok_S107 : checkMTree witness_S107 111958432 113158561 = true := by
  decide +kernel

theorem sound_S107 {v : ℝ} (hv : (111958432 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S107 hv

end Sphere.Work.M813
