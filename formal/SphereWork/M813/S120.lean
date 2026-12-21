import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S120 : MTree := (.split 127901781 (.split 127606679 (.split 127468918 (.split 127390185 (.split 127350814 .leaf (.split 127370500 .leaf .leaf)) (.split 127429553 (.split 127409869 .leaf .leaf) (.split 127449236 .leaf .leaf))) (.split 127527961 (.split 127488599 .leaf (.split 127508280 .leaf .leaf)) (.split 127567321 (.split 127547641 .leaf .leaf) (.split 127587000 .leaf .leaf)))) (.split 127744409 (.split 127665710 (.split 127626357 .leaf (.split 127646034 .leaf .leaf)) (.split 127705061 (.split 127685386 .leaf .leaf) (.split 127724735 .leaf .leaf))) (.split 127823100 (.split 127783756 (.split 127764083 .leaf .leaf) (.split 127803429 .leaf .leaf)) (.split 127862442 (.split 127842771 .leaf .leaf) (.split 127882112 .leaf .leaf))))) (.split 128196755 (.split 128039452 (.split 127960786 (.split 127921450 .leaf (.split 127941119 .leaf .leaf)) (.split 128000120 (.split 127980453 .leaf .leaf) (.split 128019786 .leaf .leaf))) (.split 128118107 (.split 128078781 (.split 128059117 .leaf .leaf) (.split 128098444 .leaf .leaf)) (.split 128157432 (.split 128137769 .leaf .leaf) (.split 128177094 .leaf .leaf)))) (.split 128334364 (.split 128255734 (.split 128216415 .leaf (.split 128236075 .leaf .leaf)) (.split 128295050 (.split 128275392 .leaf .leaf) (.split 128314707 .leaf .leaf))) (.split 128412987 (.split 128373677 (.split 128354021 .leaf .leaf) (.split 128393332 .leaf .leaf)) (.split 128452295 (.split 128432641 .leaf .leaf) (.split 128471948 .leaf .leaf))))))

private theorem ok_S120 : checkMTree witness_S120 127331128 128491601 = true := by
  decide +kernel

theorem sound_S120 {v : ℝ} (hv : (127331128 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (128491601 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S120 hv

end Sphere.Work.M813
