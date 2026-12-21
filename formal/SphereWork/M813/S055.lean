import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S055 : MTree := (.split 36436379 (.split 35954372 (.split 35698288 (.split 35570523 (.split 35506713 .leaf (.split 35538611 .leaf .leaf)) (.split 35634382 (.split 35602446 .leaf .leaf) (.split 35666328 .leaf .leaf))) (.split 35826239 (.split 35762241 (.split 35730258 .leaf .leaf) (.split 35794234 .leaf .leaf)) (.split 35890282 (.split 35858255 .leaf .leaf) (.split 35922322 .leaf .leaf)))) (.split 36179021 (.split 36050586 (.split 35986433 .leaf (.split 36018504 .leaf .leaf)) (.split 36114782 (.split 36082679 .leaf .leaf) (.split 36146897 .leaf .leaf))) (.split 36307620 (.split 36243300 (.split 36211155 .leaf .leaf) (.split 36275455 .leaf .leaf)) (.split 36371979 (.split 36339794 .leaf .leaf) (.split 36404175 .leaf .leaf))))) (.split 36920525 (.split 36662069 (.split 36533047 (.split 36468592 .leaf (.split 36500815 .leaf .leaf)) (.split 36597539 (.split 36565289 .leaf .leaf) (.split 36629799 .leaf .leaf))) (.split 36791230 (.split 36726633 (.split 36694347 .leaf .leaf) (.split 36758927 .leaf .leaf)) (.split 36855861 (.split 36823541 .leaf .leaf) (.split 36888189 .leaf .leaf)))) (.split 37147095 (.split 37017580 (.split 36952868 .leaf (.split 36985220 .leaf .leaf)) (.split 37082323 (.split 37049948 .leaf .leaf) (.split 37114705 .leaf .leaf))) (.split 37276723 (.split 37211894 (.split 37179491 .leaf .leaf) (.split 37244305 .leaf .leaf)) (.split 37341580 (.split 37309148 .leaf .leaf) (.split 37374018 .leaf .leaf))))))

private theorem ok_S055 : checkMTree witness_S055 35474827 37406462 = true := by
  decide +kernel

theorem sound_S055 {v : ℝ} (hv : (35474827 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (37406462 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S055 hv

end Sphere.Work.M813
