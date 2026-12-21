import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S023 : MTree := (.split 9089533 (.split 9024332 (.split 8989908 (.split 8972786 (.split 8964249 .leaf (.split 8968515 .leaf .leaf)) (.split 8981340 (.split 8977061 .leaf .leaf) (.split 8985621 .leaf .leaf))) (.split 9007089 (.split 8998491 (.split 8994197 .leaf .leaf) (.split 9002789 .leaf .leaf)) (.split 9015703 (.split 9011394 .leaf .leaf) (.split 9020015 .leaf .leaf)))) (.split 9054654 (.split 9037304 (.split 9028654 .leaf (.split 9032977 .leaf .leaf)) (.split 9045971 (.split 9041637 .leaf .leaf) (.split 9050310 .leaf .leaf))) (.split 9072062 (.split 9063351 (.split 9059000 .leaf .leaf) (.split 9067706 .leaf .leaf)) (.split 9080790 (.split 9076424 .leaf .leaf) (.split 9085160 .leaf .leaf))))) (.split 9155608 (.split 9120260 (.split 9102679 (.split 9093912 .leaf (.split 9098293 .leaf .leaf)) (.split 9111461 (.split 9107068 .leaf .leaf) (.split 9115858 .leaf .leaf))) (.split 9137904 (.split 9129074 (.split 9124665 .leaf .leaf) (.split 9133487 .leaf .leaf)) (.split 9146748 (.split 9142323 .leaf .leaf) (.split 9151177 .leaf .leaf)))) (.split 9186746 (.split 9168928 (.split 9160046 .leaf (.split 9164486 .leaf .leaf)) (.split 9177831 (.split 9173377 .leaf .leaf) (.split 9182287 .leaf .leaf))) (.split 9204626 (.split 9195678 (.split 9191209 .leaf .leaf) (.split 9200150 .leaf .leaf)) (.split 9213592 (.split 9209106 .leaf .leaf) (.split 9218079 .leaf .leaf))))))

private theorem ok_S023 : checkMTree witness_S023 8959985 9222572 = true := by
  decide +kernel

theorem sound_S023 {v : ℝ} (hv : (8959985 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (9222572 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S023 hv

end Sphere.Work.M813
