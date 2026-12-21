import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S026 : MTree := (.split 9929438 (.split 9852829 (.split 9817444 (.split 9797329 (.split 9787299 .leaf (.split 9792312 .leaf .leaf)) (.split 9807377 (.split 9802351 .leaf .leaf) (.split 9812408 .leaf .leaf))) (.split 9832581 (.split 9822485 .leaf (.split 9827531 .leaf .leaf)) (.split 9842694 (.split 9837635 .leaf .leaf) (.split 9847759 .leaf .leaf)))) (.split 9888447 (.split 9868065 (.split 9857902 .leaf (.split 9862981 .leaf .leaf)) (.split 9878247 (.split 9873153 .leaf .leaf) (.split 9883344 .leaf .leaf))) (.split 9908905 (.split 9898666 (.split 9893554 .leaf .leaf) (.split 9903784 .leaf .leaf)) (.split 9919162 (.split 9914031 .leaf .leaf) (.split 9924297 .leaf .leaf))))) (.split 10007137 (.split 9965560 (.split 9944889 (.split 9934583 .leaf (.split 9939734 .leaf .leaf)) (.split 9955216 (.split 9950051 .leaf .leaf) (.split 9960385 .leaf .leaf))) (.split 9986309 (.split 9975925 (.split 9970740 .leaf .leaf) (.split 9981114 .leaf .leaf)) (.split 9996712 (.split 9991508 .leaf .leaf) (.split 10001922 .leaf .leaf)))) (.split 10043775 (.split 10022808 (.split 10012356 .leaf (.split 10017580 .leaf .leaf)) (.split 10033283 (.split 10028043 .leaf .leaf) (.split 10038526 .leaf .leaf))) (.split 10064820 (.split 10054288 (.split 10049029 .leaf .leaf) (.split 10059551 .leaf .leaf)) (.split 10075374 (.split 10070094 .leaf .leaf) (.split 10080658 .leaf .leaf))))))

private theorem ok_S026 : checkMTree witness_S026 9782291 10085946 = true := by
  decide +kernel

theorem sound_S026 {v : ℝ} (hv : (9782291 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10085946 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S026 hv

end Sphere.Work.M813
