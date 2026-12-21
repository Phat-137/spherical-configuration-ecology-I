import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S017 : MTree := (.split 7748952 (.split 7700427 (.split 7677977 (.split 7665205 (.split 7658830 .leaf (.split 7662017 .leaf .leaf)) (.split 7671585 (.split 7668394 .leaf .leaf) (.split 7674780 .leaf .leaf))) (.split 7687584 (.split 7681176 .leaf (.split 7684379 .leaf .leaf)) (.split 7694001 (.split 7690791 .leaf .leaf) (.split 7697213 .leaf .leaf)))) (.split 7723000 (.split 7710086 (.split 7703644 .leaf (.split 7706864 .leaf .leaf)) (.split 7716539 (.split 7713311 .leaf .leaf) (.split 7719768 .leaf .leaf))) (.split 7735956 (.split 7729473 (.split 7726235 .leaf .leaf) (.split 7732713 .leaf .leaf)) (.split 7742449 (.split 7739201 .leaf .leaf) (.split 7745699 .leaf .leaf))))) (.split 7798057 (.split 7771794 (.split 7758726 (.split 7752207 .leaf (.split 7755465 .leaf .leaf)) (.split 7765255 (.split 7761989 .leaf .leaf) (.split 7768523 .leaf .leaf))) (.split 7784904 (.split 7778345 (.split 7775067 .leaf .leaf) (.split 7781623 .leaf .leaf)) (.split 7791475 (.split 7788189 .leaf .leaf) (.split 7794764 .leaf .leaf)))) (.split 7821170 (.split 7807946 (.split 7801350 .leaf (.split 7804648 .leaf .leaf)) (.split 7814552 (.split 7811249 .leaf .leaf) (.split 7817860 .leaf .leaf))) (.split 7834434 (.split 7827797 (.split 7824482 .leaf .leaf) (.split 7831115 .leaf .leaf)) (.split 7841083 (.split 7837756 .leaf .leaf) (.split 7844412 .leaf .leaf))))))

private theorem ok_S017 : checkMTree witness_S017 7655647 7847742 = true := by
  decide +kernel

theorem sound_S017 {v : ℝ} (hv : (7655647 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S017 hv

end Sphere.Work.M813
