import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S077 : MTree := (.split 73416536 (.split 73046696 (.split 72873777 (.split 72774873 (.split 72725396 .leaf (.split 72750137 .leaf .leaf)) (.split 72824333 (.split 72799605 .leaf .leaf) (.split 72849057 .leaf .leaf))) (.split 72947911 (.split 72898493 .leaf (.split 72923205 .leaf .leaf)) (.split 72997313 (.split 72972614 .leaf .leaf) (.split 73022006 .leaf .leaf)))) (.split 73219405 (.split 73120740 (.split 73071381 .leaf (.split 73096063 .leaf .leaf)) (.split 73170081 (.split 73145413 .leaf .leaf) (.split 73194745 .leaf .leaf))) (.split 73318004 (.split 73268713 (.split 73244061 .leaf .leaf) (.split 73293361 .leaf .leaf)) (.split 73367279 (.split 73342643 .leaf .leaf) (.split 73391909 .leaf .leaf))))) (.split 73785439 (.split 73588809 (.split 73490393 (.split 73441160 .leaf (.split 73465778 .leaf .leaf)) (.split 73539609 (.split 73515003 .leaf .leaf) (.split 73564211 .leaf .leaf))) (.split 73687157 (.split 73637991 (.split 73613403 .leaf .leaf) (.split 73662576 .leaf .leaf)) (.split 73736306 (.split 73711734 .leaf .leaf) (.split 73760875 .leaf .leaf)))) (.split 73957276 (.split 73859109 (.split 73810000 .leaf (.split 73834556 .leaf .leaf)) (.split 73908201 (.split 73883657 .leaf .leaf) (.split 73932741 .leaf .leaf))) (.split 74055379 (.split 74006335 (.split 73981807 .leaf .leaf) (.split 74030859 .leaf .leaf)) (.split 74104405 (.split 74079894 .leaf .leaf) (.split 74128912 .leaf .leaf))))))

private theorem ok_S077 : checkMTree witness_S077 72700650 74153415 = true := by
  decide +kernel

theorem sound_S077 {v : ℝ} (hv : (72700650 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (74153415 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S077 hv

end Sphere.Work.M813
