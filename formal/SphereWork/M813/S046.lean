import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S046 : MTree := (.split 22329859 (.split 22037567 (.split 21903004 (.split 21826632 (.split 21788587 .leaf (.split 21807597 .leaf .leaf)) (.split 21864771 (.split 21845691 .leaf .leaf) (.split 21883875 .leaf .leaf))) (.split 21960532 (.split 21922157 .leaf (.split 21941332 .leaf .leaf)) (.split 21999001 (.split 21979754 .leaf .leaf) (.split 22018272 .leaf .leaf)))) (.split 22173297 (.split 22095592 (.split 22056885 .leaf (.split 22076226 .leaf .leaf)) (.split 22134396 (.split 22114983 .leaf .leaf) (.split 22153834 .leaf .leaf))) (.split 22251385 (.split 22212293 (.split 22192782 .leaf .leaf) (.split 22231827 .leaf .leaf)) (.split 22290573 (.split 22270967 .leaf .leaf) (.split 22310204 .leaf .leaf))))) (.split 22627599 (.split 22468121 (.split 22388968 (.split 22349538 .leaf (.split 22369242 .leaf .leaf)) (.split 22428496 (.split 22408719 .leaf .leaf) (.split 22448297 .leaf .leaf))) (.split 22547664 (.split 22507844 (.split 22487970 .leaf .leaf) (.split 22527743 .leaf .leaf)) (.split 22587582 (.split 22567610 .leaf .leaf) (.split 22607577 .leaf .leaf)))) (.split 22768428 (.split 22687805 (.split 22647643 .leaf (.split 22667712 .leaf .leaf)) (.split 22728068 (.split 22707923 .leaf .leaf) (.split 22748235 .leaf .leaf))) (.split 22849444 (.split 22808887 (.split 22788646 .leaf .leaf) (.split 22829153 .leaf .leaf)) (.split 22890103 (.split 22869762 .leaf .leaf) (.split 22910469 .leaf .leaf))))))

private theorem ok_S046 : checkMTree witness_S046 21769601 22930860 = true := by
  decide +kernel

theorem sound_S046 {v : ℝ} (hv : (21769601 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (22930860 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S046 hv

end Sphere.Work.M813
