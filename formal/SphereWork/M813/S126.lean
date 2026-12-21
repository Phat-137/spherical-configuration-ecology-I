import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S126 : MTree := (.split 134834013 (.split 134541322 (.split 134404707 (.split 134326633 (.split 134287593 .leaf (.split 134307114 .leaf .leaf)) (.split 134365670 (.split 134346152 .leaf .leaf) (.split 134385189 .leaf .leaf))) (.split 134463259 (.split 134424225 .leaf (.split 134443742 .leaf .leaf)) (.split 134502291 (.split 134482775 .leaf .leaf) (.split 134521807 .leaf .leaf)))) (.split 134677921 (.split 134599866 (.split 134560837 .leaf (.split 134580352 .leaf .leaf)) (.split 134638894 (.split 134619380 .leaf .leaf) (.split 134658407 .leaf .leaf))) (.split 134755970 (.split 134716946 (.split 134697433 .leaf .leaf) (.split 134736458 .leaf .leaf)) (.split 134794993 (.split 134775482 .leaf .leaf) (.split 134814503 .leaf .leaf))))) (.split 135126628 (.split 134970574 (.split 134892541 (.split 134853523 .leaf (.split 134873032 .leaf .leaf)) (.split 134931558 (.split 134912050 .leaf .leaf) (.split 134951067 .leaf .leaf))) (.split 135048603 (.split 135009590 (.split 134990082 .leaf .leaf) (.split 135029097 .leaf .leaf)) (.split 135087616 (.split 135068109 .leaf .leaf) (.split 135107122 .leaf .leaf)))) (.split 135263156 (.split 135185141 (.split 135146133 .leaf (.split 135165637 .leaf .leaf)) (.split 135224149 (.split 135204645 .leaf .leaf) (.split 135243653 .leaf .leaf))) (.split 135341166 (.split 135302162 (.split 135282659 .leaf .leaf) (.split 135321664 .leaf .leaf)) (.split 135380169 (.split 135360667 .leaf .leaf) (.split 135399669 .leaf .leaf))))))

private theorem ok_S126 : checkMTree witness_S126 134268073 135419169 = true := by
  decide +kernel

theorem sound_S126 {v : ℝ} (hv : (134268073 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (135419169 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S126 hv

end Sphere.Work.M813
