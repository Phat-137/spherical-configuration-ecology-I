import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S095 : MTree := (.split 97761018 (.split 97438754 (.split 97266692 (.split 97180610 (.split 97137557 .leaf (.split 97159085 .leaf .leaf)) (.split 97223655 (.split 97202133 .leaf .leaf) (.split 97245175 .leaf .leaf))) (.split 97352739 (.split 97309720 (.split 97288207 .leaf .leaf) (.split 97331231 .leaf .leaf)) (.split 97395750 (.split 97374245 .leaf .leaf) (.split 97417253 .leaf .leaf)))) (.split 97589201 (.split 97503243 (.split 97460252 .leaf (.split 97481748 .leaf .leaf)) (.split 97546226 (.split 97524735 .leaf .leaf) (.split 97567714 .leaf .leaf))) (.split 97675127 (.split 97632168 (.split 97610685 .leaf .leaf) (.split 97653648 .leaf .leaf)) (.split 97718077 (.split 97696603 .leaf .leaf) (.split 97739549 .leaf .leaf))))) (.split 98082827 (.split 97911252 (.split 97825416 (.split 97782486 .leaf (.split 97803952 .leaf .leaf)) (.split 97868337 (.split 97846877 .leaf .leaf) (.split 97889795 .leaf .leaf))) (.split 97997056 (.split 97954158 (.split 97932706 .leaf .leaf) (.split 97975609 .leaf .leaf)) (.split 98039946 (.split 98018502 .leaf .leaf) (.split 98061388 .leaf .leaf)))) (.split 98232851 (.split 98147135 (.split 98104265 .leaf (.split 98125701 .leaf .leaf)) (.split 98189997 (.split 98168567 .leaf .leaf) (.split 98211425 .leaf .leaf))) (.split 98318534 (.split 98275696 (.split 98254274 .leaf .leaf) (.split 98297116 .leaf .leaf)) (.split 98361364 (.split 98339950 .leaf .leaf) (.split 98382776 .leaf .leaf))))))

private theorem ok_S095 : checkMTree witness_S095 97116028 98404186 = true := by
  decide +kernel

theorem sound_S095 {v : ℝ} (hv : (97116028 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (98404186 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S095 hv

end Sphere.Work.M813
