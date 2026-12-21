import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S067 : MTree := (.split 58016461 (.split 57599912 (.split 57405017 (.split 57293499 (.split 57237702 .leaf (.split 57265604 .leaf .leaf)) (.split 57349271 (.split 57321388 .leaf .leaf) (.split 57377147 .leaf .leaf))) (.split 57488582 (.split 57432879 .leaf (.split 57460734 .leaf .leaf)) (.split 57544260 (.split 57516424 .leaf .leaf) (.split 57572089 .leaf .leaf)))) (.split 57794485 (.split 57683340 (.split 57627728 .leaf (.split 57655538 .leaf .leaf)) (.split 57738926 (.split 57711136 .leaf .leaf) (.split 57766708 .leaf .leaf))) (.split 57905525 (.split 57850018 (.split 57822255 .leaf .leaf) (.split 57877775 .leaf .leaf)) (.split 57961006 (.split 57933268 .leaf .leaf) (.split 57988737 .leaf .leaf))))) (.split 58431535 (.split 58210343 (.split 58099592 (.split 58044178 .leaf (.split 58071888 .leaf .leaf)) (.split 58154979 (.split 58127289 .leaf .leaf) (.split 58182665 .leaf .leaf))) (.split 58320991 (.split 58265680 (.split 58238014 .leaf .leaf) (.split 58293339 .leaf .leaf)) (.split 58376275 (.split 58348636 .leaf .leaf) (.split 58403908 .leaf .leaf)))) (.split 58624743 (.split 58514377 (.split 58459155 .leaf (.split 58486770 .leaf .leaf)) (.split 58569572 (.split 58541978 .leaf .leaf) (.split 58597161 .leaf .leaf))) (.split 58735006 (.split 58679887 (.split 58652318 .leaf .leaf) (.split 58707449 .leaf .leaf)) (.split 58790098 (.split 58762556 .leaf .leaf) (.split 58817635 .leaf .leaf))))))

private theorem ok_S067 : checkMTree witness_S067 57209793 58845164 = true := by
  decide +kernel

theorem sound_S067 {v : ℝ} (hv : (57209793 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (58845164 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S067 hv

end Sphere.Work.M813
