import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S113 : MTree := (.split 119700908 (.split 119401249 (.split 119261338 (.split 119181370 (.split 119141380 .leaf (.split 119161376 .leaf .leaf)) (.split 119221356 (.split 119201363 .leaf .leaf) (.split 119241348 .leaf .leaf))) (.split 119321305 (.split 119281328 .leaf (.split 119301317 .leaf .leaf)) (.split 119361278 (.split 119341292 .leaf .leaf) (.split 119381264 .leaf .leaf)))) (.split 119541116 (.split 119461198 (.split 119421233 .leaf (.split 119441216 .leaf .leaf)) (.split 119501159 (.split 119481179 .leaf .leaf) (.split 119521138 .leaf .leaf))) (.split 119621020 (.split 119581069 (.split 119561093 .leaf .leaf) (.split 119601045 .leaf .leaf)) (.split 119660965 (.split 119640993 .leaf .leaf) (.split 119680937 .leaf .leaf))))) (.split 120000368 (.split 119840682 (.split 119760816 (.split 119720878 .leaf (.split 119740848 .leaf .leaf)) (.split 119800750 (.split 119780784 .leaf .leaf) (.split 119820716 .leaf .leaf))) (.split 119920531 (.split 119880608 (.split 119860646 .leaf .leaf) (.split 119900570 .leaf .leaf)) (.split 119960452 (.split 119940492 .leaf .leaf) (.split 119980411 .leaf .leaf)))) (.split 120140048 (.split 120060237 (.split 120020325 .leaf (.split 120040281 .leaf .leaf)) (.split 120100144 (.split 120080191 .leaf .leaf) (.split 120120097 .leaf .leaf))) (.split 120219844 (.split 120179948 (.split 120159999 .leaf .leaf) (.split 120199896 .leaf .leaf)) (.split 120259737 (.split 120239791 .leaf .leaf) (.split 120279683 .leaf .leaf))))))

private theorem ok_S113 : checkMTree witness_S113 119121384 120299627 = true := by
  decide +kernel

theorem sound_S113 {v : ℝ} (hv : (119121384 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (120299627 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S113 hv

end Sphere.Work.M813
