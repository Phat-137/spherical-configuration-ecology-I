import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S066 : MTree := (.split 56369393 (.split 55946889 (.split 55749185 (.split 55636058 (.split 55579453 .leaf (.split 55607759 .leaf .leaf)) (.split 55692635 (.split 55664350 .leaf .leaf) (.split 55720913 .leaf .leaf))) (.split 55833956 (.split 55777449 .leaf (.split 55805706 .leaf .leaf)) (.split 55890437 (.split 55862201 .leaf .leaf) (.split 55918667 .leaf .leaf)))) (.split 56144250 (.split 56031514 (.split 55975105 .leaf (.split 56003313 .leaf .leaf)) (.split 56087896 (.split 56059708 .leaf .leaf) (.split 56116077 .leaf .leaf))) (.split 56256877 (.split 56200578 (.split 56172417 .leaf .leaf) (.split 56228731 .leaf .leaf)) (.split 56313148 (.split 56285016 .leaf .leaf) (.split 56341274 .leaf .leaf))))) (.split 56790355 (.split 56566032 (.split 56453708 (.split 56397505 .leaf (.split 56425611 .leaf .leaf)) (.split 56509883 (.split 56481799 .leaf .leaf) (.split 56537962 .leaf .leaf))) (.split 56678248 (.split 56622153 (.split 56594096 .leaf .leaf) (.split 56650204 .leaf .leaf)) (.split 56734315 (.split 56706285 .leaf .leaf) (.split 56762339 .leaf .leaf)))) (.split 56986281 (.split 56874365 (.split 56818365 .leaf (.split 56846368 .leaf .leaf)) (.split 56930338 (.split 56902354 .leaf .leaf) (.split 56958313 .leaf .leaf))) (.split 57098091 (.split 57042199 (.split 57014243 .leaf .leaf) (.split 57070149 .leaf .leaf)) (.split 57153956 (.split 57126027 .leaf .leaf) (.split 57181878 .leaf .leaf))))))

private theorem ok_S066 : checkMTree witness_S066 55551139 57209793 = true := by
  decide +kernel

theorem sound_S066 {v : ℝ} (hv : (55551139 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (57209793 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S066 hv

end Sphere.Work.M813
