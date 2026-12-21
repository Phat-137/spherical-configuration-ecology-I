import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S087 : MTree := (.split 87353634 (.split 87014369 (.split 86833170 (.split 86742503 (.split 86697153 .leaf (.split 86719829 .leaf .leaf)) (.split 86787842 (.split 86765174 .leaf .leaf) (.split 86810507 .leaf .leaf))) (.split 86923792 (.split 86878486 (.split 86855829 .leaf .leaf) (.split 86901140 .leaf .leaf)) (.split 86969086 (.split 86946441 .leaf .leaf) (.split 86991730 .leaf .leaf)))) (.split 87172772 (.split 87082274 (.split 87037008 .leaf (.split 87059642 .leaf .leaf)) (.split 87127529 (.split 87104903 .leaf .leaf) (.split 87150152 .leaf .leaf))) (.split 87263225 (.split 87218004 (.split 87195389 .leaf .leaf) (.split 87240616 .leaf .leaf)) (.split 87308435 (.split 87285831 .leaf .leaf) (.split 87331036 .leaf .leaf))))) (.split 87692273 (.split 87511742 (.split 87421411 (.split 87376229 .leaf (.split 87398821 .leaf .leaf)) (.split 87466582 (.split 87443998 .leaf .leaf) (.split 87489163 .leaf .leaf))) (.split 87602029 (.split 87556891 (.split 87534318 .leaf .leaf) (.split 87579462 .leaf .leaf)) (.split 87647157 (.split 87624594 .leaf .leaf) (.split 87669716 .leaf .leaf)))) (.split 87850089 (.split 87759925 (.split 87714826 .leaf (.split 87737377 .leaf .leaf)) (.split 87805013 (.split 87782470 .leaf .leaf) (.split 87827553 .leaf .leaf))) (.split 87940209 (.split 87895155 (.split 87872623 .leaf .leaf) (.split 87917684 .leaf .leaf)) (.split 87985253 (.split 87962732 .leaf .leaf) (.split 88007771 .leaf .leaf))))))

private theorem ok_S087 : checkMTree witness_S087 86674474 88030286 = true := by
  decide +kernel

theorem sound_S087 {v : ℝ} (hv : (86674474 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (88030286 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S087 hv

end Sphere.Work.M813
