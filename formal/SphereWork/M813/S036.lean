import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S036 : MTree := (.split 14092169 (.split 13950274 (.split 13884889 (.split 13847761 (.split 13829260 .leaf (.split 13838505 .leaf .leaf)) (.split 13866304 (.split 13857028 .leaf .leaf) (.split 13875592 .leaf .leaf))) (.split 13912847 (.split 13894198 .leaf (.split 13903517 .leaf .leaf)) (.split 13931540 (.split 13922188 .leaf .leaf) (.split 13940902 .leaf .leaf)))) (.split 14016186 (.split 13978457 (.split 13959658 .leaf (.split 13969052 .leaf .leaf)) (.split 13997301 (.split 13987873 .leaf .leaf) (.split 14006738 .leaf .leaf))) (.split 14054091 (.split 14035116 (.split 14025647 .leaf .leaf) (.split 14044599 .leaf .leaf)) (.split 14073108 (.split 14063593 .leaf .leaf) (.split 14082632 .leaf .leaf))))) (.split 14236536 (.split 14159230 (.split 14120842 (.split 14101715 .leaf (.split 14111274 .leaf .leaf)) (.split 14140014 (.split 14130423 .leaf .leaf) (.split 14149617 .leaf .leaf))) (.split 14197793 (.split 14178490 (.split 14168854 .leaf .leaf) (.split 14188137 .leaf .leaf)) (.split 14217143 (.split 14207463 .leaf .leaf) (.split 14226835 .leaf .leaf)))) (.split 14304770 (.split 14265713 (.split 14246250 .leaf (.split 14255975 .leaf .leaf)) (.split 14285219 (.split 14275459 .leaf .leaf) (.split 14294990 .leaf .leaf))) (.split 14344009 (.split 14324367 (.split 14314563 .leaf .leaf) (.split 14334182 .leaf .leaf)) (.split 14363698 (.split 14353848 .leaf .leaf) (.split 14373559 .leaf .leaf))))))

private theorem ok_S036 : checkMTree witness_S036 13820026 14383431 = true := by
  decide +kernel

theorem sound_S036 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14383431 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S036 hv

end Sphere.Work.M813
