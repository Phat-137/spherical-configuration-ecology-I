import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S130 : MTree := (.split 139450031 (.split 139158265 (.split 139022094 (.split 138944277 (.split 138905367 .leaf (.split 138924822 .leaf .leaf)) (.split 138983186 (.split 138963731 .leaf .leaf) (.split 139002640 .leaf .leaf))) (.split 139080453 (.split 139041547 .leaf (.split 139061000 .leaf .leaf)) (.split 139119360 (.split 139099907 .leaf .leaf) (.split 139138813 .leaf .leaf)))) (.split 139294428 (.split 139216622 (.split 139177718 .leaf (.split 139197170 .leaf .leaf)) (.split 139255526 (.split 139236074 .leaf .leaf) (.split 139274977 .leaf .leaf))) (.split 139372232 (.split 139333330 (.split 139313879 .leaf .leaf) (.split 139352781 .leaf .leaf)) (.split 139411132 (.split 139391682 .leaf .leaf) (.split 139430582 .leaf .leaf))))) (.split 139741757 (.split 139586174 (.split 139508379 (.split 139469481 .leaf (.split 139488930 .leaf .leaf)) (.split 139547278 (.split 139527829 .leaf .leaf) (.split 139566726 .leaf .leaf))) (.split 139663967 (.split 139625071 (.split 139605623 .leaf .leaf) (.split 139644519 .leaf .leaf)) (.split 139702862 (.split 139683414 .leaf .leaf) (.split 139722310 .leaf .leaf)))) (.split 139877881 (.split 139800097 (.split 139761204 .leaf (.split 139780650 .leaf .leaf)) (.split 139838989 (.split 139819543 .leaf .leaf) (.split 139858435 .leaf .leaf))) (.split 139955663 (.split 139916772 (.split 139897327 .leaf .leaf) (.split 139936218 .leaf .leaf)) (.split 139994554 (.split 139975109 .leaf .leaf) (.split 140013999 .leaf .leaf))))))

private theorem ok_S130 : checkMTree witness_S130 138885912 140033443 = true := by
  decide +kernel

theorem sound_S130 {v : ℝ} (hv : (138885912 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (140033443 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S130 hv

end Sphere.Work.M813
