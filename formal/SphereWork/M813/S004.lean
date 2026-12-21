import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S004 : MTree := (.split 5833537 (.split 5805176 (.split 5792032 (.split 5784545 (.split 5780809 .leaf (.split 5782676 .leaf .leaf)) (.split 5788286 (.split 5786414 .leaf .leaf) (.split 5790159 .leaf .leaf))) (.split 5797659 (.split 5793906 .leaf (.split 5795782 .leaf .leaf)) (.split 5801416 (.split 5799538 .leaf .leaf) (.split 5803295 .leaf .leaf)))) (.split 5818379 (.split 5810826 (.split 5807059 .leaf (.split 5808942 .leaf .leaf)) (.split 5814601 (.split 5812713 .leaf .leaf) (.split 5816489 .leaf .leaf))) (.split 5825949 (.split 5822161 (.split 5820269 .leaf .leaf) (.split 5824054 .leaf .leaf)) (.split 5829741 (.split 5827845 .leaf .leaf) (.split 5831639 .leaf .leaf))))) (.split 5862169 (.split 5846866 (.split 5839243 (.split 5835439 .leaf (.split 5837340 .leaf .leaf)) (.split 5843051 (.split 5841146 .leaf .leaf) (.split 5844958 .leaf .leaf))) (.split 5854507 (.split 5850685 (.split 5848775 .leaf .leaf) (.split 5852596 .leaf .leaf)) (.split 5858335 (.split 5856421 .leaf .leaf) (.split 5860251 .leaf .leaf)))) (.split 5875621 (.split 5867926 (.split 5864087 .leaf (.split 5866006 .leaf .leaf)) (.split 5871772 (.split 5869849 .leaf .leaf) (.split 5873696 .leaf .leaf))) (.split 5883335 (.split 5879476 (.split 5877547 .leaf .leaf) (.split 5881405 .leaf .leaf)) (.split 5887200 (.split 5885266 .leaf .leaf) (.split 5889134 .leaf .leaf))))))

private theorem ok_S004 : checkMTree witness_S004 5778943 5891069 = true := by
  decide +kernel

theorem sound_S004 {v : ℝ} (hv : (5778943 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5891069 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S004 hv

end Sphere.Work.M813
