import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S142 : MTree := (.split 153229738 (.split 152937713 (.split 152801453 (.split 152723595 (.split 152684668 .leaf (.split 152704131 .leaf .leaf)) (.split 152762524 (.split 152743059 .leaf .leaf) (.split 152781988 .leaf .leaf))) (.split 152859849 (.split 152820918 .leaf (.split 152840383 .leaf .leaf)) (.split 152898781 (.split 152879315 .leaf .leaf) (.split 152918247 .leaf .leaf)))) (.split 153073984 (.split 152996115 (.split 152957180 .leaf (.split 152976647 .leaf .leaf)) (.split 153035049 (.split 153015582 .leaf .leaf) (.split 153054516 .leaf .leaf))) (.split 153151857 (.split 153112920 (.split 153093453 .leaf .leaf) (.split 153132388 .leaf .leaf)) (.split 153190797 (.split 153171327 .leaf .leaf) (.split 153210268 .leaf .leaf))))) (.split 153521816 (.split 153366034 (.split 153288149 (.split 153249208 .leaf (.split 153268678 .leaf .leaf)) (.split 153327091 (.split 153307620 .leaf .leaf) (.split 153346563 .leaf .leaf))) (.split 153443924 (.split 153404978 (.split 153385505 .leaf .leaf) (.split 153424451 .leaf .leaf)) (.split 153482870 (.split 153463397 .leaf .leaf) (.split 153502343 .leaf .leaf)))) (.split 153658137 (.split 153580238 (.split 153541290 .leaf (.split 153560764 .leaf .leaf)) (.split 153619187 (.split 153599712 .leaf .leaf) (.split 153638662 .leaf .leaf))) (.split 153736042 (.split 153697089 (.split 153677613 .leaf .leaf) (.split 153716565 .leaf .leaf)) (.split 153774995 (.split 153755519 .leaf .leaf) (.split 153794471 .leaf .leaf))))))

private theorem ok_S142 : checkMTree witness_S142 152665204 153813948 = true := by
  decide +kernel

theorem sound_S142 {v : ℝ} (hv : (152665204 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (153813948 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S142 hv

end Sphere.Work.M813
