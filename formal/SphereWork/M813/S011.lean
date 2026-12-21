import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S011 : MTree := (.split 6736026 (.split 6698734 (.split 6681462 (.split 6671631 (.split 6666728 .leaf (.split 6669178 .leaf .leaf)) (.split 6676544 (.split 6674087 .leaf .leaf) (.split 6679003 .leaf .leaf))) (.split 6688854 (.split 6683926 .leaf (.split 6686389 .leaf .leaf)) (.split 6693790 (.split 6691321 .leaf .leaf) (.split 6696261 .leaf .leaf)))) (.split 6716087 (.split 6706161 (.split 6701209 .leaf (.split 6703684 .leaf .leaf)) (.split 6711121 (.split 6708640 .leaf .leaf) (.split 6713602 .leaf .leaf))) (.split 6726042 (.split 6721061 (.split 6718573 .leaf .leaf) (.split 6723551 .leaf .leaf)) (.split 6731031 (.split 6728535 .leaf .leaf) (.split 6733527 .leaf .leaf))))) (.split 6773716 (.split 6753564 (.split 6743530 (.split 6738526 .leaf (.split 6741027 .leaf .leaf)) (.split 6748544 (.split 6746037 .leaf .leaf) (.split 6751053 .leaf .leaf))) (.split 6763626 (.split 6758591 (.split 6756076 .leaf .leaf) (.split 6761107 .leaf .leaf)) (.split 6768668 (.split 6766146 .leaf .leaf) (.split 6771192 .leaf .leaf)))) (.split 6791441 (.split 6781302 (.split 6776243 .leaf (.split 6778772 .leaf .leaf)) (.split 6786368 (.split 6783834 .leaf .leaf) (.split 6788904 .leaf .leaf))) (.split 6801611 (.split 6796523 (.split 6793982 .leaf .leaf) (.split 6799066 .leaf .leaf)) (.split 6806705 (.split 6804157 .leaf .leaf) (.split 6809257 .leaf .leaf))))))

private theorem ok_S011 : checkMTree witness_S011 6664278 6811809 = true := by
  decide +kernel

theorem sound_S011 {v : ℝ} (hv : (6664278 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6811809 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S011 hv

end Sphere.Work.M813
