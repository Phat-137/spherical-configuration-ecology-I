import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S002 : MTree := (.split 5617353 (.split 5590975 (.split 5578746 (.split 5571780 (.split 5568303 .leaf (.split 5570041 .leaf .leaf)) (.split 5575260 (.split 5573520 .leaf .leaf) (.split 5577003 .leaf .leaf))) (.split 5583982 (.split 5580491 .leaf (.split 5582235 .leaf .leaf)) (.split 5587476 (.split 5585729 .leaf .leaf) (.split 5589225 .leaf .leaf)))) (.split 5603256 (.split 5596233 (.split 5592728 .leaf (.split 5594480 .leaf .leaf)) (.split 5599742 (.split 5597987 .leaf .leaf) (.split 5601499 .leaf .leaf))) (.split 5610297 (.split 5606775 (.split 5605015 .leaf .leaf) (.split 5608536 .leaf .leaf)) (.split 5613824 (.split 5612060 .leaf .leaf) (.split 5615588 .leaf .leaf))))) (.split 5643979 (.split 5629750 (.split 5622660 (.split 5619121 .leaf (.split 5620890 .leaf .leaf)) (.split 5626203 (.split 5624431 .leaf .leaf) (.split 5627975 .leaf .leaf))) (.split 5636857 (.split 5633302 (.split 5631524 .leaf .leaf) (.split 5635079 .leaf .leaf)) (.split 5640416 (.split 5638636 .leaf .leaf) (.split 5642197 .leaf .leaf)))) (.split 5656485 (.split 5649332 (.split 5645762 .leaf (.split 5647546 .leaf .leaf)) (.split 5652906 (.split 5651118 .leaf .leaf) (.split 5654694 .leaf .leaf))) (.split 5663656 (.split 5660070 (.split 5658276 .leaf .leaf) (.split 5661863 .leaf .leaf)) (.split 5667248 (.split 5665452 .leaf .leaf) (.split 5669045 .leaf .leaf))))))

private theorem ok_S002 : checkMTree witness_S002 5566567 5670845 = true := by
  decide +kernel

theorem sound_S002 {v : ℝ} (hv : (5566567 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5670845 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S002 hv

end Sphere.Work.M813
