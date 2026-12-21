import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S115 : MTree := (.split 122051449 (.split 121753294 (.split 121614092 (.split 121534529 (.split 121494744 .leaf (.split 121514637 .leaf .leaf)) (.split 121574313 (.split 121554421 .leaf .leaf) (.split 121594203 .leaf .leaf))) (.split 121673755 (.split 121633980 .leaf (.split 121653868 .leaf .leaf)) (.split 121713527 (.split 121693642 .leaf .leaf) (.split 121733411 .leaf .leaf)))) (.split 121892455 (.split 121812939 (.split 121773176 .leaf (.split 121793058 .leaf .leaf)) (.split 121852698 (.split 121832819 .leaf .leaf) (.split 121872577 .leaf .leaf))) (.split 121971957 (.split 121932208 (.split 121912332 .leaf .leaf) (.split 121952083 .leaf .leaf)) (.split 122011705 (.split 121991831 .leaf .leaf) (.split 122031578 .leaf .leaf))))) (.split 122349427 (.split 122190527 (.split 122111058 (.split 122071319 .leaf (.split 122091188 .leaf .leaf)) (.split 122150794 (.split 122130927 .leaf .leaf) (.split 122170661 .leaf .leaf))) (.split 122269984 (.split 122230257 (.split 122210393 .leaf .leaf) (.split 122250121 .leaf .leaf)) (.split 122309707 (.split 122289845 .leaf .leaf) (.split 122329567 .leaf .leaf)))) (.split 122488422 (.split 122409000 (.split 122369285 .leaf (.split 122389143 .leaf .leaf)) (.split 122448713 (.split 122428857 .leaf .leaf) (.split 122468568 .leaf .leaf))) (.split 122567830 (.split 122528128 (.split 122508275 .leaf .leaf) (.split 122547979 .leaf .leaf)) (.split 122607529 (.split 122587680 .leaf .leaf) (.split 122627378 .leaf .leaf))))))

private theorem ok_S115 : checkMTree witness_S115 121474849 122647226 = true := by
  decide +kernel

theorem sound_S115 {v : ℝ} (hv : (121474849 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (122647226 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S115 hv

end Sphere.Work.M813
