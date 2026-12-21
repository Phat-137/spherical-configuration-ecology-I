import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S030 : MTree := (.split 11293195 (.split 11196671 (.split 11152128 (.split 11126818 (.split 11114199 .leaf (.split 11120505 .leaf .leaf)) (.split 11139459 (.split 11133135 .leaf .leaf) (.split 11145791 .leaf .leaf))) (.split 11171179 (.split 11158472 .leaf (.split 11164822 .leaf .leaf)) (.split 11183913 (.split 11177542 .leaf .leaf) (.split 11190289 .leaf .leaf)))) (.split 11241532 (.split 11215859 (.split 11203060 .leaf (.split 11209456 .leaf .leaf)) (.split 11228683 (.split 11222267 .leaf .leaf) (.split 11235104 .leaf .leaf))) (.split 11267310 (.split 11254408 (.split 11247968 .leaf .leaf) (.split 11260856 .leaf .leaf)) (.split 11280239 (.split 11273772 .leaf .leaf) (.split 11286713 .leaf .leaf))))) (.split 11391212 (.split 11338748 (.split 11312678 (.split 11299683 .leaf (.split 11306177 .leaf .leaf)) (.split 11325700 (.split 11319186 .leaf .leaf) (.split 11332221 .leaf .leaf))) (.split 11364925 (.split 11351823 (.split 11345282 .leaf .leaf) (.split 11358371 .leaf .leaf)) (.split 11378055 (.split 11371487 .leaf .leaf) (.split 11384629 .leaf .leaf)))) (.split 11437475 (.split 11410997 (.split 11397801 .leaf (.split 11404395 .leaf .leaf)) (.split 11424223 (.split 11417606 .leaf .leaf) (.split 11430845 .leaf .leaf))) (.split 11464057 (.split 11450751 (.split 11444110 .leaf .leaf) (.split 11457400 .leaf .leaf)) (.split 11477391 (.split 11470720 .leaf .leaf) (.split 11484068 .leaf .leaf))))))

private theorem ok_S030 : checkMTree witness_S030 11107901 11490752 = true := by
  decide +kernel

theorem sound_S030 {v : ℝ} (hv : (11107901 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (11490752 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S030 hv

end Sphere.Work.M813
