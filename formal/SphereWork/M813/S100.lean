import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S100 : MTree := (.split 104012050 (.split 103697925 (.split 103551205 (.split 103467330 (.split 103425381 .leaf (.split 103446356 .leaf .leaf)) (.split 103509271 (.split 103488301 .leaf .leaf) (.split 103530239 .leaf .leaf))) (.split 103614094 (.split 103572169 .leaf (.split 103593132 .leaf .leaf)) (.split 103656013 (.split 103635054 .leaf .leaf) (.split 103676970 .leaf .leaf)))) (.split 103844564 (.split 103760780 (.split 103718878 .leaf (.split 103739830 .leaf .leaf)) (.split 103802676 (.split 103781729 .leaf .leaf) (.split 103823621 .leaf .leaf))) (.split 103928321 (.split 103886445 (.split 103865505 .leaf .leaf) (.split 103907384 .leaf .leaf)) (.split 103970189 (.split 103949256 .leaf .leaf) (.split 103991120 .leaf .leaf))))) (.split 104325804 (.split 104158514 (.split 104074830 (.split 104032978 .leaf (.split 104053905 .leaf .leaf)) (.split 104116675 (.split 104095753 .leaf .leaf) (.split 104137595 .leaf .leaf))) (.split 104242172 (.split 104200346 (.split 104179431 .leaf .leaf) (.split 104221260 .leaf .leaf)) (.split 104283991 (.split 104263082 .leaf .leaf) (.split 104304898 .leaf .leaf)))) (.split 104472097 (.split 104388511 (.split 104346708 .leaf (.split 104367610 .leaf .leaf)) (.split 104430307 (.split 104409410 .leaf .leaf) (.split 104451203 .leaf .leaf))) (.split 104555658 (.split 104513881 (.split 104492990 .leaf .leaf) (.split 104534770 .leaf .leaf)) (.split 104597428 (.split 104576544 .leaf .leaf) (.split 104618311 .leaf .leaf))))))

private theorem ok_S100 : checkMTree witness_S100 103404404 104639192 = true := by
  decide +kernel

theorem sound_S100 {v : ℝ} (hv : (103404404 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (104639192 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S100 hv

end Sphere.Work.M813
