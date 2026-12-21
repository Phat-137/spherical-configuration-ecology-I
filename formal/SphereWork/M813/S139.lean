import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S139 : MTree := (.split 149786657 (.split 149495105 (.split 149359057 (.split 149281317 (.split 149242449 .leaf (.split 149261883 .leaf .leaf)) (.split 149320186 (.split 149300752 .leaf .leaf) (.split 149339621 .leaf .leaf))) (.split 149417363 (.split 149378492 .leaf (.split 149397927 .leaf .leaf)) (.split 149456233 (.split 149436798 .leaf .leaf) (.split 149475669 .leaf .leaf)))) (.split 149631159 (.split 149553412 (.split 149514541 .leaf (.split 149533976 .leaf .leaf)) (.split 149592285 (.split 149572848 .leaf .leaf) (.split 149611722 .leaf .leaf))) (.split 149708907 (.split 149670033 (.split 149650596 .leaf .leaf) (.split 149689470 .leaf .leaf)) (.split 149747781 (.split 149728344 .leaf .leaf) (.split 149767219 .leaf .leaf))))) (.split 150078238 (.split 149922724 (.split 149844971 (.split 149806094 .leaf (.split 149825532 .leaf .leaf)) (.split 149883848 (.split 149864409 .leaf .leaf) (.split 149903286 .leaf .leaf))) (.split 150000479 (.split 149961601 (.split 149942163 .leaf .leaf) (.split 149981040 .leaf .leaf)) (.split 150039358 (.split 150019919 .leaf .leaf) (.split 150058798 .leaf .leaf)))) (.split 150214319 (.split 150136558 (.split 150097678 .leaf (.split 150117118 .leaf .leaf)) (.split 150175438 (.split 150155998 .leaf .leaf) (.split 150194878 .leaf .leaf))) (.split 150292084 (.split 150253200 (.split 150233759 .leaf .leaf) (.split 150272642 .leaf .leaf)) (.split 150330967 (.split 150311526 .leaf .leaf) (.split 150350409 .leaf .leaf))))))

private theorem ok_S139 : checkMTree witness_S139 149223015 150369851 = true := by
  decide +kernel

theorem sound_S139 {v : ℝ} (hv : (149223015 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (150369851 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S139 hv

end Sphere.Work.M813
