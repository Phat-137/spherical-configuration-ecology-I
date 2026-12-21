import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S044 : MTree := (.split 20171099 (.split 19918781 (.split 19802653 (.split 19736746 (.split 19703917 .leaf (.split 19720321 .leaf .leaf)) (.split 19769658 (.split 19753192 .leaf .leaf) (.split 19786145 .leaf .leaf))) (.split 19852298 (.split 19819181 .leaf (.split 19835729 .leaf .leaf)) (.split 19885498 (.split 19868888 .leaf .leaf) (.split 19902129 .leaf .leaf)))) (.split 20035939 (.split 19968866 (.split 19935455 .leaf (.split 19952149 .leaf .leaf)) (.split 20002361 (.split 19985602 .leaf .leaf) (.split 20019139 .leaf .leaf))) (.split 20103351 (.split 20069603 (.split 20052761 .leaf .leaf) (.split 20086466 .leaf .leaf)) (.split 20137182 (.split 20120256 .leaf .leaf) (.split 20154129 .leaf .leaf))))) (.split 20428203 (.split 20290483 (.split 20222135 (.split 20188090 .leaf (.split 20205101 .leaf .leaf)) (.split 20256265 (.split 20239189 .leaf .leaf) (.split 20273363 .leaf .leaf))) (.split 20359171 (.split 20324784 (.split 20307622 .leaf .leaf) (.split 20341966 .leaf .leaf)) (.split 20393644 (.split 20376397 .leaf .leaf) (.split 20410913 .leaf .leaf)))) (.split 20549850 (.split 20480207 (.split 20445516 .leaf (.split 20462851 .leaf .leaf)) (.split 20514986 (.split 20497585 .leaf .leaf) (.split 20532407 .leaf .leaf))) (.split 20619844 (.split 20584804 (.split 20567317 .leaf .leaf) (.split 20602312 .leaf .leaf)) (.split 20654971 (.split 20637396 .leaf .leaf) (.split 20672568 .leaf .leaf))))))

private theorem ok_S044 : checkMTree witness_S044 19687533 20690187 = true := by
  decide +kernel

theorem sound_S044 {v : ℝ} (hv : (19687533 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (20690187 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S044 hv

end Sphere.Work.M813
