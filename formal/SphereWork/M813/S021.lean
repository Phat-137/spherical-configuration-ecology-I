import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S021 : MTree := (.split 8594964 (.split 8536142 (.split 8508945 (.split 8493477 (.split 8485761 .leaf (.split 8489618 .leaf .leaf)) (.split 8501205 (.split 8497340 .leaf .leaf) (.split 8505074 .leaf .leaf))) (.split 8520582 (.split 8512822 .leaf (.split 8516700 .leaf .leaf)) (.split 8528355 (.split 8524467 .leaf .leaf) (.split 8532245 .leaf .leaf)))) (.split 8563499 (.split 8547847 (.split 8540040 .leaf (.split 8543942 .leaf .leaf)) (.split 8555665 (.split 8551756 .leaf .leaf) (.split 8559581 .leaf .leaf))) (.split 8579205 (.split 8571345 (.split 8567421 .leaf .leaf) (.split 8575274 .leaf .leaf)) (.split 8587078 (.split 8583140 .leaf .leaf) (.split 8591020 .leaf .leaf))))) (.split 8654543 (.split 8622673 (.split 8606819 (.split 8598913 .leaf (.split 8602863 .leaf .leaf)) (.split 8614740 (.split 8610777 .leaf .leaf) (.split 8618704 .leaf .leaf))) (.split 8638580 (.split 8630620 (.split 8626645 .leaf .leaf) (.split 8634599 .leaf .leaf)) (.split 8646555 (.split 8642567 .leaf .leaf) (.split 8650548 .leaf .leaf)))) (.split 8682609 (.split 8666551 (.split 8658543 .leaf (.split 8662545 .leaf .leaf)) (.split 8674573 (.split 8670560 .leaf .leaf) (.split 8678589 .leaf .leaf))) (.split 8698724 (.split 8690660 (.split 8686634 .leaf .leaf) (.split 8694691 .leaf .leaf)) (.split 8706801 (.split 8702761 .leaf .leaf) (.split 8710846 .leaf .leaf))))))

private theorem ok_S021 : checkMTree witness_S021 8481910 8714892 = true := by
  decide +kernel

theorem sound_S021 {v : ℝ} (hv : (8481910 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8714892 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S021 hv

end Sphere.Work.M813
