import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S025 : MTree := (.split 9634202 (.split 9561681 (.split 9528179 (.split 9509132 (.split 9499634 .leaf (.split 9504381 .leaf .leaf)) (.split 9518647 (.split 9513888 .leaf .leaf) (.split 9523411 .leaf .leaf))) (.split 9542510 (.split 9532952 .leaf (.split 9537729 .leaf .leaf)) (.split 9552086 (.split 9547295 .leaf .leaf) (.split 9556881 .leaf .leaf)))) (.split 9595400 (.split 9576105 (.split 9566485 .leaf (.split 9571293 .leaf .leaf)) (.split 9585743 (.split 9580922 .leaf .leaf) (.split 9590569 .leaf .leaf))) (.split 9614767 (.split 9605074 (.split 9600234 .leaf .leaf) (.split 9609918 .leaf .leaf)) (.split 9624476 (.split 9619619 .leaf .leaf) (.split 9629336 .leaf .leaf))))) (.split 9707733 (.split 9668391 (.split 9648827 (.split 9639073 .leaf (.split 9643948 .leaf .leaf)) (.split 9658600 (.split 9653711 .leaf .leaf) (.split 9663492 .leaf .leaf))) (.split 9688024 (.split 9678198 (.split 9673292 .leaf .leaf) (.split 9683109 .leaf .leaf)) (.split 9697869 (.split 9692945 .leaf .leaf) (.split 9702799 .leaf .leaf)))) (.split 9742397 (.split 9722561 (.split 9712672 .leaf (.split 9717614 .leaf .leaf)) (.split 9732470 (.split 9727514 .leaf .leaf) (.split 9737431 .leaf .leaf))) (.split 9762306 (.split 9752343 (.split 9747368 .leaf .leaf) (.split 9757321 .leaf .leaf)) (.split 9772289 (.split 9767296 .leaf .leaf) (.split 9777288 .leaf .leaf))))))

private theorem ok_S025 : checkMTree witness_S025 9494892 9782291 = true := by
  decide +kernel

theorem sound_S025 {v : ℝ} (hv : (9494892 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (9782291 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S025 hv

end Sphere.Work.M813
