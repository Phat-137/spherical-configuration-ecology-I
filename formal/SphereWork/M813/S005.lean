import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S005 : MTree := (.split 5947723 (.split 5918291 (.split 5904651 (.split 5896882 (.split 5893005 .leaf (.split 5894943 .leaf .leaf)) (.split 5900764 (.split 5898823 .leaf .leaf) (.split 5902706 .leaf .leaf))) (.split 5910490 (.split 5906595 .leaf (.split 5908540 .leaf .leaf)) (.split 5914388 (.split 5912438 .leaf .leaf) (.split 5916339 .leaf .leaf)))) (.split 5931991 (.split 5924153 (.split 5920244 .leaf (.split 5922198 .leaf .leaf)) (.split 5928069 (.split 5926111 .leaf .leaf) (.split 5930030 .leaf .leaf))) (.split 5939849 (.split 5935917 (.split 5933954 .leaf .leaf) (.split 5937883 .leaf .leaf)) (.split 5943782 (.split 5941815 .leaf .leaf) (.split 5945752 .leaf .leaf))))) (.split 5977442 (.split 5961557 (.split 5953644 (.split 5949695 .leaf (.split 5951669 .leaf .leaf)) (.split 5957599 (.split 5955622 .leaf .leaf) (.split 5959577 .leaf .leaf))) (.split 5969490 (.split 5965522 (.split 5963539 .leaf .leaf) (.split 5967506 .leaf .leaf)) (.split 5973464 (.split 5971476 .leaf .leaf) (.split 5975452 .leaf .leaf)))) (.split 5991405 (.split 5983419 (.split 5979434 .leaf (.split 5981426 .leaf .leaf)) (.split 5987409 (.split 5985414 .leaf .leaf) (.split 5989406 .leaf .leaf))) (.split 5999411 (.split 5995405 (.split 5993405 .leaf .leaf) (.split 5997408 .leaf .leaf)) (.split 6003424 (.split 6001418 .leaf .leaf) (.split 6005432 .leaf .leaf))))))

private theorem ok_S005 : checkMTree witness_S005 5891069 6007441 = true := by
  decide +kernel

theorem sound_S005 {v : ℝ} (hv : (5891069 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6007441 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S005 hv

end Sphere.Work.M813
