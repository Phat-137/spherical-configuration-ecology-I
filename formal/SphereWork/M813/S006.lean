import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S006 : MTree := (.split 6066266 (.split 6035703 (.split 6021539 (.split 6013476 (.split 6009451 .leaf (.split 6011463 .leaf .leaf)) (.split 6017505 (.split 6015490 .leaf .leaf) (.split 6019522 .leaf .leaf))) (.split 6027602 (.split 6023560 .leaf (.split 6025580 .leaf .leaf)) (.split 6031649 (.split 6029625 .leaf .leaf) (.split 6033675 .leaf .leaf)))) (.split 6049932 (.split 6041793 (.split 6037732 .leaf (.split 6039762 .leaf .leaf)) (.split 6045860 (.split 6043826 .leaf .leaf) (.split 6047895 .leaf .leaf))) (.split 6058090 (.split 6054008 (.split 6051970 .leaf .leaf) (.split 6056048 .leaf .leaf)) (.split 6062174 (.split 6060131 .leaf .leaf) (.split 6064220 .leaf .leaf))))) (.split 6097132 (.split 6080633 (.split 6072416 (.split 6068316 .leaf (.split 6070365 .leaf .leaf)) (.split 6076521 (.split 6074468 .leaf .leaf) (.split 6078576 .leaf .leaf))) (.split 6088873 (.split 6084750 (.split 6082691 .leaf .leaf) (.split 6086810 .leaf .leaf)) (.split 6092998 (.split 6090935 .leaf .leaf) (.split 6095065 .leaf .leaf)))) (.split 6111638 (.split 6103340 (.split 6099199 .leaf (.split 6101268 .leaf .leaf)) (.split 6107485 (.split 6105411 .leaf .leaf) (.split 6109561 .leaf .leaf))) (.split 6119956 (.split 6115795 (.split 6113715 .leaf .leaf) (.split 6117874 .leaf .leaf)) (.split 6124124 (.split 6122039 .leaf .leaf) (.split 6126209 .leaf .leaf))))))

private theorem ok_S006 : checkMTree witness_S006 6007441 6128295 = true := by
  decide +kernel

theorem sound_S006 {v : ℝ} (hv : (6007441 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6128295 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S006 hv

end Sphere.Work.M813
