import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S078 : MTree := (.split 74862230 (.split 74496029 (.split 74324822 (.split 74226900 (.split 74177914 .leaf (.split 74202410 .leaf .leaf)) (.split 74275869 (.split 74251387 .leaf .leaf) (.split 74300348 .leaf .leaf))) (.split 74398221 (.split 74349293 .leaf (.split 74373759 .leaf .leaf)) (.split 74447132 (.split 74422678 .leaf .leaf) (.split 74471582 .leaf .leaf)))) (.split 74667036 (.split 74569342 (.split 74520471 .leaf (.split 74544909 .leaf .leaf)) (.split 74618196 (.split 74593771 .leaf .leaf) (.split 74642618 .leaf .leaf))) (.split 74764665 (.split 74715859 (.split 74691450 .leaf .leaf) (.split 74740264 .leaf .leaf)) (.split 74813455 (.split 74789062 .leaf .leaf) (.split 74837844 .leaf .leaf))))) (.split 75227536 (.split 75032817 (.split 74935363 (.split 74886612 .leaf (.split 74910990 .leaf .leaf)) (.split 74984098 (.split 74959732 .leaf .leaf) (.split 75008459 .leaf .leaf))) (.split 75130208 (.split 75081520 (.split 75057171 .leaf .leaf) (.split 75105866 .leaf .leaf)) (.split 75178881 (.split 75154547 .leaf .leaf) (.split 75203211 .leaf .leaf)))) (.split 75397703 (.split 75300489 (.split 75251858 .leaf (.split 75276175 .leaf .leaf)) (.split 75349103 (.split 75324798 .leaf .leaf) (.split 75373405 .leaf .leaf))) (.split 75494855 (.split 75446286 (.split 75421997 .leaf .leaf) (.split 75470572 .leaf .leaf)) (.split 75543408 (.split 75519134 .leaf .leaf) (.split 75567678 .leaf .leaf))))))

private theorem ok_S078 : checkMTree witness_S078 74153415 75591945 = true := by
  decide +kernel

theorem sound_S078 {v : ℝ} (hv : (74153415 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (75591945 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S078 hv

end Sphere.Work.M813
