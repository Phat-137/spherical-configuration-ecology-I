import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S024 : MTree := (.split 9354612 (.split 9285886 (.split 9254131 (.split 9236072 (.split 9227069 .leaf (.split 9231569 .leaf .leaf)) (.split 9245093 (.split 9240580 .leaf .leaf) (.split 9249609 .leaf .leaf))) (.split 9267714 (.split 9258655 .leaf (.split 9263183 .leaf .leaf)) (.split 9276792 (.split 9272251 .leaf .leaf) (.split 9281338 .leaf .leaf)))) (.split 9317843 (.split 9299558 (.split 9290439 .leaf (.split 9294997 .leaf .leaf)) (.split 9308691 (.split 9304121 .leaf .leaf) (.split 9313264 .leaf .leaf))) (.split 9336194 (.split 9327008 (.split 9322424 .leaf .leaf) (.split 9331599 .leaf .leaf)) (.split 9345394 (.split 9340792 .leaf .leaf) (.split 9350001 .leaf .leaf))))) (.split 9424274 (.split 9387002 (.split 9368468 (.split 9359227 .leaf (.split 9363845 .leaf .leaf)) (.split 9377726 (.split 9373094 .leaf .leaf) (.split 9382362 .leaf .leaf))) (.split 9405604 (.split 9396295 (.split 9391647 .leaf .leaf) (.split 9400947 .leaf .leaf)) (.split 9414929 (.split 9410264 .leaf .leaf) (.split 9419600 .leaf .leaf)))) (.split 9457109 (.split 9438320 (.split 9428952 .leaf (.split 9433633 .leaf .leaf)) (.split 9447705 (.split 9443011 .leaf .leaf) (.split 9452405 .leaf .leaf))) (.split 9475967 (.split 9466529 (.split 9461816 .leaf .leaf) (.split 9471246 .leaf .leaf)) (.split 9485420 (.split 9480692 .leaf .leaf) (.split 9490155 .leaf .leaf))))))

private theorem ok_S024 : checkMTree witness_S024 9222572 9494892 = true := by
  decide +kernel

theorem sound_S024 {v : ℝ} (hv : (9222572 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (9494892 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S024 hv

end Sphere.Work.M813
