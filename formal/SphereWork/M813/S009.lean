import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S009 : MTree := (.split 6452879 (.split 6418498 (.split 6402574 (.split 6393508 (.split 6388984 .leaf (.split 6391246 .leaf .leaf)) (.split 6398038 (.split 6395772 .leaf .leaf) (.split 6400305 .leaf .leaf))) (.split 6409390 (.split 6404844 .leaf (.split 6407116 .leaf .leaf)) (.split 6413941 (.split 6411665 .leaf .leaf) (.split 6416219 .leaf .leaf)))) (.split 6434499 (.split 6425348 (.split 6420779 .leaf (.split 6423062 .leaf .leaf)) (.split 6429921 (.split 6427634 .leaf .leaf) (.split 6432209 .leaf .leaf))) (.split 6443676 (.split 6439084 (.split 6436791 .leaf .leaf) (.split 6441379 .leaf .leaf)) (.split 6448274 (.split 6445974 .leaf .leaf) (.split 6450575 .leaf .leaf))))) (.split 6487610 (.split 6469045 (.split 6459798 (.split 6455184 .leaf (.split 6457490 .leaf .leaf)) (.split 6464419 (.split 6462109 .leaf .leaf) (.split 6466732 .leaf .leaf))) (.split 6478316 (.split 6473676 (.split 6471360 .leaf .leaf) (.split 6475995 .leaf .leaf)) (.split 6482960 (.split 6480637 .leaf .leaf) (.split 6485285 .leaf .leaf)))) (.split 6503939 (.split 6494598 (.split 6489939 .leaf (.split 6492268 .leaf .leaf)) (.split 6499266 (.split 6496932 .leaf .leaf) (.split 6501601 .leaf .leaf))) (.split 6513304 (.split 6508617 (.split 6506278 .leaf .leaf) (.split 6510960 .leaf .leaf)) (.split 6517997 (.split 6515650 .leaf .leaf) (.split 6520346 .leaf .leaf))))))

private theorem ok_S009 : checkMTree witness_S009 6386724 6522696 = true := by
  decide +kernel

theorem sound_S009 {v : ℝ} (hv : (6386724 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6522696 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S009 hv

end Sphere.Work.M813
