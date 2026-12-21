import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S140 : MTree := (.split 150933735 (.split 150642054 (.split 150505948 (.split 150428177 (.split 150389293 .leaf (.split 150408735 .leaf .leaf)) (.split 150467062 (.split 150447619 .leaf .leaf) (.split 150486505 .leaf .leaf))) (.split 150564277 (.split 150525391 .leaf (.split 150544834 .leaf .leaf)) (.split 150603165 (.split 150583721 .leaf .leaf) (.split 150622610 .leaf .leaf)))) (.split 150778167 (.split 150700387 (.split 150661498 .leaf (.split 150680942 .leaf .leaf)) (.split 150739276 (.split 150719832 .leaf .leaf) (.split 150758721 .leaf .leaf))) (.split 150855950 (.split 150817058 (.split 150797612 .leaf .leaf) (.split 150836504 .leaf .leaf)) (.split 150894842 (.split 150875396 .leaf .leaf) (.split 150914288 .leaf .leaf))))) (.split 151225452 (.split 151069865 (.split 150992076 (.split 150953182 .leaf (.split 150972629 .leaf .leaf)) (.split 151030970 (.split 151011523 .leaf .leaf) (.split 151050417 .leaf .leaf))) (.split 151147656 (.split 151108760 (.split 151089313 .leaf .leaf) (.split 151128208 .leaf .leaf)) (.split 151186554 (.split 151167105 .leaf .leaf) (.split 151206003 .leaf .leaf)))) (.split 151361601 (.split 151283801 (.split 151244901 .leaf (.split 151264351 .leaf .leaf)) (.split 151322701 (.split 151303251 .leaf .leaf) (.split 151342151 .leaf .leaf))) (.split 151439405 (.split 151400503 (.split 151381052 .leaf .leaf) (.split 151419954 .leaf .leaf)) (.split 151478307 (.split 151458856 .leaf .leaf) (.split 151497758 .leaf .leaf))))))

private theorem ok_S140 : checkMTree witness_S140 150369851 151517209 = true := by
  decide +kernel

theorem sound_S140 {v : ℝ} (hv : (150369851 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (151517209 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S140 hv

end Sphere.Work.M813
