import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S052 : MTree := (.split 30949909 (.split 30518385 (.split 30318930 (.split 30205514 (.split 30148959 .leaf (.split 30177224 .leaf .leaf)) (.split 30262170 (.split 30233829 .leaf .leaf) (.split 30290537 .leaf .leaf))) (.split 30404260 (.split 30347348 .leaf (.split 30375791 .leaf .leaf)) (.split 30461271 (.split 30432754 .leaf .leaf) (.split 30489816 .leaf .leaf)))) (.split 30719068 (.split 30604241 (.split 30546978 .leaf (.split 30575596 .leaf .leaf)) (.split 30661604 (.split 30632910 .leaf .leaf) (.split 30690323 .leaf .leaf))) (.split 30834291 (.split 30776630 (.split 30747836 .leaf .leaf) (.split 30805449 .leaf .leaf)) (.split 30892050 (.split 30863159 .leaf .leaf) (.split 30920968 .leaf .leaf))))) (.split 31386960 (.split 31153186 (.split 31036882 (.split 30978876 .leaf (.split 31007867 .leaf .leaf)) (.split 31094984 (.split 31065921 .leaf .leaf) (.split 31124073 .leaf .leaf))) (.split 31269880 (.split 31211485 (.split 31182324 .leaf .leaf) (.split 31240670 .leaf .leaf)) (.split 31328372 (.split 31299114 .leaf .leaf) (.split 31357654 .leaf .leaf)))) (.split 31592772 (.split 31475022 (.split 31416290 .leaf (.split 31445643 .leaf .leaf)) (.split 31533850 (.split 31504424 .leaf .leaf) (.split 31563299 .leaf .leaf))) (.split 31710903 (.split 31651790 (.split 31622269 .leaf .leaf) (.split 31681335 .leaf .leaf)) (.split 31770109 (.split 31740494 .leaf .leaf) (.split 31799747 .leaf .leaf))))))

private theorem ok_S052 : checkMTree witness_S052 30120719 31829408 = true := by
  decide +kernel

theorem sound_S052 {v : ℝ} (hv : (30120719 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (31829408 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S052 hv

end Sphere.Work.M813
