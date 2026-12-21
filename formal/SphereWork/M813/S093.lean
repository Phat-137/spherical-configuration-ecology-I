import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S093 : MTree := (.split 95191485 (.split 94865439 (.split 94713115 (.split 94626024 (.split 94582465 .leaf (.split 94604245 .leaf .leaf)) (.split 94669574 (.split 94647801 .leaf .leaf) (.split 94691346 .leaf .leaf))) (.split 94778410 (.split 94734882 .leaf (.split 94756647 .leaf .leaf)) (.split 94821929 (.split 94800171 .leaf .leaf) (.split 94843685 .leaf .leaf)))) (.split 95017657 (.split 94930688 (.split 94887191 .leaf (.split 94908941 .leaf .leaf)) (.split 94974177 (.split 94952434 .leaf .leaf) (.split 94995918 .leaf .leaf))) (.split 95104588 (.split 95061127 (.split 95039393 .leaf .leaf) (.split 95082859 .leaf .leaf)) (.split 95148041 (.split 95126316 .leaf .leaf) (.split 95169764 .leaf .leaf))))) (.split 95517033 (.split 95343468 (.split 95256633 (.split 95213203 .leaf (.split 95234919 .leaf .leaf)) (.split 95300055 (.split 95278345 .leaf .leaf) (.split 95321762 .leaf .leaf))) (.split 95430268 (.split 95386872 (.split 95365171 .leaf .leaf) (.split 95408571 .leaf .leaf)) (.split 95473654 (.split 95451962 .leaf .leaf) (.split 95495345 .leaf .leaf)))) (.split 95668792 (.split 95582086 (.split 95538719 .leaf (.split 95560403 .leaf .leaf)) (.split 95625443 (.split 95603766 .leaf .leaf) (.split 95647118 .leaf .leaf))) (.split 95755461 (.split 95712130 (.split 95690462 .leaf .leaf) (.split 95733796 .leaf .leaf)) (.split 95798784 (.split 95777123 .leaf .leaf) (.split 95820442 .leaf .leaf))))))

private theorem ok_S093 : checkMTree witness_S093 94560681 95842098 = true := by
  decide +kernel

theorem sound_S093 {v : ℝ} (hv : (94560681 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (95842098 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S093 hv

end Sphere.Work.M813
