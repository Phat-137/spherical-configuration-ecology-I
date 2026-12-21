import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S043 : MTree := (.split 19205465 (.split 18971150 (.split 18863301 (.split 18802095 (.split 18771608 .leaf (.split 18786841 .leaf .leaf)) (.split 18832660 (.split 18817368 .leaf .leaf) (.split 18847971 .leaf .leaf))) (.split 18909407 (.split 18878650 .leaf (.split 18894019 .leaf .leaf)) (.split 18940241 (.split 18924814 .leaf .leaf) (.split 18955686 .leaf .leaf)))) (.split 19079948 (.split 19017660 (.split 18986634 .leaf (.split 19002137 .leaf .leaf)) (.split 19048765 (.split 19033202 .leaf .leaf) (.split 19064346 .leaf .leaf))) (.split 19142549 (.split 19111209 (.split 19095569 .leaf .leaf) (.split 19126869 .leaf .leaf)) (.split 19173968 (.split 19158249 .leaf .leaf) (.split 19189707 .leaf .leaf))))) (.split 19444231 (.split 19316330 (.split 19252859 (.split 19221243 .leaf (.split 19237041 .leaf .leaf)) (.split 19284555 (.split 19268698 .leaf .leaf) (.split 19300432 .leaf .leaf))) (.split 19380120 (.split 19348185 (.split 19332246 .leaf .leaf) (.split 19364142 .leaf .leaf)) (.split 19412136 (.split 19396118 .leaf .leaf) (.split 19428173 .leaf .leaf)))) (.split 19557201 (.split 19492525 (.split 19460309 .leaf (.split 19476407 .leaf .leaf)) (.split 19524822 (.split 19508664 .leaf .leaf) (.split 19541002 .leaf .leaf))) (.split 19622204 (.split 19589661 (.split 19573421 .leaf .leaf) (.split 19605923 .leaf .leaf)) (.split 19654827 (.split 19638505 .leaf .leaf) (.split 19671169 .leaf .leaf))))))

private theorem ok_S043 : checkMTree witness_S043 18756392 19687533 = true := by
  decide +kernel

theorem sound_S043 {v : ℝ} (hv : (18756392 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (19687533 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S043 hv

end Sphere.Work.M813
