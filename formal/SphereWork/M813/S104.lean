import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S104 : MTree := (.split 108928575 (.split 108619858 (.split 108475682 (.split 108393265 (.split 108352048 .leaf (.split 108372657 .leaf .leaf)) (.split 108434476 (.split 108413871 .leaf .leaf) (.split 108455080 .leaf .leaf))) (.split 108537480 (.split 108496283 .leaf (.split 108516882 .leaf .leaf)) (.split 108578672 (.split 108558076 .leaf .leaf) (.split 108599266 .leaf .leaf)))) (.split 108763964 (.split 108681626 (.split 108640449 .leaf (.split 108661038 .leaf .leaf)) (.split 108722797 (.split 108702212 .leaf .leaf) (.split 108743381 .leaf .leaf))) (.split 108846281 (.split 108805126 (.split 108784546 .leaf .leaf) (.split 108825704 .leaf .leaf)) (.split 108887431 (.split 108866857 .leaf .leaf) (.split 108908004 .leaf .leaf))))) (.split 109236984 (.split 109072537 (.split 108990282 (.split 108949145 .leaf (.split 108969714 .leaf .leaf)) (.split 109031413 (.split 109010848 .leaf .leaf) (.split 109051976 .leaf .leaf))) (.split 109154771 (.split 109113657 (.split 109093097 .leaf .leaf) (.split 109134214 .leaf .leaf)) (.split 109195880 (.split 109175326 .leaf .leaf) (.split 109216433 .leaf .leaf)))) (.split 109380801 (.split 109298630 (.split 109257535 .leaf (.split 109278083 .leaf .leaf)) (.split 109339718 (.split 109319175 .leaf .leaf) (.split 109360260 .leaf .leaf))) (.split 109462950 (.split 109421879 (.split 109401340 .leaf .leaf) (.split 109442415 .leaf .leaf)) (.split 109504016 (.split 109483484 .leaf .leaf) (.split 109524548 .leaf .leaf))))))

private theorem ok_S104 : checkMTree witness_S104 108331437 109545079 = true := by
  decide +kernel

theorem sound_S104 {v : ℝ} (hv : (108331437 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (109545079 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S104 hv

end Sphere.Work.M813
