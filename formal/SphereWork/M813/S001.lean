import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S001 : MTree := (.split 5514947 (.split 5489480 (.split 5477673 (.split 5470949 (.split 5467593 .leaf (.split 5469270 .leaf .leaf)) (.split 5474308 (.split 5472628 .leaf .leaf) (.split 5475989 .leaf .leaf))) (.split 5482727 (.split 5479357 .leaf (.split 5481042 .leaf .leaf)) (.split 5486101 (.split 5484413 .leaf .leaf) (.split 5487790 .leaf .leaf)))) (.split 5501338 (.split 5494556 (.split 5491171 .leaf (.split 5492864 .leaf .leaf)) (.split 5497945 (.split 5496250 .leaf .leaf) (.split 5499640 .leaf .leaf))) (.split 5508134 (.split 5504733 (.split 5503035 .leaf .leaf) (.split 5506434 .leaf .leaf)) (.split 5511538 (.split 5509835 .leaf .leaf) (.split 5513242 .leaf .leaf))))) (.split 5540640 (.split 5526910 (.split 5520068 (.split 5516653 .leaf (.split 5518360 .leaf .leaf)) (.split 5523487 (.split 5521777 .leaf .leaf) (.split 5525198 .leaf .leaf))) (.split 5533767 (.split 5530335 (.split 5528622 .leaf .leaf) (.split 5532050 .leaf .leaf)) (.split 5537201 (.split 5535483 .leaf .leaf) (.split 5538920 .leaf .leaf)))) (.split 5552711 (.split 5545807 (.split 5542361 .leaf (.split 5544083 .leaf .leaf)) (.split 5549258 (.split 5547530 .leaf .leaf) (.split 5550985 .leaf .leaf))) (.split 5559631 (.split 5556169 (.split 5554440 .leaf .leaf) (.split 5557899 .leaf .leaf)) (.split 5563098 (.split 5561364 .leaf .leaf) (.split 5564832 .leaf .leaf))))))

private theorem ok_S001 : checkMTree witness_S001 5465916 5566567 = true := by
  decide +kernel

theorem sound_S001 {v : ℝ} (hv : (5465916 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5566567 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S001 hv

end Sphere.Work.M813
