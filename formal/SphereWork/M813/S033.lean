import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S033 : MTree := (.split 12561742 (.split 12445323 (.split 12391638 (.split 12361142 (.split 12345943 .leaf (.split 12353538 .leaf .leaf)) (.split 12376374 (.split 12368754 .leaf .leaf) (.split 12384002 .leaf .leaf))) (.split 12414596 (.split 12399282 .leaf (.split 12406936 .leaf .leaf)) (.split 12429943 (.split 12422265 .leaf .leaf) (.split 12437629 .leaf .leaf)))) (.split 12499416 (.split 12468456 (.split 12453025 .leaf (.split 12460736 .leaf .leaf)) (.split 12483919 (.split 12476184 .leaf .leaf) (.split 12491663 .leaf .leaf))) (.split 12530511 (.split 12514947 (.split 12507178 .leaf .leaf) (.split 12522725 .leaf .leaf)) (.split 12546111 (.split 12538306 .leaf .leaf) (.split 12553922 .leaf .leaf))))) (.split 12680074 (.split 12616722 (.split 12585254 (.split 12569571 .leaf (.split 12577407 .leaf .leaf)) (.split 12600971 (.split 12593108 .leaf .leaf) (.split 12608842 .leaf .leaf))) (.split 12648329 (.split 12632508 (.split 12624610 .leaf .leaf) (.split 12640413 .leaf .leaf)) (.split 12664183 (.split 12656252 .leaf .leaf) (.split 12672125 .leaf .leaf)))) (.split 12735965 (.split 12703974 (.split 12688032 .leaf (.split 12695999 .leaf .leaf)) (.split 12719951 (.split 12711958 .leaf .leaf) (.split 12727953 .leaf .leaf))) (.split 12768094 (.split 12752012 (.split 12743983 .leaf .leaf) (.split 12760048 .leaf .leaf)) (.split 12784213 (.split 12776149 .leaf .leaf) (.split 12792285 .leaf .leaf))))))

private theorem ok_S033 : checkMTree witness_S033 12338357 12800367 = true := by
  decide +kernel

theorem sound_S033 {v : ℝ} (hv : (12338357 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (12800367 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S033 hv

end Sphere.Work.M813
