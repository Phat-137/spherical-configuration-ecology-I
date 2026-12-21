import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S108 : MTree := (.split 113746932 (.split 113442724 (.split 113300671 (.split 113219472 (.split 113178866 .leaf (.split 113199170 .leaf .leaf)) (.split 113260074 (.split 113239774 .leaf .leaf) (.split 113280373 .leaf .leaf))) (.split 113361557 (.split 113320968 .leaf (.split 113341263 .leaf .leaf)) (.split 113402143 (.split 113381851 .leaf .leaf) (.split 113422434 .leaf .leaf)))) (.split 113584720 (.split 113503587 (.split 113463013 .leaf (.split 113483301 .leaf .leaf)) (.split 113544156 (.split 113523872 .leaf .leaf) (.split 113564439 .leaf .leaf))) (.split 113665834 (.split 113625279 (.split 113605000 .leaf .leaf) (.split 113645557 .leaf .leaf)) (.split 113706385 (.split 113686110 .leaf .leaf) (.split 113726659 .leaf .leaf))))) (.split 114050881 (.split 113888807 (.split 113807742 (.split 113767203 .leaf (.split 113787473 .leaf .leaf)) (.split 113848277 (.split 113828010 .leaf .leaf) (.split 113868543 .leaf .leaf))) (.split 113969853 (.split 113929332 (.split 113909070 .leaf .leaf) (.split 113949593 .leaf .leaf)) (.split 114010369 (.split 113990112 .leaf .leaf) (.split 114030626 .leaf .leaf)))) (.split 114192636 (.split 114111640 (.split 114071135 .leaf (.split 114091388 .leaf .leaf)) (.split 114152140 (.split 114131890 .leaf .leaf) (.split 114172389 .leaf .leaf))) (.split 114273615 (.split 114233128 (.split 114212883 .leaf .leaf) (.split 114253372 .leaf .leaf)) (.split 114314096 (.split 114293856 .leaf .leaf) (.split 114334336 .leaf .leaf))))))

private theorem ok_S108 : checkMTree witness_S108 113158561 114354574 = true := by
  decide +kernel

theorem sound_S108 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (114354574 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S108 hv

end Sphere.Work.M813
