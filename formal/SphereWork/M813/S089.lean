import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S089 : MTree := (.split 90001161 (.split 89666657 (.split 89510356 (.split 89420983 (.split 89376281 .leaf (.split 89398633 .leaf .leaf)) (.split 89465675 (.split 89443330 .leaf .leaf) (.split 89488017 .leaf .leaf))) (.split 89577359 (.split 89532693 .leaf (.split 89555027 .leaf .leaf)) (.split 89622013 (.split 89599687 .leaf .leaf) (.split 89644336 .leaf .leaf)))) (.split 89822833 (.split 89733606 (.split 89688976 .leaf (.split 89711292 .leaf .leaf)) (.split 89778225 (.split 89755917 .leaf .leaf) (.split 89800530 .leaf .leaf))) (.split 89912019 (.split 89867431 (.split 89845133 .leaf .leaf) (.split 89889727 .leaf .leaf)) (.split 89956595 (.split 89934308 .leaf .leaf) (.split 89978879 .leaf .leaf))))) (.split 90335085 (.split 90157064 (.split 90067991 (.split 90023441 .leaf (.split 90045717 .leaf .leaf)) (.split 90112533 (.split 90090263 .leaf .leaf) (.split 90134799 .leaf .leaf))) (.split 90246095 (.split 90201584 (.split 90179325 .leaf .leaf) (.split 90223841 .leaf .leaf)) (.split 90290595 (.split 90268346 .leaf .leaf) (.split 90312842 .leaf .leaf)))) (.split 90490718 (.split 90401800 (.split 90357326 .leaf (.split 90379564 .leaf .leaf)) (.split 90446264 (.split 90424033 .leaf .leaf) (.split 90468492 .leaf .leaf))) (.split 90579597 (.split 90535162 (.split 90512942 .leaf .leaf) (.split 90557381 .leaf .leaf)) (.split 90624021 (.split 90601810 .leaf .leaf) (.split 90646229 .leaf .leaf))))))

private theorem ok_S089 : checkMTree witness_S089 89353927 90668434 = true := by
  decide +kernel

theorem sound_S089 {v : ℝ} (hv : (89353927 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S089 hv

end Sphere.Work.M813
