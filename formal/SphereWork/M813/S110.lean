import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S110 : MTree := (.split 116131245 (.split 115828992 (.split 115687859 (.split 115607188 (.split 115566847 .leaf (.split 115587018 .leaf .leaf)) (.split 115647525 (.split 115627357 .leaf .leaf) (.split 115667692 .leaf .leaf))) (.split 115748351 (.split 115708024 .leaf (.split 115728188 .leaf .leaf)) (.split 115788674 (.split 115768513 .leaf .leaf) (.split 115808834 .leaf .leaf)))) (.split 115970072 (.split 115889460 (.split 115849149 .leaf (.split 115869305 .leaf .leaf)) (.split 115929768 (.split 115909614 .leaf .leaf) (.split 115949921 .leaf .leaf))) (.split 116050666 (.split 116010371 (.split 115990222 .leaf .leaf) (.split 116030519 .leaf .leaf)) (.split 116090957 (.split 116070812 .leaf .leaf) (.split 116111101 .leaf .leaf))))) (.split 116433265 (.split 116272216 (.split 116191668 (.split 116151387 .leaf (.split 116171528 .leaf .leaf)) (.split 116231943 (.split 116211806 .leaf .leaf) (.split 116252080 .leaf .leaf))) (.split 116352749 (.split 116312485 (.split 116292351 .leaf .leaf) (.split 116332618 .leaf .leaf)) (.split 116393009 (.split 116372879 .leaf .leaf) (.split 116413138 .leaf .leaf)))) (.split 116574129 (.split 116493642 (.split 116453392 .leaf (.split 116473518 .leaf .leaf)) (.split 116533887 (.split 116513765 .leaf .leaf) (.split 116554009 .leaf .leaf))) (.split 116654600 (.split 116614367 (.split 116594249 .leaf .leaf) (.split 116634484 .leaf .leaf)) (.split 116694830 (.split 116674715 .leaf .leaf) (.split 116714943 .leaf .leaf))))))

private theorem ok_S110 : checkMTree witness_S110 115546675 116735056 = true := by
  decide +kernel

theorem sound_S110 {v : ℝ} (hv : (115546675 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (116735056 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S110 hv

end Sphere.Work.M813
