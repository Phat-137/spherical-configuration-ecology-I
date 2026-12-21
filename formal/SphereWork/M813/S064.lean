import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S064 : MTree := (.split 53002394 (.split 52567039 (.split 52363279 (.split 52246673 (.split 52188325 .leaf (.split 52217503 .leaf .leaf)) (.split 52304993 (.split 52275837 .leaf .leaf) (.split 52334139 .leaf .leaf))) (.split 52450651 (.split 52392411 .leaf (.split 52421535 .leaf .leaf)) (.split 52508861 (.split 52479760 .leaf .leaf) (.split 52537954 .leaf .leaf)))) (.split 52770419 (.split 52654248 (.split 52596117 .leaf (.split 52625186 .leaf .leaf)) (.split 52712349 (.split 52683302 .leaf .leaf) (.split 52741388 .leaf .leaf))) (.split 52886466 (.split 52828458 (.split 52799442 .leaf .leaf) (.split 52857466 .leaf .leaf)) (.split 52944446 (.split 52915460 .leaf .leaf) (.split 52973424 .leaf .leaf))))) (.split 53436042 (.split 53204975 (.split 53089260 (.split 53031357 .leaf (.split 53060312 .leaf .leaf)) (.split 53147133 (.split 53118200 .leaf .leaf) (.split 53176058 .leaf .leaf))) (.split 53320569 (.split 53262787 (.split 53233885 .leaf .leaf) (.split 53291682 .leaf .leaf)) (.split 53378320 (.split 53349448 .leaf .leaf) (.split 53407185 .leaf .leaf)))) (.split 53637834 (.split 53522569 (.split 53464893 .leaf (.split 53493734 .leaf .leaf)) (.split 53580216 (.split 53551396 .leaf .leaf) (.split 53609028 .leaf .leaf))) (.split 53752979 (.split 53695421 (.split 53666631 .leaf .leaf) (.split 53724203 .leaf .leaf)) (.split 53810507 (.split 53781747 .leaf .leaf) (.split 53839260 .leaf .leaf))))))

private theorem ok_S064 : checkMTree witness_S064 52159139 53868006 = true := by
  decide +kernel

theorem sound_S064 {v : ℝ} (hv : (52159139 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (53868006 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S064 hv

end Sphere.Work.M813
