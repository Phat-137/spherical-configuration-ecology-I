import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S022 : MTree := (.split 8833797 (.split 8771921 (.split 8743323 (.split 8727056 (.split 8718944 .leaf (.split 8722999 .leaf .leaf)) (.split 8735183 (.split 8731119 .leaf .leaf) (.split 8739252 .leaf .leaf))) (.split 8755558 (.split 8747399 .leaf (.split 8751476 .leaf .leaf)) (.split 8763733 (.split 8759644 .leaf .leaf) (.split 8767826 .leaf .leaf)))) (.split 8800697 (.split 8784234 (.split 8776022 .leaf (.split 8780126 .leaf .leaf)) (.split 8792458 (.split 8788345 .leaf .leaf) (.split 8796576 .leaf .leaf))) (.split 8817219 (.split 8808951 (.split 8804823 .leaf .leaf) (.split 8813083 .leaf .leaf)) (.split 8825502 (.split 8821358 .leaf .leaf) (.split 8829647 .leaf .leaf))))) (.split 8896479 (.split 8862946 (.split 8846268 (.split 8837951 .leaf (.split 8842108 .leaf .leaf)) (.split 8854600 (.split 8850432 .leaf .leaf) (.split 8858772 .leaf .leaf))) (.split 8879685 (.split 8871308 (.split 8867126 .leaf .leaf) (.split 8875494 .leaf .leaf)) (.split 8888074 (.split 8883877 .leaf .leaf) (.split 8892273 .leaf .leaf)))) (.split 8926012 (.split 8909115 (.split 8900688 .leaf (.split 8904898 .leaf .leaf)) (.split 8917555 (.split 8913332 .leaf .leaf) (.split 8921782 .leaf .leaf))) (.split 8942970 (.split 8934484 (.split 8930246 .leaf .leaf) (.split 8938724 .leaf .leaf)) (.split 8951470 (.split 8947218 .leaf .leaf) (.split 8955726 .leaf .leaf))))))

private theorem ok_S022 : checkMTree witness_S022 8714892 8959985 = true := by
  decide +kernel

theorem sound_S022 {v : ℝ} (hv : (8714892 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8959985 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S022 hv

end Sphere.Work.M813
