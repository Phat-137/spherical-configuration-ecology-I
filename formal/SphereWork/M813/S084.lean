import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S084 : MTree := (.split 83285530 (.split 82938332 (.split 82776062 (.split 82683265 (.split 82636848 .leaf (.split 82660058 .leaf .leaf)) (.split 82729671 (.split 82706470 .leaf .leaf) (.split 82752868 .leaf .leaf))) (.split 82845625 (.split 82799253 .leaf (.split 82822440 .leaf .leaf)) (.split 82891985 (.split 82868807 .leaf .leaf) (.split 82915160 .leaf .leaf)))) (.split 83100447 (.split 83007829 (.split 82961501 .leaf (.split 82984667 .leaf .leaf)) (.split 83054145 (.split 83030989 .leaf .leaf) (.split 83077297 .leaf .leaf))) (.split 83193013 (.split 83146736 (.split 83123593 .leaf .leaf) (.split 83169876 .leaf .leaf)) (.split 83239279 (.split 83216148 .leaf .leaf) (.split 83262406 .leaf .leaf))))) (.split 83632023 (.split 83447313 (.split 83354885 (.split 83308651 .leaf (.split 83331770 .leaf .leaf)) (.split 83401105 (.split 83377997 .leaf .leaf) (.split 83424211 .leaf .leaf))) (.split 83539693 (.split 83493509 (.split 83470412 .leaf .leaf) (.split 83516603 .leaf .leaf)) (.split 83585864 (.split 83562780 .leaf .leaf) (.split 83608945 .leaf .leaf)))) (.split 83793480 (.split 83701236 (.split 83655097 .leaf (.split 83678167 .leaf .leaf)) (.split 83747363 (.split 83724301 .leaf .leaf) (.split 83770423 .leaf .leaf))) (.split 83885674 (.split 83839583 (.split 83816533 .leaf .leaf) (.split 83862630 .leaf .leaf)) (.split 83931752 (.split 83908715 .leaf .leaf) (.split 83954786 .leaf .leaf))))))

private theorem ok_S084 : checkMTree witness_S084 82613635 83977818 = true := by
  decide +kernel

theorem sound_S084 {v : ℝ} (hv : (82613635 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (83977818 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S084 hv

end Sphere.Work.M813
