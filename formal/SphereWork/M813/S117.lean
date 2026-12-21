import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S117 : MTree := (.split 124390903 (.split 124094088 (.split 123955518 (.split 123876322 (.split 123836718 .leaf (.split 123856520 .leaf .leaf)) (.split 123915922 (.split 123896122 .leaf .leaf) (.split 123935720 .leaf .leaf))) (.split 124014910 (.split 123975316 .leaf (.split 123995114 .leaf .leaf)) (.split 124054500 (.split 124034705 .leaf .leaf) (.split 124074294 .leaf .leaf)))) (.split 124232621 (.split 124153464 (.split 124113881 .leaf (.split 124133673 .leaf .leaf)) (.split 124193045 (.split 124173255 .leaf .leaf) (.split 124212834 .leaf .leaf))) (.split 124311768 (.split 124272196 (.split 124252409 .leaf .leaf) (.split 124291982 .leaf .leaf)) (.split 124351337 (.split 124331553 .leaf .leaf) (.split 124371120 .leaf .leaf))))) (.split 124687564 (.split 124529363 (.split 124450247 (.split 124410685 .leaf (.split 124430466 .leaf .leaf)) (.split 124489806 (.split 124470027 .leaf .leaf) (.split 124509585 .leaf .leaf))) (.split 124608469 (.split 124568917 (.split 124549140 .leaf .leaf) (.split 124588693 .leaf .leaf)) (.split 124648018 (.split 124628243 .leaf .leaf) (.split 124667791 .leaf .leaf)))) (.split 124825953 (.split 124746877 (.split 124707336 .leaf (.split 124727107 .leaf .leaf)) (.split 124786416 (.split 124766647 .leaf .leaf) (.split 124806185 .leaf .leaf))) (.split 124905018 (.split 124865487 (.split 124845720 .leaf .leaf) (.split 124885253 .leaf .leaf)) (.split 124944546 (.split 124924782 .leaf .leaf) (.split 124964309 .leaf .leaf))))))

private theorem ok_S117 : checkMTree witness_S117 123816915 124984071 = true := by
  decide +kernel

theorem sound_S117 {v : ℝ} (hv : (123816915 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (124984071 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S117 hv

end Sphere.Work.M813
