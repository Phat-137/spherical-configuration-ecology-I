import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S015 : MTree := (.split 7382006 (.split 7337689 (.split 7314255 (.split 7302592 (.split 7296772 .leaf (.split 7299681 .leaf .leaf)) (.split 7308420 (.split 7305505 .leaf .leaf) (.split 7311336 .leaf .leaf))) (.split 7325953 (.split 7320100 (.split 7317176 .leaf .leaf) (.split 7323025 .leaf .leaf)) (.split 7331817 (.split 7328884 .leaf .leaf) (.split 7334751 .leaf .leaf)))) (.split 7358308 (.split 7346512 (.split 7340627 .leaf (.split 7343569 .leaf .leaf)) (.split 7352404 (.split 7349458 .leaf .leaf) (.split 7355356 .leaf .leaf))) (.split 7370139 (.split 7364218 (.split 7361262 .leaf .leaf) (.split 7367177 .leaf .leaf)) (.split 7376067 (.split 7373102 .leaf .leaf) (.split 7379037 .leaf .leaf))))) (.split 7426831 (.split 7402860 (.split 7390930 (.split 7384979 .leaf (.split 7387952 .leaf .leaf)) (.split 7396890 (.split 7393909 .leaf .leaf) (.split 7399874 .leaf .leaf))) (.split 7414827 (.split 7408838 (.split 7405848 .leaf .leaf) (.split 7411831 .leaf .leaf)) (.split 7420824 (.split 7417825 .leaf .leaf) (.split 7423826 .leaf .leaf)))) (.split 7447923 (.split 7435855 (.split 7429836 .leaf (.split 7432845 .leaf .leaf)) (.split 7441885 (.split 7438869 .leaf .leaf) (.split 7444902 .leaf .leaf))) (.split 7460026 (.split 7453970 (.split 7450946 .leaf .leaf) (.split 7456997 .leaf .leaf)) (.split 7466092 (.split 7463058 .leaf .leaf) (.split 7469129 .leaf .leaf))))))

private theorem ok_S015 : checkMTree witness_S015 7293865 7472170 = true := by
  decide +kernel

theorem sound_S015 {v : ℝ} (hv : (7293865 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7472170 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S015 hv

end Sphere.Work.M813
