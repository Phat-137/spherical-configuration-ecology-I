import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S054 : MTree := (.split 34524408 (.split 34054140 (.split 33836034 (.split 33711825 (.split 33649839 .leaf (.split 33680821 .leaf .leaf)) (.split 33773890 (.split 33742847 .leaf .leaf) (.split 33804952 .leaf .leaf))) (.split 33929392 (.split 33867134 .leaf (.split 33898254 .leaf .leaf)) (.split 33991727 (.split 33960550 .leaf .leaf) (.split 34022925 .leaf .leaf)))) (.split 34273156 (.split 34147901 (.split 34085375 .leaf (.split 34116628 .leaf .leaf)) (.split 34210497 (.split 34179191 .leaf .leaf) (.split 34241819 .leaf .leaf))) (.split 34398659 (.split 34335876 (.split 34304508 .leaf .leaf) (.split 34367259 .leaf .leaf)) (.split 34461503 (.split 34430074 .leaf .leaf) (.split 34492948 .leaf .leaf))))) (.split 34998072 (.split 34745048 (.split 34618878 (.split 34555883 .leaf (.split 34587372 .leaf .leaf)) (.split 34681933 (.split 34650398 .leaf .leaf) (.split 34713483 .leaf .leaf))) (.split 34871447 (.split 34808218 (.split 34776625 .leaf .leaf) (.split 34839826 .leaf .leaf)) (.split 34934732 (.split 34903083 .leaf .leaf) (.split 34966395 .leaf .leaf)))) (.split 35220191 (.split 35093183 (.split 35029762 .leaf (.split 35061465 .leaf .leaf)) (.split 35156660 (.split 35124915 .leaf .leaf) (.split 35188419 .leaf .leaf))) (.split 35347408 (.split 35283774 (.split 35251976 .leaf .leaf) (.split 35315584 .leaf .leaf)) (.split 35411092 (.split 35379244 .leaf .leaf) (.split 35442954 .leaf .leaf))))))

private theorem ok_S054 : checkMTree witness_S054 33618875 35474827 = true := by
  decide +kernel

theorem sound_S054 {v : ℝ} (hv : (33618875 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (35474827 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S054 hv

end Sphere.Work.M813
