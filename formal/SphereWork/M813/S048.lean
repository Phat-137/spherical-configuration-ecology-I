import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S048 : MTree := (.split 24847613 (.split 24510183 (.split 24354740 (.split 24266490 (.split 24222523 .leaf (.split 24244494 .leaf .leaf)) (.split 24310563 (.split 24288514 .leaf .leaf) (.split 24332639 .leaf .leaf))) (.split 24421201 (.split 24376868 .leaf (.split 24399021 .leaf .leaf)) (.split 24465640 (.split 24443407 .leaf .leaf) (.split 24487898 .leaf .leaf)))) (.split 24666912 (.split 24577195 (.split 24532494 .leaf (.split 24554831 .leaf .leaf)) (.split 24622001 (.split 24599586 .leaf .leaf) (.split 24644443 .leaf .leaf))) (.split 24757050 (.split 24711928 (.split 24689407 .leaf .leaf) (.split 24734476 .leaf .leaf)) (.split 24802279 (.split 24779651 .leaf .leaf) (.split 24824933 .leaf .leaf))))) (.split 25190999 (.split 25007116 (.split 24915814 (.split 24870319 .leaf (.split 24893054 .leaf .leaf)) (.split 24961412 (.split 24938600 .leaf .leaf) (.split 24984251 .leaf .leaf))) (.split 25098845 (.split 25052928 (.split 25030009 .leaf .leaf) (.split 25075874 .leaf .leaf)) (.split 25144869 (.split 25121844 .leaf .leaf) (.split 25167920 .leaf .leaf)))) (.split 25353296 (.split 25260395 (.split 25214104 .leaf (.split 25237237 .leaf .leaf)) (.split 25306793 (.split 25283581 .leaf .leaf) (.split 25330031 .leaf .leaf))) (.split 25446625 (.split 25399908 (.split 25376589 .leaf .leaf) (.split 25423253 .leaf .leaf)) (.split 25493448 (.split 25470022 .leaf .leaf) (.split 25516901 .leaf .leaf))))))

private theorem ok_S048 : checkMTree witness_S048 24200578 25540380 = true := by
  decide +kernel

theorem sound_S048 {v : ℝ} (hv : (24200578 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (25540380 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S048 hv

end Sphere.Work.M813
