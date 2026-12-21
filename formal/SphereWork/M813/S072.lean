import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S072 : MTree := (.split 65956940 (.split 65566387 (.split 65383726 (.split 65279234 (.split 65226955 .leaf (.split 65253097 .leaf .leaf)) (.split 65331491 (.split 65305365 .leaf .leaf) (.split 65357611 .leaf .leaf))) (.split 65462041 (.split 65409836 .leaf (.split 65435941 .leaf .leaf)) (.split 65514224 (.split 65488135 .leaf .leaf) (.split 65540308 .leaf .leaf)))) (.split 65748790 (.split 65644591 (.split 65592460 .leaf (.split 65618529 .leaf .leaf)) (.split 65696700 (.split 65670648 .leaf .leaf) (.split 65722748 .leaf .leaf))) (.split 65852907 (.split 65800859 (.split 65774827 .leaf .leaf) (.split 65826887 .leaf .leaf)) (.split 65904933 (.split 65878923 .leaf .leaf) (.split 65930940 .leaf .leaf))))) (.split 66346327 (.split 66138800 (.split 66034912 (.split 65982936 .leaf (.split 66008927 .leaf .leaf)) (.split 66086866 (.split 66060891 .leaf .leaf) (.split 66112836 .leaf .leaf))) (.split 66242605 (.split 66190712 (.split 66164759 .leaf .leaf) (.split 66216661 .leaf .leaf)) (.split 66294476 (.split 66268542 .leaf .leaf) (.split 66320404 .leaf .leaf)))) (.split 66527648 (.split 66424068 (.split 66372246 .leaf (.split 66398159 .leaf .leaf)) (.split 66475868 (.split 66449971 .leaf .leaf) (.split 66501761 .leaf .leaf))) (.split 66631149 (.split 66579409 (.split 66553531 .leaf .leaf) (.split 66605282 .leaf .leaf)) (.split 66682868 (.split 66657011 .leaf .leaf) (.split 66708721 .leaf .leaf))))))

private theorem ok_S072 : checkMTree witness_S072 65200808 66734568 = true := by
  decide +kernel

theorem sound_S072 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (66734568 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S072 hv

end Sphere.Work.M813
