import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S070 : MTree := (.split 62825395 (.split 62425110 (.split 62237868 (.split 62130747 (.split 62077151 .leaf (.split 62103952 .leaf .leaf)) (.split 62184318 (.split 62157536 .leaf .leaf) (.split 62211096 .leaf .leaf))) (.split 62318148 (.split 62264634 .leaf (.split 62291394 .leaf .leaf)) (.split 62371640 (.split 62344897 .leaf .leaf) (.split 62398379 .leaf .leaf)))) (.split 62612070 (.split 62505269 (.split 62451835 .leaf (.split 62478555 .leaf .leaf)) (.split 62558680 (.split 62531977 .leaf .leaf) (.split 62585378 .leaf .leaf))) (.split 62718778 (.split 62665435 (.split 62638755 .leaf .leaf) (.split 62692109 .leaf .leaf)) (.split 62772097 (.split 62745440 .leaf .leaf) (.split 62798749 .leaf .leaf))))) (.split 63224404 (.split 63011758 (.split 62905299 (.split 62852035 .leaf (.split 62878670 .leaf .leaf)) (.split 62958540 (.split 62931922 .leaf .leaf) (.split 62985151 .leaf .leaf))) (.split 63118125 (.split 63064953 (.split 63038358 .leaf .leaf) (.split 63091542 .leaf .leaf)) (.split 63171276 (.split 63144703 .leaf .leaf) (.split 63197843 .leaf .leaf)))) (.split 63410174 (.split 63304053 (.split 63250959 .leaf (.split 63277509 .leaf .leaf)) (.split 63357125 (.split 63330592 .leaf .leaf) (.split 63383652 .leaf .leaf))) (.split 63516208 (.split 63463203 (.split 63436691 .leaf .leaf) (.split 63489708 .leaf .leaf)) (.split 63569191 (.split 63542702 .leaf .leaf) (.split 63595674 .leaf .leaf))))))

private theorem ok_S070 : checkMTree witness_S070 62050344 63622152 = true := by
  decide +kernel

theorem sound_S070 {v : ℝ} (hv : (62050344 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (63622152 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S070 hv

end Sphere.Work.M813
