import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S088 : MTree := (.split 88682053 (.split 88345215 (.split 88187818 (.split 88097816 (.split 88052799 .leaf (.split 88075309 .leaf .leaf)) (.split 88142823 (.split 88120321 .leaf .leaf) (.split 88165322 .leaf .leaf))) (.split 88255290 (.split 88210311 .leaf (.split 88232802 .leaf .leaf)) (.split 88300258 (.split 88277776 .leaf .leaf) (.split 88322738 .leaf .leaf)))) (.split 88502481 (.split 88412630 (.split 88367689 .leaf (.split 88390161 .leaf .leaf)) (.split 88457561 (.split 88435097 .leaf .leaf) (.split 88480022 .leaf .leaf))) (.split 88592289 (.split 88547390 (.split 88524937 .leaf .leaf) (.split 88569841 .leaf .leaf)) (.split 88637176 (.split 88614734 .leaf .leaf) (.split 88659616 .leaf .leaf))))) (.split 89018288 (.split 88839037 (.split 88749347 (.split 88704487 .leaf (.split 88726918 .leaf .leaf)) (.split 88794198 (.split 88771774 .leaf .leaf) (.split 88816619 .leaf .leaf))) (.split 88928683 (.split 88883865 (.split 88861453 .leaf .leaf) (.split 88906276 .leaf .leaf)) (.split 88973490 (.split 88951088 .leaf .leaf) (.split 88995891 .leaf .leaf)))) (.split 89174993 (.split 89085464 (.split 89040683 .leaf (.split 89063075 .leaf .leaf)) (.split 89130234 (.split 89107850 .leaf .leaf) (.split 89152615 .leaf .leaf))) (.split 89264481 (.split 89219742 (.split 89197369 .leaf .leaf) (.split 89242113 .leaf .leaf)) (.split 89309209 (.split 89286846 .leaf .leaf) (.split 89331569 .leaf .leaf))))))

private theorem ok_S088 : checkMTree witness_S088 88030286 89353927 = true := by
  decide +kernel

theorem sound_S088 {v : ℝ} (hv : (88030286 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (89353927 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S088 hv

end Sphere.Work.M813
