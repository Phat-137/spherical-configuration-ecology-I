import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S124 : MTree := (.split 132529325 (.split 132235974 (.split 132099044 (.split 132020789 (.split 131981658 .leaf (.split 132001224 .leaf .leaf)) (.split 132059918 (.split 132040354 .leaf .leaf) (.split 132079481 .leaf .leaf))) (.split 132157732 (.split 132118608 .leaf (.split 132138170 .leaf .leaf)) (.split 132196854 (.split 132177293 .leaf .leaf) (.split 132216414 .leaf .leaf)))) (.split 132372884 (.split 132294652 (.split 132255533 .leaf (.split 132275092 .leaf .leaf)) (.split 132333768 (.split 132314210 .leaf .leaf) (.split 132353326 .leaf .leaf))) (.split 132451107 (.split 132411997 (.split 132392441 .leaf .leaf) (.split 132431552 .leaf .leaf)) (.split 132490216 (.split 132470662 .leaf .leaf) (.split 132509770 .leaf .leaf))))) (.split 132822586 (.split 132666191 (.split 132587984 (.split 132548878 .leaf (.split 132568431 .leaf .leaf)) (.split 132627088 (.split 132607536 .leaf .leaf) (.split 132646640 .leaf .leaf))) (.split 132744392 (.split 132705292 (.split 132685742 .leaf .leaf) (.split 132724842 .leaf .leaf)) (.split 132783490 (.split 132763941 .leaf .leaf) (.split 132803038 .leaf .leaf)))) (.split 132959408 (.split 132881226 (.split 132842133 .leaf (.split 132861680 .leaf .leaf)) (.split 132920318 (.split 132900772 .leaf .leaf) (.split 132939863 .leaf .leaf))) (.split 133037584 (.split 132998497 (.split 132978953 .leaf .leaf) (.split 133018041 .leaf .leaf)) (.split 133076671 (.split 133057128 .leaf .leaf) (.split 133096214 .leaf .leaf))))))

private theorem ok_S124 : checkMTree witness_S124 131962093 133115756 = true := by
  decide +kernel

theorem sound_S124 {v : ℝ} (hv : (131962093 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (133115756 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S124 hv

end Sphere.Work.M813
