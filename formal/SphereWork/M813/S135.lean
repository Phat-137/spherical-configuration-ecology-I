import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S135 : MTree := (.split 145201795 (.split 144910459 (.split 144755078 (.split 144677387 (.split 144638540 .leaf (.split 144657963 .leaf .leaf)) (.split 144716232 (.split 144696810 .leaf .leaf) (.split 144735656 .leaf .leaf))) (.split 144832770 (.split 144793924 (.split 144774501 .leaf .leaf) (.split 144813347 .leaf .leaf)) (.split 144871615 (.split 144852193 .leaf .leaf) (.split 144891037 .leaf .leaf)))) (.split 145046416 (.split 144968726 (.split 144929882 .leaf (.split 144949304 .leaf .leaf)) (.split 145007571 (.split 144988149 .leaf .leaf) (.split 145026994 .leaf .leaf))) (.split 145124106 (.split 145085261 (.split 145065838 .leaf .leaf) (.split 145104683 .leaf .leaf)) (.split 145162951 (.split 145143528 .leaf .leaf) (.split 145182373 .leaf .leaf))))) (.split 145493128 (.split 145337750 (.split 145260062 (.split 145221217 .leaf (.split 145240640 .leaf .leaf)) (.split 145298906 (.split 145279484 .leaf .leaf) (.split 145318328 .leaf .leaf))) (.split 145415438 (.split 145376594 (.split 145357172 .leaf .leaf) (.split 145396016 .leaf .leaf)) (.split 145454283 (.split 145434860 .leaf .leaf) (.split 145473705 .leaf .leaf)))) (.split 145629087 (.split 145551396 (.split 145512551 .leaf (.split 145531974 .leaf .leaf)) (.split 145590242 (.split 145570819 .leaf .leaf) (.split 145609665 .leaf .leaf))) (.split 145706778 (.split 145667932 (.split 145648510 .leaf .leaf) (.split 145687355 .leaf .leaf)) (.split 145745622 (.split 145726200 .leaf .leaf) (.split 145765044 .leaf .leaf))))))

private theorem ok_S135 : checkMTree witness_S135 144619117 145784467 = true := by
  decide +kernel

theorem sound_S135 {v : ℝ} (hv : (144619117 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145784467 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S135 hv

end Sphere.Work.M813
