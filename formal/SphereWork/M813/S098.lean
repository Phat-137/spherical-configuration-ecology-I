import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S098 : MTree := (.split 101530601 (.split 101213416 (.split 101065260 (.split 100980558 (.split 100938196 .leaf (.split 100959377 .leaf .leaf)) (.split 101022912 (.split 101001736 .leaf .leaf) (.split 101044087 .leaf .leaf))) (.split 101128766 (.split 101086430 .leaf (.split 101107599 .leaf .leaf)) (.split 101171095 (.split 101149931 .leaf .leaf) (.split 101192256 .leaf .leaf)))) (.split 101361486 (.split 101276885 (.split 101234574 .leaf (.split 101255731 .leaf .leaf)) (.split 101319189 (.split 101298038 .leaf .leaf) (.split 101340338 .leaf .leaf))) (.split 101446059 (.split 101403776 (.split 101382632 .leaf .leaf) (.split 101424918 .leaf .leaf)) (.split 101488333 (.split 101467197 .leaf .leaf) (.split 101509468 .leaf .leaf))))) (.split 101847379 (.split 101678479 (.split 101593988 (.split 101551732 .leaf (.split 101572861 .leaf .leaf)) (.split 101636237 (.split 101615113 .leaf .leaf) (.split 101657359 .leaf .leaf))) (.split 101762943 (.split 101720714 (.split 101699597 .leaf .leaf) (.split 101741829 .leaf .leaf)) (.split 101805165 (.split 101784055 .leaf .leaf) (.split 101826273 .leaf .leaf)))) (.split 101995072 (.split 101910687 (.split 101868484 .leaf (.split 101889586 .leaf .leaf)) (.split 101952882 (.split 101931785 .leaf .leaf) (.split 101973978 .leaf .leaf))) (.split 102079430 (.split 102037255 (.split 102016164 .leaf .leaf) (.split 102058343 .leaf .leaf)) (.split 102121598 (.split 102100515 .leaf .leaf) (.split 102142679 .leaf .leaf))))))

private theorem ok_S098 : checkMTree witness_S098 100917012 102163759 = true := by
  decide +kernel

theorem sound_S098 {v : ℝ} (hv : (100917012 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (102163759 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S098 hv

end Sphere.Work.M813
