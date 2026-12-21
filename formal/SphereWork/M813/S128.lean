import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S128 : MTree := (.split 137153552 (.split 136861393 (.split 136725031 (.split 136647105 (.split 136608140 .leaf (.split 136627623 .leaf .leaf)) (.split 136686068 (.split 136666587 .leaf .leaf) (.split 136705550 .leaf .leaf))) (.split 136783473 (.split 136744512 .leaf (.split 136763993 .leaf .leaf)) (.split 136822433 (.split 136802953 .leaf .leaf) (.split 136841913 .leaf .leaf)))) (.split 136997742 (.split 136919830 (.split 136880872 .leaf (.split 136900352 .leaf .leaf)) (.split 136958786 (.split 136939308 .leaf .leaf) (.split 136978264 .leaf .leaf))) (.split 137075649 (.split 137036696 (.split 137017219 .leaf .leaf) (.split 137056173 .leaf .leaf)) (.split 137114601 (.split 137095125 .leaf .leaf) (.split 137134077 .leaf .leaf))))) (.split 137445655 (.split 137289874 (.split 137211977 (.split 137173027 .leaf (.split 137192502 .leaf .leaf)) (.split 137250926 (.split 137231451 .leaf .leaf) (.split 137270400 .leaf .leaf))) (.split 137367767 (.split 137328822 (.split 137309348 .leaf .leaf) (.split 137348295 .leaf .leaf)) (.split 137406712 (.split 137387240 .leaf .leaf) (.split 137426184 .leaf .leaf)))) (.split 137581949 (.split 137504067 (.split 137465126 .leaf (.split 137484597 .leaf .leaf)) (.split 137543007 (.split 137523538 .leaf .leaf) (.split 137562478 .leaf .leaf))) (.split 137659826 (.split 137620888 (.split 137601418 .leaf .leaf) (.split 137640357 .leaf .leaf)) (.split 137698763 (.split 137679294 .leaf .leaf) (.split 137718231 .leaf .leaf))))))

private theorem ok_S128 : checkMTree witness_S128 136588657 137737698 = true := by
  decide +kernel

theorem sound_S128 {v : ℝ} (hv : (136588657 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (137737698 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S128 hv

end Sphere.Work.M813
