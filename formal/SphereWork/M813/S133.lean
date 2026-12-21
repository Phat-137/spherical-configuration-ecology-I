import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S133 : MTree := (.split 142890336 (.split 142598924 (.split 142462926 (.split 142385210 (.split 142346352 .leaf (.split 142365781 .leaf .leaf)) (.split 142424068 (.split 142404639 .leaf .leaf) (.split 142443497 .leaf .leaf))) (.split 142521212 (.split 142482355 .leaf (.split 142501783 .leaf .leaf)) (.split 142560068 (.split 142540640 .leaf .leaf) (.split 142579496 .leaf .leaf)))) (.split 142734918 (.split 142657207 (.split 142618352 .leaf (.split 142637780 .leaf .leaf)) (.split 142696063 (.split 142676635 .leaf .leaf) (.split 142715491 .leaf .leaf))) (.split 142812628 (.split 142773773 (.split 142754345 .leaf .leaf) (.split 142793200 .leaf .leaf)) (.split 142851482 (.split 142832055 .leaf .leaf) (.split 142870909 .leaf .leaf))))) (.split 143181732 (.split 143026322 (.split 142948616 (.split 142909763 .leaf (.split 142929190 .leaf .leaf)) (.split 142987469 (.split 142968042 .leaf .leaf) (.split 143006896 .leaf .leaf))) (.split 143104027 (.split 143065175 (.split 143045748 .leaf .leaf) (.split 143084601 .leaf .leaf)) (.split 143142879 (.split 143123453 .leaf .leaf) (.split 143162306 .leaf .leaf)))) (.split 143317712 (.split 143240009 (.split 143201158 .leaf (.split 143220584 .leaf .leaf)) (.split 143278861 (.split 143259435 .leaf .leaf) (.split 143298287 .leaf .leaf))) (.split 143395415 (.split 143356564 (.split 143337138 .leaf .leaf) (.split 143375989 .leaf .leaf)) (.split 143434263 (.split 143414839 .leaf .leaf) (.split 143453688 .leaf .leaf))))))

private theorem ok_S133 : checkMTree witness_S133 142326923 143473113 = true := by
  decide +kernel

theorem sound_S133 {v : ℝ} (hv : (142326923 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (143473113 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S133 hv

end Sphere.Work.M813
