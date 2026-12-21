import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S000 : MTree := (.split 5416070 (.split 5391469 (.split 5380067 (.split 5373572 (.split 5370329 .leaf (.split 5371951 .leaf .leaf)) (.split 5376819 (.split 5375195 .leaf .leaf) (.split 5378443 .leaf .leaf))) (.split 5384947 (.split 5381692 .leaf (.split 5383319 .leaf .leaf)) (.split 5388206 (.split 5386575 .leaf .leaf) (.split 5389837 .leaf .leaf)))) (.split 5402922 (.split 5396371 (.split 5393102 .leaf (.split 5394736 .leaf .leaf)) (.split 5399644 (.split 5398007 .leaf .leaf) (.split 5401282 .leaf .leaf))) (.split 5409489 (.split 5406204 (.split 5404562 .leaf .leaf) (.split 5407846 .leaf .leaf)) (.split 5412777 (.split 5411133 .leaf .leaf) (.split 5414423 .leaf .leaf))))) (.split 5440882 (.split 5427621 (.split 5421014 (.split 5417717 .leaf (.split 5419365 .leaf .leaf)) (.split 5424316 (.split 5422664 .leaf .leaf) (.split 5425968 .leaf .leaf))) (.split 5434245 (.split 5430930 (.split 5429275 .leaf .leaf) (.split 5432588 .leaf .leaf)) (.split 5437562 (.split 5435903 .leaf .leaf) (.split 5439221 .leaf .leaf)))) (.split 5452537 (.split 5445872 (.split 5442545 .leaf (.split 5444208 .leaf .leaf)) (.split 5449202 (.split 5447536 .leaf .leaf) (.split 5450870 .leaf .leaf))) (.split 5459217 (.split 5455874 (.split 5454205 .leaf .leaf) (.split 5457545 .leaf .leaf)) (.split 5462565 (.split 5460889 .leaf .leaf) (.split 5464240 .leaf .leaf))))))

private theorem ok_S000 : checkMTree witness_S000 5368709 5465916 = true := by
  decide +kernel

theorem sound_S000 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5465916 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S000 hv

end Sphere.Work.M813
