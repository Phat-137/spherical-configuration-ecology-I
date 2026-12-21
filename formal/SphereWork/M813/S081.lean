import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S081 : MTree := (.split 79141595 (.split 78785499 (.split 78619048 (.split 78523852 (.split 78476233 .leaf (.split 78500044 .leaf .leaf)) (.split 78571458 (.split 78547657 .leaf .leaf) (.split 78595255 .leaf .leaf))) (.split 78690406 (.split 78642838 .leaf (.split 78666624 .leaf .leaf)) (.split 78737960 (.split 78714185 .leaf .leaf) (.split 78761732 .leaf .leaf)))) (.split 78951776 (.split 78856782 (.split 78809264 .leaf (.split 78833025 .leaf .leaf)) (.split 78904286 (.split 78880536 .leaf .leaf) (.split 78928033 .leaf .leaf))) (.split 79046714 (.split 78999252 (.split 78975516 .leaf .leaf) (.split 79022985 .leaf .leaf)) (.split 79094162 (.split 79070440 .leaf .leaf) (.split 79117880 .leaf .leaf))))) (.split 79496893 (.split 79307501 (.split 79212720 (.split 79165307 .leaf (.split 79189016 .leaf .leaf)) (.split 79260117 (.split 79236420 .leaf .leaf) (.split 79283811 .leaf .leaf))) (.split 79402224 (.split 79354870 (.split 79331187 .leaf .leaf) (.split 79378549 .leaf .leaf)) (.split 79449565 (.split 79425897 .leaf .leaf) (.split 79473231 .leaf .leaf)))) (.split 79662426 (.split 79567858 (.split 79520551 .leaf (.split 79544206 .leaf .leaf)) (.split 79615149 (.split 79591505 .leaf .leaf) (.split 79638789 .leaf .leaf))) (.split 79756941 (.split 79709690 (.split 79686060 .leaf .leaf) (.split 79733318 .leaf .leaf)) (.split 79804177 (.split 79780561 .leaf .leaf) (.split 79827791 .leaf .leaf))))))

private theorem ok_S081 : checkMTree witness_S081 78452418 79851402 = true := by
  decide +kernel

theorem sound_S081 {v : ℝ} (hv : (78452418 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (79851402 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S081 hv

end Sphere.Work.M813
