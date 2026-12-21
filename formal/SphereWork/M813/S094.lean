import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S094 : MTree := (.split 96469181 (.split 96145049 (.split 95993627 (.split 95907052 (.split 95863751 .leaf (.split 95885402 .leaf .leaf)) (.split 95950344 (.split 95928699 .leaf .leaf) (.split 95971987 .leaf .leaf))) (.split 96058535 (.split 96015265 .leaf (.split 96036901 .leaf .leaf)) (.split 96101796 (.split 96080166 .leaf .leaf) (.split 96123424 .leaf .leaf)))) (.split 96296371 (.split 96209913 (.split 96166673 .leaf (.split 96188294 .leaf .leaf)) (.split 96253147 (.split 96231531 .leaf .leaf) (.split 96274760 .leaf .leaf))) (.split 96382792 (.split 96339585 (.split 96317979 .leaf .leaf) (.split 96361190 .leaf .leaf)) (.split 96425991 (.split 96404392 .leaf .leaf) (.split 96447587 .leaf .leaf))))) (.split 96792836 (.split 96620278 (.split 96533950 (.split 96490773 .leaf (.split 96512363 .leaf .leaf)) (.split 96577118 (.split 96555535 .leaf .leaf) (.split 96598699 .leaf .leaf))) (.split 96706575 (.split 96663431 (.split 96641855 .leaf .leaf) (.split 96685004 .leaf .leaf)) (.split 96749710 (.split 96728144 .leaf .leaf) (.split 96771274 .leaf .leaf)))) (.split 96943717 (.split 96857513 (.split 96814397 .leaf (.split 96835957 .leaf .leaf)) (.split 96900619 (.split 96879067 .leaf .leaf) (.split 96922169 .leaf .leaf))) (.split 97029889 (.split 96986807 (.split 96965263 .leaf .leaf) (.split 97008349 .leaf .leaf)) (.split 97072962 (.split 97051427 .leaf .leaf) (.split 97094496 .leaf .leaf))))))

private theorem ok_S094 : checkMTree witness_S094 95842098 97116028 = true := by
  decide +kernel

theorem sound_S094 {v : ℝ} (hv : (95842098 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (97116028 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S094 hv

end Sphere.Work.M813
