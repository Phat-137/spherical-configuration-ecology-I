import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S073 : MTree := (.split 67481938 (.split 67095894 (.split 66915356 (.split 66812079 (.split 66760411 .leaf (.split 66786247 .leaf .leaf)) (.split 66863727 (.split 66837905 .leaf .leaf) (.split 66889544 .leaf .leaf))) (.split 66992759 (.split 66941162 .leaf (.split 66966963 .leaf .leaf)) (.split 67044336 (.split 67018550 .leaf .leaf) (.split 67070118 .leaf .leaf)))) (.split 67276187 (.split 67173193 (.split 67121666 .leaf (.split 67147432 .leaf .leaf)) (.split 67224700 (.split 67198949 .leaf .leaf) (.split 67250446 .leaf .leaf))) (.split 67379102 (.split 67327655 (.split 67301923 .leaf .leaf) (.split 67353381 .leaf .leaf)) (.split 67430531 (.split 67404819 .leaf .leaf) (.split 67456237 .leaf .leaf))))) (.split 67866867 (.split 67661710 (.split 67559014 (.split 67507635 .leaf (.split 67533327 .leaf .leaf)) (.split 67610372 (.split 67584695 .leaf .leaf) (.split 67636043 .leaf .leaf))) (.split 67764327 (.split 67713028 (.split 67687372 .leaf .leaf) (.split 67738680 .leaf .leaf)) (.split 67815606 (.split 67789969 .leaf .leaf) (.split 67841238 .leaf .leaf)))) (.split 68046123 (.split 67943721 (.split 67892489 .leaf (.split 67918108 .leaf .leaf)) (.split 67994932 (.split 67969329 .leaf .leaf) (.split 68020529 .leaf .leaf))) (.split 68148446 (.split 68097294 (.split 68071710 .leaf .leaf) (.split 68122873 .leaf .leaf)) (.split 68199580 (.split 68174016 .leaf .leaf) (.split 68225139 .leaf .leaf))))))

private theorem ok_S073 : checkMTree witness_S073 66734568 68250694 = true := by
  decide +kernel

theorem sound_S073 {v : ℝ} (hv : (66734568 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (68250694 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S073 hv

end Sphere.Work.M813
