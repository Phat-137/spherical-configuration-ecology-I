import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S007 : MTree := (.split 6191540 (.split 6159762 (.split 6142942 (.split 6134565 (.split 6130384 .leaf (.split 6132476 .leaf .leaf)) (.split 6138751 (.split 6136657 .leaf .leaf) (.split 6140846 .leaf .leaf))) (.split 6151339 (.split 6147138 (.split 6145039 .leaf .leaf) (.split 6149238 .leaf .leaf)) (.split 6155548 (.split 6153444 .leaf .leaf) (.split 6157655 .leaf .leaf)))) (.split 6174553 (.split 6166092 (.split 6161870 .leaf (.split 6163980 .leaf .leaf)) (.split 6170320 (.split 6168205 .leaf .leaf) (.split 6172437 .leaf .leaf))) (.split 6183036 (.split 6178792 (.split 6176672 .leaf .leaf) (.split 6180914 .leaf .leaf)) (.split 6187285 (.split 6185160 .leaf .leaf) (.split 6189412 .leaf .leaf))))) (.split 6223634 (.split 6206479 (.split 6197935 (.split 6193671 .leaf (.split 6195801 .leaf .leaf)) (.split 6202204 (.split 6200068 .leaf .leaf) (.split 6204340 .leaf .leaf))) (.split 6215045 (.split 6210760 (.split 6208618 .leaf .leaf) (.split 6212902 .leaf .leaf)) (.split 6219336 (.split 6217189 .leaf .leaf) (.split 6221483 .leaf .leaf)))) (.split 6238721 (.split 6230090 (.split 6225785 .leaf (.split 6227937 .leaf .leaf)) (.split 6234404 (.split 6232245 .leaf .leaf) (.split 6236561 .leaf .leaf))) (.split 6247376 (.split 6243045 (.split 6240883 .leaf .leaf) (.split 6245209 .leaf .leaf)) (.split 6251710 (.split 6249542 .leaf .leaf) (.split 6253881 .leaf .leaf))))))

private theorem ok_S007 : checkMTree witness_S007 6128295 6256051 = true := by
  decide +kernel

theorem sound_S007 {v : ℝ} (hv : (6128295 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6256051 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S007 hv

end Sphere.Work.M813
