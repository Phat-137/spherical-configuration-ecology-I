import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S079 : MTree := (.split 76318129 (.split 75955474 (.split 75761702 (.split 75664721 (.split 75616208 .leaf (.split 75640466 .leaf .leaf)) (.split 75713219 (.split 75688972 .leaf .leaf) (.split 75737463 .leaf .leaf))) (.split 75858620 (.split 75810168 (.split 75785937 .leaf .leaf) (.split 75834396 .leaf .leaf)) (.split 75907056 (.split 75882839 .leaf .leaf) (.split 75931267 .leaf .leaf)))) (.split 76124822 (.split 76028076 (.split 75979678 .leaf (.split 76003879 .leaf .leaf)) (.split 76076457 (.split 76052269 .leaf .leaf) (.split 76100641 .leaf .leaf))) (.split 76221507 (.split 76173173 (.split 76149000 .leaf .leaf) (.split 76197342 .leaf .leaf)) (.split 76269825 (.split 76245668 .leaf .leaf) (.split 76293979 .leaf .leaf))))) (.split 76679924 (.split 76487074 (.split 76390557 (.split 76342275 .leaf (.split 76366418 .leaf .leaf)) (.split 76438824 (.split 76414693 .leaf .leaf) (.split 76462951 .leaf .leaf))) (.split 76583528 (.split 76535310 (.split 76511194 .leaf .leaf) (.split 76559421 .leaf .leaf)) (.split 76631734 (.split 76607633 .leaf .leaf) (.split 76655831 .leaf .leaf)))) (.split 76848465 (.split 76752179 (.split 76704012 .leaf (.split 76728098 .leaf .leaf)) (.split 76800329 (.split 76776256 .leaf .leaf) (.split 76824399 .leaf .leaf))) (.split 76944692 (.split 76896586 (.split 76872528 .leaf .leaf) (.split 76920641 .leaf .leaf)) (.split 76992783 (.split 76968739 .leaf .leaf) (.split 77016823 .leaf .leaf))))))

private theorem ok_S079 : checkMTree witness_S079 75591945 77040859 = true := by
  decide +kernel

theorem sound_S079 {v : ℝ} (hv : (75591945 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (77040859 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S079 hv

end Sphere.Work.M813
