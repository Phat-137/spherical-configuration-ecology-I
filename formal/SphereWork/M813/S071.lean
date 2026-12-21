import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S071 : MTree := (.split 64413920 (.split 64018651 (.split 63807338 (.split 63701551 (.split 63648624 .leaf (.split 63675090 .leaf .leaf)) (.split 63754456 (.split 63728006 .leaf .leaf) (.split 63780900 .leaf .leaf))) (.split 63913038 (.split 63860199 (.split 63833771 .leaf .leaf) (.split 63886621 .leaf .leaf)) (.split 63965854 (.split 63939449 .leaf .leaf) (.split 63992255 .leaf .leaf)))) (.split 64203262 (.split 64097803 (.split 64045041 .leaf (.split 64071424 .leaf .leaf)) (.split 64150543 (.split 64124175 .leaf .leaf) (.split 64176904 .leaf .leaf))) (.split 64308633 (.split 64255959 (.split 64229613 .leaf .leaf) (.split 64282299 .leaf .leaf)) (.split 64361288 (.split 64334963 .leaf .leaf) (.split 64387607 .leaf .leaf))))) (.split 64807965 (.split 64597957 (.split 64492824 (.split 64440227 .leaf (.split 64466528 .leaf .leaf)) (.split 64545401 (.split 64519116 .leaf .leaf) (.split 64571682 .leaf .leaf))) (.split 64703006 (.split 64650493 (.split 64624228 .leaf .leaf) (.split 64676752 .leaf .leaf)) (.split 64755496 (.split 64729254 .leaf .leaf) (.split 64781733 .leaf .leaf)))) (.split 64991443 (.split 64886630 (.split 64834193 .leaf (.split 64860415 .leaf .leaf)) (.split 64939047 (.split 64912841 .leaf .leaf) (.split 64965247 .leaf .leaf))) (.split 65096167 (.split 65043815 (.split 65017632 .leaf .leaf) (.split 65069994 .leaf .leaf)) (.split 65148498 (.split 65122335 .leaf .leaf) (.split 65174656 .leaf .leaf))))))

private theorem ok_S071 : checkMTree witness_S071 63622152 65200808 = true := by
  decide +kernel

theorem sound_S071 {v : ℝ} (hv : (63622152 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S071 hv

end Sphere.Work.M813
