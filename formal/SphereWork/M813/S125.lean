import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S125 : MTree := (.split 133682310 (.split 133389305 (.split 133252541 (.split 133174380 (.split 133135298 .leaf (.split 133154840 .leaf .leaf)) (.split 133213461 (.split 133193921 .leaf .leaf) (.split 133233001 .leaf .leaf))) (.split 133311156 (.split 133272080 .leaf (.split 133291618 .leaf .leaf)) (.split 133350231 (.split 133330693 .leaf .leaf) (.split 133369768 .leaf .leaf)))) (.split 133526051 (.split 133447912 (.split 133408841 .leaf (.split 133428376 .leaf .leaf)) (.split 133486982 (.split 133467447 .leaf .leaf) (.split 133506517 .leaf .leaf))) (.split 133604184 (.split 133565118 (.split 133545585 .leaf .leaf) (.split 133584651 .leaf .leaf)) (.split 133643248 (.split 133623716 .leaf .leaf) (.split 133662779 .leaf .leaf))))) (.split 133975232 (.split 133819018 (.split 133740902 (.split 133701841 .leaf (.split 133721372 .leaf .leaf)) (.split 133779962 (.split 133760432 .leaf .leaf) (.split 133799490 .leaf .leaf))) (.split 133897127 (.split 133858074 (.split 133838547 .leaf .leaf) (.split 133877601 .leaf .leaf)) (.split 133936180 (.split 133916654 .leaf .leaf) (.split 133955707 .leaf .leaf)))) (.split 134111900 (.split 134033806 (.split 133994757 .leaf (.split 134014282 .leaf .leaf)) (.split 134072853 (.split 134053330 .leaf .leaf) (.split 134092377 .leaf .leaf))) (.split 134189989 (.split 134150945 (.split 134131423 .leaf .leaf) (.split 134170467 .leaf .leaf)) (.split 134229032 (.split 134209511 .leaf .leaf) (.split 134248553 .leaf .leaf))))))

private theorem ok_S125 : checkMTree witness_S125 133115756 134268073 = true := by
  decide +kernel

theorem sound_S125 {v : ℝ} (hv : (133115756 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S125 hv

end Sphere.Work.M813
