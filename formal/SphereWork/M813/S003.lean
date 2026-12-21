import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S003 : MTree := (.split 5723486 (.split 5696143 (.split 5683468 (.split 5676246 (.split 5672644 .leaf (.split 5674445 .leaf .leaf)) (.split 5679854 (.split 5678049 .leaf .leaf) (.split 5681660 .leaf .leaf))) (.split 5688894 (.split 5685275 .leaf (.split 5687085 .leaf .leaf)) (.split 5692515 (.split 5690704 .leaf .leaf) (.split 5694329 .leaf .leaf)))) (.split 5708871 (.split 5701590 (.split 5697958 .leaf (.split 5699773 .leaf .leaf)) (.split 5705228 (.split 5703408 .leaf .leaf) (.split 5707048 .leaf .leaf))) (.split 5716169 (.split 5712519 (.split 5710693 .leaf .leaf) (.split 5714343 .leaf .leaf)) (.split 5719825 (.split 5717996 .leaf .leaf) (.split 5721655 .leaf .leaf))))) (.split 5751087 (.split 5736335 (.split 5728987 (.split 5725318 .leaf (.split 5727152 .leaf .leaf)) (.split 5732659 (.split 5730822 .leaf .leaf) (.split 5734496 .leaf .leaf))) (.split 5743703 (.split 5740017 (.split 5738176 .leaf .leaf) (.split 5741860 .leaf .leaf)) (.split 5747392 (.split 5745547 .leaf .leaf) (.split 5749239 .leaf .leaf)))) (.split 5764056 (.split 5756638 (.split 5752935 .leaf (.split 5754786 .leaf .leaf)) (.split 5760345 (.split 5758491 .leaf .leaf) (.split 5762199 .leaf .leaf))) (.split 5771490 (.split 5767771 (.split 5765912 .leaf .leaf) (.split 5769630 .leaf .leaf)) (.split 5775214 (.split 5773352 .leaf .leaf) (.split 5777077 .leaf .leaf))))))

private theorem ok_S003 : checkMTree witness_S003 5670845 5778943 = true := by
  decide +kernel

theorem sound_S003 {v : ℝ} (hv : (5670845 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5778943 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S003 hv

end Sphere.Work.M813
