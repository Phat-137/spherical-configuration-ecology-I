import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S111 : MTree := (.split 117337947 (.split 117036612 (.split 116875811 (.split 116795385 (.split 116755167 .leaf (.split 116775277 .leaf .leaf)) (.split 116835600 (.split 116815493 .leaf .leaf) (.split 116855706 .leaf .leaf))) (.split 116956220 (.split 116916018 (.split 116895915 .leaf .leaf) (.split 116936120 .leaf .leaf)) (.split 116996419 (.split 116976320 .leaf .leaf) (.split 117016516 .leaf .leaf)))) (.split 117177263 (.split 117096897 (.split 117056708 .leaf (.split 117076803 .leaf .leaf)) (.split 117137082 (.split 117116990 .leaf .leaf) (.split 117157173 .leaf .leaf))) (.split 117257613 (.split 117217440 (.split 117197352 .leaf .leaf) (.split 117237527 .leaf .leaf)) (.split 117297782 (.split 117277698 .leaf .leaf) (.split 117317865 .leaf .leaf))))) (.split 117639064 (.split 117478495 (.split 117398187 (.split 117358028 .leaf (.split 117378107 .leaf .leaf)) (.split 117438343 (.split 117418266 .leaf .leaf) (.split 117458420 .leaf .leaf))) (.split 117558788 (.split 117518644 (.split 117498570 .leaf .leaf) (.split 117538717 .leaf .leaf)) (.split 117598927 (.split 117578858 .leaf .leaf) (.split 117618996 .leaf .leaf)))) (.split 117779508 (.split 117699260 (.split 117659131 .leaf (.split 117679196 .leaf .leaf)) (.split 117739386 (.split 117719323 .leaf .leaf) (.split 117759448 .leaf .leaf))) (.split 117859738 (.split 117819625 (.split 117799567 .leaf .leaf) (.split 117839682 .leaf .leaf)) (.split 117899848 (.split 117879793 .leaf .leaf) (.split 117919902 .leaf .leaf))))))

private theorem ok_S111 : checkMTree witness_S111 116735056 117939955 = true := by
  decide +kernel

theorem sound_S111 {v : ℝ} (hv : (116735056 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117939955 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S111 hv

end Sphere.Work.M813
