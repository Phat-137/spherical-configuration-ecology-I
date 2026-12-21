import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S141 : MTree := (.split 152081391 (.split 151789552 (.split 151653377 (.split 151575566 (.split 151536661 .leaf (.split 151556113 .leaf .leaf)) (.split 151614471 (.split 151595018 .leaf .leaf) (.split 151633924 .leaf .leaf))) (.split 151711736 (.split 151672830 .leaf (.split 151692283 .leaf .leaf)) (.split 151750644 (.split 151731190 .leaf .leaf) (.split 151770098 .leaf .leaf)))) (.split 151925737 (.split 151847916 (.split 151809007 .leaf (.split 151828462 .leaf .leaf)) (.split 151886826 (.split 151867371 .leaf .leaf) (.split 151906281 .leaf .leaf))) (.split 152003563 (.split 151964649 (.split 151945193 .leaf .leaf) (.split 151984106 .leaf .leaf)) (.split 152042477 (.split 152023020 .leaf .leaf) (.split 152061934 .leaf .leaf))))) (.split 152373274 (.split 152217597 (.split 152139764 (.split 152100849 .leaf (.split 152120307 .leaf .leaf)) (.split 152178680 (.split 152159222 .leaf .leaf) (.split 152198138 .leaf .leaf))) (.split 152295434 (.split 152256515 (.split 152237056 .leaf .leaf) (.split 152275974 .leaf .leaf)) (.split 152334353 (.split 152314893 .leaf .leaf) (.split 152353813 .leaf .leaf)))) (.split 152509501 (.split 152431656 (.split 152392734 .leaf (.split 152412195 .leaf .leaf)) (.split 152470578 (.split 152451117 .leaf .leaf) (.split 152490040 .leaf .leaf))) (.split 152587351 (.split 152548426 (.split 152528964 .leaf .leaf) (.split 152567888 .leaf .leaf)) (.split 152626278 (.split 152606814 .leaf .leaf) (.split 152645741 .leaf .leaf))))))

private theorem ok_S141 : checkMTree witness_S141 151517209 152665204 = true := by
  decide +kernel

theorem sound_S141 {v : ℝ} (hv : (151517209 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (152665204 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S141 hv

end Sphere.Work.M813
