import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S040 : MTree := (.split 16701208 (.split 16513127 (.split 16426530 (.split 16377376 (.split 16352889 .leaf (.split 16365124 .leaf .leaf)) (.split 16401922 (.split 16389642 .leaf .leaf) (.split 16414217 .leaf .leaf))) (.split 16463552 (.split 16438855 .leaf (.split 16451196 .leaf .leaf)) (.split 16488309 (.split 16475924 .leaf .leaf) (.split 16500711 .leaf .leaf)))) (.split 16600468 (.split 16550467 (.split 16525560 .leaf (.split 16538006 .leaf .leaf)) (.split 16575435 (.split 16562943 .leaf .leaf) (.split 16587944 .leaf .leaf))) (.split 16650715 (.split 16625560 (.split 16613005 .leaf .leaf) (.split 16638129 .leaf .leaf)) (.split 16675931 (.split 16663315 .leaf .leaf) (.split 16688562 .leaf .leaf))))) (.split 16892778 (.split 16790169 (.split 16739241 (.split 16713870 .leaf (.split 16726548 .leaf .leaf)) (.split 16764673 (.split 16751949 .leaf .leaf) (.split 16777414 .leaf .leaf))) (.split 16841346 (.split 16815726 (.split 16802940 .leaf .leaf) (.split 16828529 .leaf .leaf)) (.split 16867031 (.split 16854181 .leaf .leaf) (.split 16879896 .leaf .leaf)))) (.split 16983391 (.split 16931515 (.split 16905675 .leaf (.split 16918588 .leaf .leaf)) (.split 16957422 (.split 16944461 .leaf .leaf) (.split 16970399 .leaf .leaf))) (.split 17035523 (.split 17009425 (.split 16996400 .leaf .leaf) (.split 17022465 .leaf .leaf)) (.split 17061685 (.split 17048596 .leaf .leaf) (.split 17074790 .leaf .leaf))))))

private theorem ok_S040 : checkMTree witness_S040 16340668 17087913 = true := by
  decide +kernel

theorem sound_S040 {v : ℝ} (hv : (16340668 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (17087913 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S040 hv

end Sphere.Work.M813
