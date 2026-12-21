import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S041 : MTree := (.split 17475570 (.split 17273321 (.split 17180216 (.split 17127375 (.split 17101050 .leaf (.split 17114205 .leaf .leaf)) (.split 17153764 (.split 17140561 .leaf .leaf) (.split 17166982 .leaf .leaf))) (.split 17220020 (.split 17193468 .leaf (.split 17206735 .leaf .leaf)) (.split 17246637 (.split 17233320 .leaf .leaf) (.split 17259971 .leaf .leaf)))) (.split 17367237 (.split 17313471 (.split 17286687 .leaf (.split 17300070 .leaf .leaf)) (.split 17340321 (.split 17326888 .leaf .leaf) (.split 17353772 .leaf .leaf))) (.split 17421270 (.split 17394220 (.split 17380721 .leaf .leaf) (.split 17407736 .leaf .leaf)) (.split 17448386 (.split 17434819 .leaf .leaf) (.split 17461970 .leaf .leaf))))) (.split 17681618 (.split 17571249 (.split 17516473 (.split 17489189 .leaf (.split 17502822 .leaf .leaf)) (.split 17543826 (.split 17530141 .leaf .leaf) (.split 17557528 .leaf .leaf))) (.split 17626296 (.split 17598737 (.split 17584985 .leaf .leaf) (.split 17612508 .leaf .leaf)) (.split 17653924 (.split 17640101 .leaf .leaf) (.split 17667762 .leaf .leaf)))) (.split 17779097 (.split 17723291 (.split 17695493 .leaf (.split 17709383 .leaf .leaf)) (.split 17751159 (.split 17737216 .leaf .leaf) (.split 17765119 .leaf .leaf))) (.split 17835179 (.split 17807102 (.split 17793091 .leaf .leaf) (.split 17821131 .leaf .leaf)) (.split 17863324 (.split 17849243 .leaf .leaf) (.split 17877422 .leaf .leaf))))))

private theorem ok_S041 : checkMTree witness_S041 17087913 17891540 = true := by
  decide +kernel

theorem sound_S041 {v : ℝ} (hv : (17087913 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (17891540 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S041 hv

end Sphere.Work.M813
