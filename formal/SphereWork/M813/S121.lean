import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S121 : MTree := (.split 129061290 (.split 128766678 (.split 128629152 (.split 128550555 (.split 128511253 .leaf (.split 128530904 .leaf .leaf)) (.split 128589854 (.split 128570205 .leaf .leaf) (.split 128609503 .leaf .leaf))) (.split 128688095 (.split 128648800 .leaf (.split 128668448 .leaf .leaf)) (.split 128727388 (.split 128707742 .leaf .leaf) (.split 128747033 .leaf .leaf)))) (.split 128904178 (.split 128825610 (.split 128786323 .leaf (.split 128805966 .leaf .leaf)) (.split 128864894 (.split 128845252 .leaf .leaf) (.split 128884536 .leaf .leaf))) (.split 128982740 (.split 128943460 (.split 128923820 .leaf .leaf) (.split 128963100 .leaf .leaf)) (.split 129022016 (.split 129002378 .leaf .leaf) (.split 129041653 .leaf .leaf))))) (.split 129355780 (.split 129198734 (.split 129120198 (.split 129080926 .leaf (.split 129100562 .leaf .leaf)) (.split 129159466 (.split 129139832 .leaf .leaf) (.split 129179100 .leaf .leaf))) (.split 129277260 (.split 129237999 (.split 129218367 .leaf .leaf) (.split 129257630 .leaf .leaf)) (.split 129316521 (.split 129296891 .leaf .leaf) (.split 129336151 .leaf .leaf)))) (.split 129493168 (.split 129414664 (.split 129375409 .leaf (.split 129395036 .leaf .leaf)) (.split 129453917 (.split 129434290 .leaf .leaf) (.split 129473542 .leaf .leaf))) (.split 129571664 (.split 129532417 (.split 129512793 .leaf .leaf) (.split 129552041 .leaf .leaf)) (.split 129610910 (.split 129591287 .leaf .leaf) (.split 129630532 .leaf .leaf))))))

private theorem ok_S121 : checkMTree witness_S121 128491601 129650153 = true := by
  decide +kernel

theorem sound_S121 {v : ℝ} (hv : (128491601 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (129650153 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S121 hv

end Sphere.Work.M813
