import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S038 : MTree := (.split 15299208 (.split 15136306 (.split 15061270 (.split 15018673 (.split 14997448 .leaf (.split 15008054 .leaf .leaf)) (.split 15039946 (.split 15029303 .leaf .leaf) (.split 15050602 .leaf .leaf))) (.split 15093351 (.split 15071952 .leaf (.split 15082644 .leaf .leaf)) (.split 15114803 (.split 15104071 .leaf .leaf) (.split 15125547 .leaf .leaf)))) (.split 15211965 (.split 15168654 (.split 15147075 .leaf (.split 15157857 .leaf .leaf)) (.split 15190283 (.split 15179463 .leaf .leaf) (.split 15201117 .leaf .leaf))) (.split 15255483 (.split 15233698 (.split 15222825 .leaf .leaf) (.split 15244584 .leaf .leaf)) (.split 15277320 (.split 15266395 .leaf .leaf) (.split 15288257 .leaf .leaf))))) (.split 15465046 (.split 15376229 (.split 15332139 (.split 15310171 .leaf (.split 15321149 .leaf .leaf)) (.split 15354157 (.split 15343141 .leaf .leaf) (.split 15365187 .leaf .leaf))) (.split 15420531 (.split 15398355 (.split 15387285 .leaf .leaf) (.split 15409437 .leaf .leaf)) (.split 15442761 (.split 15431640 .leaf .leaf) (.split 15453897 .leaf .leaf)))) (.split 15543462 (.split 15498572 (.split 15476207 .leaf (.split 15487383 .leaf .leaf)) (.split 15520989 (.split 15509773 .leaf .leaf) (.split 15532218 .leaf .leaf))) (.split 15588567 (.split 15565989 (.split 15554719 .leaf .leaf) (.split 15577271 .leaf .leaf)) (.split 15611201 (.split 15599877 .leaf .leaf) (.split 15622538 .leaf .leaf))))))

private theorem ok_S038 : checkMTree witness_S038 14986855 15633890 = true := by
  decide +kernel

theorem sound_S038 {v : ℝ} (hv : (14986855 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (15633890 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S038 hv

end Sphere.Work.M813
