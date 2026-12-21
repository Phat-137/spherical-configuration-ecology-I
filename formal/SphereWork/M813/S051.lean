import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S051 : MTree := (.split 29285526 (.split 28876755 (.split 28688034 (.split 28580779 (.split 28527312 .leaf (.split 28554033 .leaf .leaf)) (.split 28634353 (.split 28607553 .leaf .leaf) (.split 28661181 .leaf .leaf))) (.split 28768756 (.split 28714916 .leaf (.split 28741822 .leaf .leaf)) (.split 28822702 (.split 28795716 .leaf .leaf) (.split 28849716 .leaf .leaf)))) (.split 29066776 (.split 28958034 (.split 28903822 .leaf (.split 28930915 .leaf .leaf)) (.split 29012352 (.split 28985180 .leaf .leaf) (.split 29039552 .leaf .leaf))) (.split 29175939 (.split 29121305 (.split 29094028 .leaf .leaf) (.split 29148609 .leaf .leaf)) (.split 29230680 (.split 29203297 .leaf .leaf) (.split 29258090 .leaf .leaf))))) (.split 29700206 (.split 29478312 (.split 29367992 (.split 29312990 .leaf (.split 29340477 .leaf .leaf)) (.split 29423100 (.split 29395533 .leaf .leaf) (.split 29450693 .leaf .leaf))) (.split 29589050 (.split 29533628 (.split 29505957 .leaf .leaf) (.split 29561326 .leaf .leaf)) (.split 29644575 (.split 29616799 .leaf .leaf) (.split 29672377 .leaf .leaf)))) (.split 29895723 (.split 29783843 (.split 29728058 .leaf (.split 29755937 .leaf .leaf)) (.split 29839731 (.split 29811774 .leaf .leaf) (.split 29867716 .leaf .leaf))) (.split 30008017 (.split 29951819 (.split 29923759 .leaf .leaf) (.split 29979905 .leaf .leaf)) (.split 30064316 (.split 30036153 .leaf .leaf) (.split 30092504 .leaf .leaf))))))

private theorem ok_S051 : checkMTree witness_S051 28500619 30120719 = true := by
  decide +kernel

theorem sound_S051 {v : ℝ} (hv : (28500619 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (30120719 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S051 hv

end Sphere.Work.M813
