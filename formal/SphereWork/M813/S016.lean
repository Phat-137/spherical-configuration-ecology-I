import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S016 : MTree := (.split 7561309 (.split 7514955 (.split 7493507 (.split 7481301 (.split 7475212 .leaf (.split 7478255 .leaf .leaf)) (.split 7487399 (.split 7484350 .leaf .leaf) (.split 7490452 .leaf .leaf))) (.split 7502686 (.split 7496565 .leaf (.split 7499624 .leaf .leaf)) (.split 7508816 (.split 7505749 .leaf .leaf) (.split 7511884 .leaf .leaf)))) (.split 7536520 (.split 7524183 (.split 7518029 .leaf (.split 7521105 .leaf .leaf)) (.split 7530349 (.split 7527264 .leaf .leaf) (.split 7533433 .leaf .leaf))) (.split 7548895 (.split 7542704 (.split 7539611 .leaf .leaf) (.split 7545798 .leaf .leaf)) (.split 7555098 (.split 7551995 .leaf .leaf) (.split 7558202 .leaf .leaf))))) (.split 7608206 (.split 7583127 (.split 7570646 (.split 7564420 .leaf (.split 7567531 .leaf .leaf)) (.split 7576882 (.split 7573762 .leaf .leaf) (.split 7580004 .leaf .leaf))) (.split 7595645 (.split 7589382 (.split 7586254 .leaf .leaf) (.split 7592512 .leaf .leaf)) (.split 7601921 (.split 7598783 .leaf .leaf) (.split 7605061 .leaf .leaf)))) (.split 7630276 (.split 7617648 (.split 7611351 .leaf (.split 7614498 .leaf .leaf)) (.split 7623957 (.split 7620802 .leaf .leaf) (.split 7627115 .leaf .leaf))) (.split 7642941 (.split 7636603 (.split 7633438 .leaf .leaf) (.split 7639771 .leaf .leaf)) (.split 7649289 (.split 7646114 .leaf .leaf) (.split 7652468 .leaf .leaf))))))

private theorem ok_S016 : checkMTree witness_S016 7472170 7655647 = true := by
  decide +kernel

theorem sound_S016 {v : ℝ} (hv : (7472170 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7655647 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S016 hv

end Sphere.Work.M813
