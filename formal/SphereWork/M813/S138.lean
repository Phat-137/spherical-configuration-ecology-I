import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S138 : MTree := (.split 148640043 (.split 148348590 (.split 148212587 (.split 148134872 (.split 148096014 .leaf (.split 148115443 .leaf .leaf)) (.split 148173729 (.split 148154300 .leaf .leaf) (.split 148193158 .leaf .leaf))) (.split 148270874 (.split 148232016 .leaf (.split 148251445 .leaf .leaf)) (.split 148309732 (.split 148290303 .leaf .leaf) (.split 148329161 .leaf .leaf)))) (.split 148484598 (.split 148406879 (.split 148368019 .leaf (.split 148387449 .leaf .leaf)) (.split 148445739 (.split 148426309 .leaf .leaf) (.split 148465169 .leaf .leaf))) (.split 148562319 (.split 148523457 (.split 148504028 .leaf .leaf) (.split 148542888 .leaf .leaf)) (.split 148601181 (.split 148581750 .leaf .leaf) (.split 148620612 .leaf .leaf))))) (.split 148931516 (.split 148776062 (.split 148698336 (.split 148659474 .leaf (.split 148678905 .leaf .leaf)) (.split 148737198 (.split 148717767 .leaf .leaf) (.split 148756630 .leaf .leaf))) (.split 148853787 (.split 148814924 (.split 148795493 .leaf .leaf) (.split 148834355 .leaf .leaf)) (.split 148892652 (.split 148873220 .leaf .leaf) (.split 148912084 .leaf .leaf)))) (.split 149067545 (.split 148989814 (.split 148950949 .leaf (.split 148970381 .leaf .leaf)) (.split 149028680 (.split 149009247 .leaf .leaf) (.split 149048112 .leaf .leaf))) (.split 149145279 (.split 149106412 (.split 149086979 .leaf .leaf) (.split 149125845 .leaf .leaf)) (.split 149184147 (.split 149164713 .leaf .leaf) (.split 149203581 .leaf .leaf))))))

private theorem ok_S138 : checkMTree witness_S138 148076587 149223015 = true := by
  decide +kernel

theorem sound_S138 {v : ℝ} (hv : (148076587 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (149223015 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S138 hv

end Sphere.Work.M813
