import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S090 : MTree := (.split 91311312 (.split 90979051 (.split 90823803 (.split 90735036 (.split 90690637 .leaf (.split 90712838 .leaf .leaf)) (.split 90779425 (.split 90757232 .leaf .leaf) (.split 90801615 .leaf .leaf))) (.split 90890354 (.split 90845989 .leaf (.split 90868173 .leaf .leaf)) (.split 90934707 (.split 90912532 .leaf .leaf) (.split 90956880 .leaf .leaf)))) (.split 91134175 (.split 91045548 (.split 91001220 .leaf (.split 91023386 .leaf .leaf)) (.split 91089866 (.split 91067709 .leaf .leaf) (.split 91112022 .leaf .leaf))) (.split 91222764 (.split 91178475 (.split 91156326 .leaf .leaf) (.split 91200621 .leaf .leaf)) (.split 91267043 (.split 91244905 .leaf .leaf) (.split 91289179 .leaf .leaf))))) (.split 91643020 (.split 91466178 (.split 91377698 (.split 91333443 .leaf (.split 91355572 .leaf .leaf)) (.split 91421942 (.split 91399821 .leaf .leaf) (.split 91444061 .leaf .leaf))) (.split 91554618 (.split 91510402 (.split 91488291 .leaf .leaf) (.split 91532511 .leaf .leaf)) (.split 91598824 (.split 91576722 .leaf .leaf) (.split 91620923 .leaf .leaf)))) (.split 91797627 (.split 91709296 (.split 91665114 .leaf (.split 91687206 .leaf .leaf)) (.split 91753467 (.split 91731383 .leaf .leaf) (.split 91775548 .leaf .leaf))) (.split 91885920 (.split 91841778 (.split 91819704 .leaf .leaf) (.split 91863850 .leaf .leaf)) (.split 91930053 (.split 91907988 .leaf .leaf) (.split 91952115 .leaf .leaf))))))

private theorem ok_S090 : checkMTree witness_S090 90668434 91974174 = true := by
  decide +kernel

theorem sound_S090 {v : ℝ} (hv : (90668434 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (91974174 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S090 hv

end Sphere.Work.M813
