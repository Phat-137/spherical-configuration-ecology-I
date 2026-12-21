import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S053 : MTree := (.split 32699516 (.split 32247091 (.split 32037686 (.split 31918534 (.split 31859093 .leaf (.split 31888803 .leaf .leaf)) (.split 31978063 (.split 31948287 .leaf .leaf) (.split 32007862 .leaf .leaf))) (.split 32127295 (.split 32067533 .leaf (.split 32097402 .leaf .leaf)) (.split 32187147 (.split 32157210 .leaf .leaf) (.split 32217109 .leaf .leaf)))) (.split 32457601 (.split 32337175 (.split 32277096 .leaf (.split 32307125 .leaf .leaf)) (.split 32397344 (.split 32367248 .leaf .leaf) (.split 32427462 .leaf .leaf))) (.split 32578384 (.split 32517949 (.split 32487763 .leaf .leaf) (.split 32548156 .leaf .leaf)) (.split 32638906 (.split 32608634 .leaf .leaf) (.split 32669199 .leaf .leaf))))) (.split 33156846 (.split 32912338 (.split 32790596 (.split 32729854 .leaf (.split 32760214 .leaf .leaf)) (.split 32851424 (.split 32821000 .leaf .leaf) (.split 32881871 .leaf .leaf))) (.split 33034423 (.split 32973338 (.split 32942827 .leaf .leaf) (.split 33003870 .leaf .leaf)) (.split 33095593 (.split 33064998 .leaf .leaf) (.split 33126210 .leaf .leaf)))) (.split 33371887 (.split 33248881 (.split 33187504 .leaf (.split 33218183 .leaf .leaf)) (.split 33310342 (.split 33279602 .leaf .leaf) (.split 33341104 .leaf .leaf))) (.split 33495218 (.split 33433512 (.split 33402689 .leaf .leaf) (.split 33464355 .leaf .leaf)) (.split 33557007 (.split 33526102 .leaf .leaf) (.split 33587931 .leaf .leaf))))))

private theorem ok_S053 : checkMTree witness_S053 31829408 33618875 = true := by
  decide +kernel

theorem sound_S053 {v : ℝ} (hv : (31829408 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S053 hv

end Sphere.Work.M813
