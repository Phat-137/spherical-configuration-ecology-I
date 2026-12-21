import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S049 : MTree := (.split 26232987 (.split 25871911 (.split 25705487 (.split 25610979 (.split 25563886 .leaf (.split 25587419 .leaf .leaf)) (.split 25658180 (.split 25634566 .leaf .leaf) (.split 25681819 .leaf .leaf))) (.split 25776650 (.split 25729181 .leaf (.split 25752902 .leaf .leaf)) (.split 25824225 (.split 25800425 .leaf .leaf) (.split 25848055 .leaf .leaf)))) (.split 26039658 (.split 25943641 (.split 25895794 .leaf (.split 25919705 .leaf .leaf)) (.split 25991595 (.split 25967604 .leaf .leaf) (.split 26015613 .leaf .leaf))) (.split 26136108 (.split 26087829 (.split 26063730 .leaf .leaf) (.split 26111955 .leaf .leaf)) (.split 26184492 (.split 26160287 .leaf .leaf) (.split 26208726 .leaf .leaf))))) (.split 26600144 (.split 26403569 (.split 26305932 (.split 26257275 .leaf (.split 26281590 .leaf .leaf)) (.split 26354696 (.split 26330301 .leaf .leaf) (.split 26379120 .leaf .leaf))) (.split 26501640 (.split 26452550 (.split 26428047 .leaf .leaf) (.split 26477081 .leaf .leaf)) (.split 26550837 (.split 26526226 .leaf .leaf) (.split 26575477 .leaf .leaf)))) (.split 26773571 (.split 26674307 (.split 26624837 .leaf (.split 26649558 .leaf .leaf)) (.split 26723886 (.split 26699082 .leaf .leaf) (.split 26748715 .leaf .leaf))) (.split 26873267 (.split 26823365 (.split 26798454 .leaf .leaf) (.split 26848302 .leaf .leaf)) (.split 26923279 (.split 26898260 .leaf .leaf) (.split 26948325 .leaf .leaf))))))

private theorem ok_S049 : checkMTree witness_S049 25540380 26973398 = true := by
  decide +kernel

theorem sound_S049 {v : ℝ} (hv : (25540380 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (26973398 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S049 hv

end Sphere.Work.M813
