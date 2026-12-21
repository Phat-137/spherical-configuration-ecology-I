import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S013 : MTree := (.split 7043704 (.split 7003125 (.split 6984337 (.split 6973648 (.split 6968312 .leaf (.split 6970979 .leaf .leaf)) (.split 6978989 (.split 6976317 .leaf .leaf) (.split 6981662 .leaf .leaf))) (.split 6992377 (.split 6987016 .leaf (.split 6989695 .leaf .leaf)) (.split 6997747 (.split 6995061 .leaf .leaf) (.split 7000436 .leaf .leaf)))) (.split 7022006 (.split 7011204 (.split 7005817 .leaf (.split 7008510 .leaf .leaf)) (.split 7016600 (.split 7013902 .leaf .leaf) (.split 7019302 .leaf .leaf))) (.split 7032839 (.split 7027418 (.split 7024710 .leaf .leaf) (.split 7030128 .leaf .leaf)) (.split 7038266 (.split 7035551 .leaf .leaf) (.split 7040984 .leaf .leaf))))) (.split 7084725 (.split 7062791 (.split 7051872 (.split 7046424 .leaf (.split 7049147 .leaf .leaf)) (.split 7057328 (.split 7054599 .leaf .leaf) (.split 7060059 .leaf .leaf))) (.split 7073741 (.split 7068262 (.split 7065525 .leaf .leaf) (.split 7071001 .leaf .leaf)) (.split 7079228 (.split 7076484 .leaf .leaf) (.split 7081975 .leaf .leaf)))) (.split 7104023 (.split 7092983 (.split 7087476 .leaf (.split 7090228 .leaf .leaf)) (.split 7098499 (.split 7095739 .leaf .leaf) (.split 7101260 .leaf .leaf))) (.split 7115096 (.split 7109555 (.split 7106787 .leaf .leaf) (.split 7112325 .leaf .leaf)) (.split 7120644 (.split 7117869 .leaf .leaf) (.split 7123422 .leaf .leaf))))))

private theorem ok_S013 : checkMTree witness_S013 6965649 7126201 = true := by
  decide +kernel

theorem sound_S013 {v : ℝ} (hv : (6965649 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7126201 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S013 hv

end Sphere.Work.M813
