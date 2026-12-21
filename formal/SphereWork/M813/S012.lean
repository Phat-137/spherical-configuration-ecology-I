import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S012 : MTree := (.split 6886611 (.split 6847728 (.split 6829723 (.split 6819476 (.split 6814363 .leaf (.split 6816918 .leaf .leaf)) (.split 6824597 (.split 6822036 .leaf .leaf) (.split 6827158 .leaf .leaf))) (.split 6837428 (.split 6832289 .leaf (.split 6834858 .leaf .leaf)) (.split 6842574 (.split 6840001 .leaf .leaf) (.split 6845150 .leaf .leaf)))) (.split 6865823 (.split 6855472 (.split 6850307 .leaf (.split 6852888 .leaf .leaf)) (.split 6860644 (.split 6858057 .leaf .leaf) (.split 6863233 .leaf .leaf))) (.split 6876201 (.split 6871008 (.split 6868414 .leaf .leaf) (.split 6873603 .leaf .leaf)) (.split 6881401 (.split 6878801 .leaf .leaf) (.split 6884006 .leaf .leaf))))) (.split 6925918 (.split 6904901 (.split 6894438 (.split 6889218 .leaf (.split 6891827 .leaf .leaf)) (.split 6899667 (.split 6897051 .leaf .leaf) (.split 6902283 .leaf .leaf))) (.split 6915395 (.split 6910144 (.split 6907522 .leaf .leaf) (.split 6912767 .leaf .leaf)) (.split 6920652 (.split 6918023 .leaf .leaf) (.split 6923283 .leaf .leaf)))) (.split 6944405 (.split 6933828 (.split 6928553 .leaf (.split 6931189 .leaf .leaf)) (.split 6939112 (.split 6936470 .leaf .leaf) (.split 6941757 .leaf .leaf))) (.split 6955011 (.split 6949705 (.split 6947054 .leaf .leaf) (.split 6952357 .leaf .leaf)) (.split 6960327 (.split 6957668 .leaf .leaf) (.split 6962987 .leaf .leaf))))))

private theorem ok_S012 : checkMTree witness_S012 6811809 6965649 = true := by
  decide +kernel

theorem sound_S012 {v : ℝ} (hv : (6811809 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6965649 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S012 hv

end Sphere.Work.M813
