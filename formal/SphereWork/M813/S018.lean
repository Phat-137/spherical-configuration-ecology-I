import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S018 : MTree := (.split 7945505 (.split 7894654 (.split 7871133 (.split 7857751 (.split 7851077 .leaf (.split 7854413 .leaf .leaf)) (.split 7864437 (.split 7861093 .leaf .leaf) (.split 7867783 .leaf .leaf))) (.split 7881197 (.split 7874485 .leaf (.split 7877839 .leaf .leaf)) (.split 7887920 (.split 7884557 .leaf .leaf) (.split 7891286 .leaf .leaf)))) (.split 7918308 (.split 7904775 (.split 7898023 .leaf (.split 7901399 .leaf .leaf)) (.split 7911536 (.split 7908154 .leaf .leaf) (.split 7914920 .leaf .leaf))) (.split 7931886 (.split 7925091 (.split 7921698 .leaf .leaf) (.split 7928487 .leaf .leaf)) (.split 7938690 (.split 7935287 .leaf .leaf) (.split 7942096 .leaf .leaf))))) (.split 7996969 (.split 7969444 (.split 7955747 (.split 7948917 .leaf (.split 7952331 .leaf .leaf)) (.split 7962589 (.split 7959167 .leaf .leaf) (.split 7966014 .leaf .leaf))) (.split 7983184 (.split 7976309 (.split 7972874 .leaf .leaf) (.split 7979746 .leaf .leaf)) (.split 7990072 (.split 7986627 .leaf .leaf) (.split 7993519 .leaf .leaf)))) (.split 8021196 (.split 8007335 (.split 8000421 .leaf (.split 8003877 .leaf .leaf)) (.split 8014260 (.split 8010796 .leaf .leaf) (.split 8017726 .leaf .leaf))) (.split 8035104 (.split 8028144 (.split 8024669 .leaf .leaf) (.split 8031621 .leaf .leaf)) (.split 8042074 (.split 8038587 .leaf .leaf) (.split 8045562 .leaf .leaf))))))

private theorem ok_S018 : checkMTree witness_S018 7847742 8049055 = true := by
  decide +kernel

theorem sound_S018 {v : ℝ} (hv : (7847742 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8049055 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S018 hv

end Sphere.Work.M813
