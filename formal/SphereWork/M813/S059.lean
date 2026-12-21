import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S059 : MTree := (.split 44064281 (.split 43589990 (.split 43367875 (.split 43240727 (.split 43177093 .leaf (.split 43208915 .leaf .leaf)) (.split 43304322 (.split 43272530 .leaf .leaf) (.split 43336104 .leaf .leaf))) (.split 43463129 (.split 43399636 .leaf (.split 43431388 .leaf .leaf)) (.split 43526580 (.split 43494860 .leaf .leaf) (.split 43558289 .leaf .leaf)))) (.split 43811607 (.split 43685029 (.split 43621680 .leaf (.split 43653359 .leaf .leaf)) (.split 43748338 (.split 43716689 .leaf .leaf) (.split 43779978 .leaf .leaf))) (.split 43938024 (.split 43874835 (.split 43843226 .leaf .leaf) (.split 43906434 .leaf .leaf)) (.split 44001173 (.split 43969604 .leaf .leaf) (.split 44032732 .leaf .leaf))))) (.split 44536323 (.split 44284845 (.split 44158870 (.split 44095821 .leaf (.split 44127350 .leaf .leaf)) (.split 44221877 (.split 44190378 .leaf .leaf) (.split 44253365 .leaf .leaf))) (.split 44410663 (.split 44347774 (.split 44316314 .leaf .leaf) (.split 44379223 .leaf .leaf)) (.split 44473512 (.split 44442092 .leaf .leaf) (.split 44504922 .leaf .leaf)))) (.split 44755847 (.split 44630462 (.split 44567712 .leaf (.split 44599092 .leaf .leaf)) (.split 44693174 (.split 44661823 .leaf .leaf) (.split 44724515 .leaf .leaf))) (.split 44881075 (.split 44818482 (.split 44787169 .leaf .leaf) (.split 44849784 .leaf .leaf)) (.split 44943629 (.split 44912357 .leaf .leaf) (.split 44974892 .leaf .leaf))))))

private theorem ok_S059 : checkMTree witness_S059 43145260 45006147 = true := by
  decide +kernel

theorem sound_S059 {v : ℝ} (hv : (43145260 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (45006147 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S059 hv

end Sphere.Work.M813
