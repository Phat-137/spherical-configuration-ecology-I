import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S137 : MTree := (.split 147493776 (.split 147202396 (.split 147066421 (.split 146988721 (.split 146949872 .leaf (.split 146969296 .leaf .leaf)) (.split 147027571 (.split 147008146 .leaf .leaf) (.split 147046996 .leaf .leaf))) (.split 147124696 (.split 147085846 .leaf (.split 147105271 .leaf .leaf)) (.split 147163546 (.split 147144121 .leaf .leaf) (.split 147182971 .leaf .leaf)))) (.split 147338373 (.split 147260671 (.split 147221821 .leaf (.split 147241246 .leaf .leaf)) (.split 147299522 (.split 147280097 .leaf .leaf) (.split 147318947 .leaf .leaf))) (.split 147416074 (.split 147377223 (.split 147357798 .leaf .leaf) (.split 147396649 .leaf .leaf)) (.split 147454925 (.split 147435499 .leaf .leaf) (.split 147474350 .leaf .leaf))))) (.split 147785172 (.split 147629758 (.split 147552054 (.split 147513202 .leaf (.split 147532628 .leaf .leaf)) (.split 147590906 (.split 147571480 .leaf .leaf) (.split 147610332 .leaf .leaf))) (.split 147707465 (.split 147668612 (.split 147649185 .leaf .leaf) (.split 147688039 .leaf .leaf)) (.split 147746319 (.split 147726892 .leaf .leaf) (.split 147765745 .leaf .leaf)))) (.split 147921163 (.split 147843454 (.split 147804599 .leaf (.split 147824026 .leaf .leaf)) (.split 147882308 (.split 147862881 .leaf .leaf) (.split 147901735 .leaf .leaf))) (.split 147998875 (.split 147960019 (.split 147940591 .leaf .leaf) (.split 147979447 .leaf .leaf)) (.split 148037731 (.split 148018303 .leaf .leaf) (.split 148057159 .leaf .leaf))))))

private theorem ok_S137 : checkMTree witness_S137 146930447 148076587 = true := by
  decide +kernel

theorem sound_S137 {v : ℝ} (hv : (146930447 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (148076587 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S137 hv

end Sphere.Work.M813
