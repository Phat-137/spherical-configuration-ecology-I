import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S027 : MTree := (.split 10241538 (.split 10160522 (.split 10123111 (.split 10101842 (.split 10091240 .leaf (.split 10096538 .leaf .leaf)) (.split 10112466 (.split 10107151 .leaf .leaf) (.split 10117786 .leaf .leaf))) (.split 10139113 (.split 10128439 .leaf (.split 10133773 .leaf .leaf)) (.split 10149805 (.split 10144457 .leaf .leaf) (.split 10155161 .leaf .leaf)))) (.split 10198186 (.split 10176632 (.split 10165886 .leaf (.split 10171257 .leaf .leaf)) (.split 10187399 (.split 10182013 .leaf .leaf) (.split 10192790 .leaf .leaf))) (.split 10219821 (.split 10208993 (.split 10203587 .leaf .leaf) (.split 10214404 .leaf .leaf)) (.split 10230669 (.split 10225243 .leaf .leaf) (.split 10236101 .leaf .leaf))))) (.split 10323733 (.split 10279747 (.split 10257882 (.split 10246982 .leaf (.split 10252430 .leaf .leaf)) (.split 10268805 (.split 10263340 .leaf .leaf) (.split 10274273 .leaf .leaf))) (.split 10301698 (.split 10290712 (.split 10285226 .leaf .leaf) (.split 10296203 .leaf .leaf)) (.split 10312705 (.split 10307199 .leaf .leaf) (.split 10318216 .leaf .leaf)))) (.split 10362502 (.split 10340317 (.split 10329255 .leaf (.split 10334784 .leaf .leaf)) (.split 10351398 (.split 10345856 .leaf .leaf) (.split 10356947 .leaf .leaf))) (.split 10384774 (.split 10373627 (.split 10368062 .leaf .leaf) (.split 10379198 .leaf .leaf)) (.split 10395941 (.split 10390355 .leaf .leaf) (.split 10401533 .leaf .leaf))))))

private theorem ok_S027 : checkMTree witness_S027 10085946 10407130 = true := by
  decide +kernel

theorem sound_S027 {v : ℝ} (hv : (10085946 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10407130 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S027 hv

end Sphere.Work.M813
