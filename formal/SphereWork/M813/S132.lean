import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S132 : MTree := (.split 141743995 (.split 141452495 (.split 141316451 (.split 141238710 (.split 141199838 .leaf (.split 141219274 .leaf .leaf)) (.split 141277580 (.split 141258145 .leaf .leaf) (.split 141297016 .leaf .leaf))) (.split 141374756 (.split 141335886 .leaf (.split 141355321 .leaf .leaf)) (.split 141413625 (.split 141394190 .leaf .leaf) (.split 141433060 .leaf .leaf)))) (.split 141588532 (.split 141510798 (.split 141471930 .leaf (.split 141491364 .leaf .leaf)) (.split 141549665 (.split 141530231 .leaf .leaf) (.split 141569099 .leaf .leaf))) (.split 141666264 (.split 141627398 (.split 141607965 .leaf .leaf) (.split 141646831 .leaf .leaf)) (.split 141705130 (.split 141685697 .leaf .leaf) (.split 141724563 .leaf .leaf))))) (.split 142035470 (.split 141880019 (.split 141802291 (.split 141763427 .leaf (.split 141782859 .leaf .leaf)) (.split 141841156 (.split 141821723 .leaf .leaf) (.split 141860588 .leaf .leaf))) (.split 141957745 (.split 141918883 (.split 141899451 .leaf .leaf) (.split 141938314 .leaf .leaf)) (.split 141996608 (.split 141977176 .leaf .leaf) (.split 142016039 .leaf .leaf)))) (.split 142171484 (.split 142093762 (.split 142054901 .leaf (.split 142074331 .leaf .leaf)) (.split 142132624 (.split 142113193 .leaf .leaf) (.split 142152054 .leaf .leaf))) (.split 142249205 (.split 142210345 (.split 142190914 .leaf .leaf) (.split 142229775 .leaf .leaf)) (.split 142288064 (.split 142268634 .leaf .leaf) (.split 142307493 .leaf .leaf))))))

private theorem ok_S132 : checkMTree witness_S132 141180402 142326923 = true := by
  decide +kernel

theorem sound_S132 {v : ℝ} (hv : (141180402 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (142326923 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S132 hv

end Sphere.Work.M813
