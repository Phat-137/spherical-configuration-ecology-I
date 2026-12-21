import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S014 : MTree := (.split 7207694 (.split 7165325 (.split 7145712 (.split 7134550 (.split 7128982 .leaf (.split 7131765 .leaf .leaf)) (.split 7140127 (.split 7137337 .leaf .leaf) (.split 7142918 .leaf .leaf))) (.split 7154106 (.split 7148507 .leaf (.split 7151306 .leaf .leaf)) (.split 7159711 (.split 7156907 .leaf .leaf) (.split 7162516 .leaf .leaf)))) (.split 7185040 (.split 7173761 (.split 7168134 .leaf (.split 7170947 .leaf .leaf)) (.split 7179397 (.split 7176579 .leaf .leaf) (.split 7182217 .leaf .leaf))) (.split 7196349 (.split 7190691 (.split 7187864 .leaf .leaf) (.split 7193519 .leaf .leaf)) (.split 7202017 (.split 7199182 .leaf .leaf) (.split 7204856 .leaf .leaf))))) (.split 7250538 (.split 7227628 (.split 7216226 (.split 7210536 .leaf (.split 7213379 .leaf .leaf)) (.split 7221924 (.split 7219074 .leaf .leaf) (.split 7224775 .leaf .leaf))) (.split 7239067 (.split 7233344 (.split 7230485 .leaf .leaf) (.split 7236204 .leaf .leaf)) (.split 7244799 (.split 7241932 .leaf .leaf) (.split 7247667 .leaf .leaf)))) (.split 7270697 (.split 7259165 (.split 7253412 .leaf (.split 7256288 .leaf .leaf)) (.split 7264927 (.split 7262045 .leaf .leaf) (.split 7267812 .leaf .leaf))) (.split 7282264 (.split 7276476 (.split 7273586 .leaf .leaf) (.split 7279369 .leaf .leaf)) (.split 7288060 (.split 7285161 .leaf .leaf) (.split 7290961 .leaf .leaf))))))

private theorem ok_S014 : checkMTree witness_S014 7126201 7293865 = true := by
  decide +kernel

theorem sound_S014 {v : ℝ} (hv : (7126201 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7293865 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S014 hv

end Sphere.Work.M813
