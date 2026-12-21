import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S019 : MTree := (.split 8151575 (.split 8098246 (.split 8073582 (.split 8059549 (.split 8052551 .leaf (.split 8056049 .leaf .leaf)) (.split 8066560 (.split 8063054 .leaf .leaf) (.split 8070070 .leaf .leaf))) (.split 8084135 (.split 8077096 .leaf (.split 8080615 .leaf .leaf)) (.split 8091184 (.split 8087657 .leaf .leaf) (.split 8094713 .leaf .leaf)))) (.split 8123051 (.split 8108860 (.split 8101781 .leaf (.split 8105319 .leaf .leaf)) (.split 8115951 (.split 8112403 .leaf .leaf) (.split 8119499 .leaf .leaf))) (.split 8137291 (.split 8130164 (.split 8126607 .leaf .leaf) (.split 8133727 .leaf .leaf)) (.split 8144427 (.split 8140856 .leaf .leaf) (.split 8147999 .leaf .leaf))))) (.split 8205562 (.split 8176686 (.split 8162319 (.split 8155152 .leaf (.split 8158734 .leaf .leaf)) (.split 8169498 (.split 8165907 .leaf .leaf) (.split 8173091 .leaf .leaf))) (.split 8191100 (.split 8183887 (.split 8180286 .leaf .leaf) (.split 8187493 .leaf .leaf)) (.split 8198325 (.split 8194711 .leaf .leaf) (.split 8201941 .leaf .leaf)))) (.split 8230983 (.split 8216439 (.split 8209185 .leaf (.split 8212809 .leaf .leaf)) (.split 8223706 (.split 8220070 .leaf .leaf) (.split 8227343 .leaf .leaf))) (.split 8245574 (.split 8238271 (.split 8234625 .leaf .leaf) (.split 8241921 .leaf .leaf)) (.split 8252888 (.split 8249230 .leaf .leaf) (.split 8256551 .leaf .leaf))))))

private theorem ok_S019 : checkMTree witness_S019 8049055 8260216 = true := by
  decide +kernel

theorem sound_S019 {v : ℝ} (hv : (8049055 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8260216 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S019 hv

end Sphere.Work.M813
