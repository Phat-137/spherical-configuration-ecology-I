import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S047 : MTree := (.split 23554255 (.split 23239725 (.split 23074299 (.split 22992185 (.split 22951277 .leaf (.split 22971718 .leaf .leaf)) (.split 23033192 (.split 23012676 .leaf .leaf) (.split 23053734 .leaf .leaf))) (.split 23156811 (.split 23115505 (.split 23094890 .leaf .leaf) (.split 23136145 .leaf .leaf)) (.split 23198216 (.split 23177500 .leaf .leaf) (.split 23218958 .leaf .leaf)))) (.split 23385798 (.split 23302176 (.split 23260517 .leaf (.split 23281334 .leaf .leaf)) (.split 23343937 (.split 23323043 .leaf .leaf) (.split 23364854 .leaf .leaf))) (.split 23469824 (.split 23427761 (.split 23406767 .leaf .leaf) (.split 23448779 .leaf .leaf)) (.split 23511989 (.split 23490894 .leaf .leaf) (.split 23533110 .leaf .leaf))))) (.split 23874518 (.split 23702993 (.split 23617847 (.split 23575427 .leaf (.split 23596625 .leaf .leaf)) (.split 23660368 (.split 23639094 .leaf .leaf) (.split 23681667 .leaf .leaf))) (.split 23788550 (.split 23745719 (.split 23724343 .leaf .leaf) (.split 23767122 .leaf .leaf)) (.split 23831483 (.split 23810003 .leaf .leaf) (.split 23852988 .leaf .leaf)))) (.split 24025952 (.split 23939262 (.split 23896073 .leaf (.split 23917654 .leaf .leaf)) (.split 23982556 (.split 23960897 .leaf .leaf) (.split 24004242 .leaf .leaf))) (.split 24113057 (.split 24069454 (.split 24047690 .leaf .leaf) (.split 24091243 .leaf .leaf)) (.split 24156765 (.split 24134898 .leaf .leaf) (.split 24178658 .leaf .leaf))))))

private theorem ok_S047 : checkMTree witness_S047 22930860 24200578 = true := by
  decide +kernel

theorem sound_S047 {v : ℝ} (hv : (22930860 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (24200578 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S047 hv

end Sphere.Work.M813
