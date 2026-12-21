import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S136 : MTree := (.split 146347733 (.split 146056389 (.split 145920427 (.split 145842735 (.split 145803890 .leaf (.split 145823313 .leaf .leaf)) (.split 145881581 (.split 145862158 .leaf .leaf) (.split 145901004 .leaf .leaf))) (.split 145978696 (.split 145939850 .leaf (.split 145959273 .leaf .leaf)) (.split 146017542 (.split 145998119 .leaf .leaf) (.split 146036965 .leaf .leaf)))) (.split 146192348 (.split 146114658 (.split 146075812 .leaf (.split 146095235 .leaf .leaf)) (.split 146153503 (.split 146134081 .leaf .leaf) (.split 146172926 .leaf .leaf))) (.split 146270041 (.split 146231195 (.split 146211772 .leaf .leaf) (.split 146250618 .leaf .leaf)) (.split 146308887 (.split 146289464 .leaf .leaf) (.split 146328310 .leaf .leaf))))) (.split 146639087 (.split 146483697 (.split 146406002 (.split 146367156 .leaf (.split 146386579 .leaf .leaf)) (.split 146444849 (.split 146425425 .leaf .leaf) (.split 146464273 .leaf .leaf))) (.split 146561392 (.split 146522544 (.split 146503120 .leaf .leaf) (.split 146541968 .leaf .leaf)) (.split 146600239 (.split 146580816 .leaf .leaf) (.split 146619663 .leaf .leaf)))) (.split 146775053 (.split 146697357 (.split 146658511 .leaf (.split 146677934 .leaf .leaf)) (.split 146736205 (.split 146716781 .leaf .leaf) (.split 146755629 .leaf .leaf))) (.split 146852751 (.split 146813902 (.split 146794477 .leaf .leaf) (.split 146833327 .leaf .leaf)) (.split 146891599 (.split 146872175 .leaf .leaf) (.split 146911023 .leaf .leaf))))))

private theorem ok_S136 : checkMTree witness_S136 145784467 146930447 = true := by
  decide +kernel

theorem sound_S136 {v : ℝ} (hv : (145784467 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (146930447 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S136 hv

end Sphere.Work.M813
