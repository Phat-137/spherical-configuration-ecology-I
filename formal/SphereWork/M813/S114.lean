import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S114 : MTree := (.split 120877647 (.split 120578762 (.split 120439216 (.split 120359455 (.split 120319571 .leaf (.split 120339514 .leaf .leaf)) (.split 120399338 (.split 120379397 .leaf .leaf) (.split 120419278 .leaf .leaf))) (.split 120499027 (.split 120459154 .leaf (.split 120479091 .leaf .leaf)) (.split 120538897 (.split 120518962 .leaf .leaf) (.split 120558830 .leaf .leaf)))) (.split 120718264 (.split 120638553 (.split 120598693 .leaf (.split 120618624 .leaf .leaf)) (.split 120678410 (.split 120658482 .leaf .leaf) (.split 120698338 .leaf .leaf))) (.split 120797962 (.split 120758115 (.split 120738190 .leaf .leaf) (.split 120778039 .leaf .leaf)) (.split 120837806 (.split 120817884 .leaf .leaf) (.split 120857727 .leaf .leaf))))) (.split 121176344 (.split 121017063 (.split 120937402 (.split 120897567 .leaf (.split 120917485 .leaf .leaf)) (.split 120977234 (.split 120957318 .leaf .leaf) (.split 120997149 .leaf .leaf))) (.split 121096710 (.split 121056888 (.split 121036976 .leaf .leaf) (.split 121076799 .leaf .leaf)) (.split 121136529 (.split 121116620 .leaf .leaf) (.split 121156437 .leaf .leaf)))) (.split 121315670 (.split 121236060 (.split 121196249 .leaf (.split 121216155 .leaf .leaf)) (.split 121275867 (.split 121255964 .leaf .leaf) (.split 121295769 .leaf .leaf))) (.split 121395265 (.split 121355469 (.split 121335570 .leaf .leaf) (.split 121375367 .leaf .leaf)) (.split 121435059 (.split 121415162 .leaf .leaf) (.split 121454954 .leaf .leaf))))))

private theorem ok_S114 : checkMTree witness_S114 120299627 121474849 = true := by
  decide +kernel

theorem sound_S114 {v : ℝ} (hv : (120299627 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (121474849 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S114 hv

end Sphere.Work.M813
