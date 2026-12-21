import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S122 : MTree := (.split 130218956 (.split 129924801 (.split 129787488 (.split 129709014 (.split 129669774 .leaf (.split 129689394 .leaf .leaf)) (.split 129748252 (.split 129728634 .leaf .leaf) (.split 129767870 .leaf .leaf))) (.split 129846340 (.split 129807106 .leaf (.split 129826723 .leaf .leaf)) (.split 129885572 (.split 129865956 .leaf .leaf) (.split 129905187 .leaf .leaf)))) (.split 130062087 (.split 129983640 (.split 129944415 .leaf (.split 129964028 .leaf .leaf)) (.split 130022864 (.split 130003252 .leaf .leaf) (.split 130042476 .leaf .leaf))) (.split 130140525 (.split 130101307 (.split 130081697 .leaf .leaf) (.split 130120916 .leaf .leaf)) (.split 130179741 (.split 130160133 .leaf .leaf) (.split 130199349 .leaf .leaf))))) (.split 130513002 (.split 130356190 (.split 130277773 (.split 130238562 .leaf (.split 130258168 .leaf .leaf)) (.split 130316982 (.split 130297378 .leaf .leaf) (.split 130336587 .leaf .leaf))) (.split 130434601 (.split 130395397 (.split 130375794 .leaf .leaf) (.split 130414999 .leaf .leaf)) (.split 130473802 (.split 130454202 .leaf .leaf) (.split 130493402 .leaf .leaf)))) (.split 130650185 (.split 130571798 (.split 130532601 .leaf (.split 130552200 .leaf .leaf)) (.split 130610993 (.split 130591396 .leaf .leaf) (.split 130630589 .leaf .leaf))) (.split 130728565 (.split 130689376 (.split 130669781 .leaf .leaf) (.split 130708971 .leaf .leaf)) (.split 130767752 (.split 130748159 .leaf .leaf) (.split 130787345 .leaf .leaf))))))

private theorem ok_S122 : checkMTree witness_S122 129650153 130806937 = true := by
  decide +kernel

theorem sound_S122 {v : ℝ} (hv : (129650153 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (130806937 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S122 hv

end Sphere.Work.M813
