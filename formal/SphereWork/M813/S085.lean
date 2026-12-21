import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S085 : MTree := (.split 84644393 (.split 84299930 (.split 84138949 (.split 84046893 (.split 84000846 .leaf (.split 84023871 .leaf .leaf)) (.split 84092927 (.split 84069912 .leaf .leaf) (.split 84115939 .leaf .leaf))) (.split 84207958 (.split 84161955 .leaf (.split 84184958 .leaf .leaf)) (.split 84253951 (.split 84230956 .leaf .leaf) (.split 84276942 .leaf .leaf)))) (.split 84460764 (.split 84368877 (.split 84322916 .leaf (.split 84345898 .leaf .leaf)) (.split 84414828 (.split 84391854 .leaf .leaf) (.split 84437797 .leaf .leaf))) (.split 84552603 (.split 84506689 (.split 84483728 .leaf .leaf) (.split 84529648 .leaf .leaf)) (.split 84598504 (.split 84575555 .leaf .leaf) (.split 84621450 .leaf .leaf))))) (.split 84988174 (.split 84804908 (.split 84713203 (.split 84667333 .leaf (.split 84690270 .leaf .leaf)) (.split 84759062 (.split 84736134 .leaf .leaf) (.split 84781987 .leaf .leaf))) (.split 84896565 (.split 84850742 (.split 84827827 .leaf .leaf) (.split 84873655 .leaf .leaf)) (.split 84942375 (.split 84919471 .leaf .leaf) (.split 84965276 .leaf .leaf)))) (.split 85148376 (.split 85056850 (.split 85011069 .leaf (.split 85033961 .leaf .leaf)) (.split 85102619 (.split 85079736 .leaf .leaf) (.split 85125499 .leaf .leaf))) (.split 85239853 (.split 85194120 (.split 85171249 .leaf .leaf) (.split 85216988 .leaf .leaf)) (.split 85285575 (.split 85262716 .leaf .leaf) (.split 85308431 .leaf .leaf))))))

private theorem ok_S085 : checkMTree witness_S085 83977818 85331284 = true := by
  decide +kernel

theorem sound_S085 {v : ℝ} (hv : (83977818 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (85331284 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S085 hv

end Sphere.Work.M813
