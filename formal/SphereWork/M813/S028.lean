import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S028 : MTree := (.split 10571856 (.split 10486072 (.split 10446466 (.split 10423956 (.split 10412733 .leaf (.split 10418343 .leaf .leaf)) (.split 10435200 (.split 10429574 .leaf .leaf) (.split 10440830 .leaf .leaf))) (.split 10463406 (.split 10452107 .leaf (.split 10457754 .leaf .leaf)) (.split 10474729 (.split 10469066 .leaf .leaf) (.split 10480396 .leaf .leaf)))) (.split 10525948 (.split 10503129 (.split 10491752 .leaf (.split 10497438 .leaf .leaf)) (.split 10514526 (.split 10508825 .leaf .leaf) (.split 10520235 .leaf .leaf))) (.split 10548857 (.split 10537392 (.split 10531668 .leaf .leaf) (.split 10543121 .leaf .leaf)) (.split 10560344 (.split 10554598 .leaf .leaf) (.split 10566098 .leaf .leaf))))) (.split 10658914 (.split 10612322 (.split 10589164 (.split 10577620 .leaf (.split 10583389 .leaf .leaf)) (.split 10600731 (.split 10594945 .leaf .leaf) (.split 10606524 .leaf .leaf))) (.split 10635572 (.split 10623935 (.split 10618126 .leaf .leaf) (.split 10629751 .leaf .leaf)) (.split 10647231 (.split 10641399 .leaf .leaf) (.split 10653069 .leaf .leaf)))) (.split 10699981 (.split 10676479 (.split 10664763 .leaf (.split 10670619 .leaf .leaf)) (.split 10688219 (.split 10682346 .leaf .leaf) (.split 10694097 .leaf .leaf))) (.split 10723575 (.split 10711766 (.split 10705871 .leaf .leaf) (.split 10717669 .leaf .leaf)) (.split 10735408 (.split 10729489 .leaf .leaf) (.split 10741333 .leaf .leaf))))))

private theorem ok_S028 : checkMTree witness_S028 10407130 10747264 = true := by
  decide +kernel

theorem sound_S028 {v : ℝ} (hv : (10407130 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10747264 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S028 hv

end Sphere.Work.M813
