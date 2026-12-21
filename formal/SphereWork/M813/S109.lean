import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S109 : MTree := (.split 114941002 (.split 114637793 (.split 114496210 (.split 114415282 (.split 114374812 .leaf (.split 114395048 .leaf .leaf)) (.split 114455748 (.split 114435516 .leaf .leaf) (.split 114475979 .leaf .leaf))) (.split 114556895 (.split 114516440 .leaf (.split 114536668 .leaf .leaf)) (.split 114597346 (.split 114577121 .leaf .leaf) (.split 114617570 .leaf .leaf)))) (.split 114779320 (.split 114698453 (.split 114658014 .leaf (.split 114678234 .leaf .leaf)) (.split 114738888 (.split 114718671 .leaf .leaf) (.split 114759105 .leaf .leaf))) (.split 114860170 (.split 114819747 (.split 114799534 .leaf .leaf) (.split 114839959 .leaf .leaf)) (.split 114900589 (.split 114880380 .leaf .leaf) (.split 114920796 .leaf .leaf))))) (.split 115243958 (.split 115082412 (.split 115001613 (.split 114961207 .leaf (.split 114981411 .leaf .leaf)) (.split 115042015 (.split 115021814 .leaf .leaf) (.split 115062214 .leaf .leaf))) (.split 115163193 (.split 115122805 (.split 115102609 .leaf .leaf) (.split 115142999 .leaf .leaf)) (.split 115203578 (.split 115183386 .leaf .leaf) (.split 115223769 .leaf .leaf)))) (.split 115385256 (.split 115304520 (.split 115264147 .leaf (.split 115284334 .leaf .leaf)) (.split 115344891 (.split 115324706 .leaf .leaf) (.split 115365074 .leaf .leaf))) (.split 115465974 (.split 115425617 (.split 115405437 .leaf .leaf) (.split 115445796 .leaf .leaf)) (.split 115506327 (.split 115486151 .leaf .leaf) (.split 115526502 .leaf .leaf))))))

private theorem ok_S109 : checkMTree witness_S109 114354574 115546675 = true := by
  decide +kernel

theorem sound_S109 {v : ℝ} (hv : (114354574 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (115546675 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S109 hv

end Sphere.Work.M813
