import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S143 : MTree := (.split 154398378 (.split 154106135 (.split 153950295 (.split 153872381 (.split 153833425 .leaf (.split 153852903 .leaf .leaf)) (.split 153911337 (.split 153891859 .leaf .leaf) (.split 153930816 .leaf .leaf))) (.split 154028211 (.split 153989252 (.split 153969773 .leaf .leaf) (.split 154008731 .leaf .leaf)) (.split 154067173 (.split 154047692 .leaf .leaf) (.split 154086654 .leaf .leaf)))) (.split 154242507 (.split 154164578 (.split 154125616 .leaf (.split 154145097 .leaf .leaf)) (.split 154203542 (.split 154184059 .leaf .leaf) (.split 154223024 .leaf .leaf))) (.split 154320439 (.split 154281473 (.split 154261990 .leaf .leaf) (.split 154300956 .leaf .leaf)) (.split 154359408 (.split 154339923 .leaf .leaf) (.split 154378892 .leaf .leaf))))) (.split 154690684 (.split 154534780 (.split 154456834 (.split 154417863 .leaf (.split 154437349 .leaf .leaf)) (.split 154495807 (.split 154476321 .leaf .leaf) (.split 154515294 .leaf .leaf))) (.split 154612730 (.split 154573754 (.split 154554267 .leaf .leaf) (.split 154593242 .leaf .leaf)) (.split 154651706 (.split 154632218 .leaf .leaf) (.split 154671195 .leaf .leaf)))) (.split 154827114 (.split 154749153 (.split 154710174 .leaf (.split 154729663 .leaf .leaf)) (.split 154788133 (.split 154768643 .leaf .leaf) (.split 154807624 .leaf .leaf))) (.split 154905081 (.split 154866097 (.split 154846605 .leaf .leaf) (.split 154885589 .leaf .leaf)) (.split 154944067 (.split 154924574 .leaf .leaf) (.split 154963560 .leaf .leaf))))))

private theorem ok_S143 : checkMTree witness_S143 153813948 154981283 = true := by
  decide +kernel

theorem sound_S143 {v : ℝ} (hv : (153813948 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S143 hv

end Sphere.Work.M813
