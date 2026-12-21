import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S045 : MTree := (.split 21210832 (.split 20939181 (.split 20814140 (.split 20743177 (.split 20707828 .leaf (.split 20725492 .leaf .leaf)) (.split 20778614 (.split 20760885 .leaf .leaf) (.split 20796366 .leaf .leaf))) (.split 20867595 (.split 20831936 .leaf (.split 20849754 .leaf .leaf)) (.split 20903344 (.split 20885457 .leaf .leaf) (.split 20921251 .leaf .leaf)))) (.split 21065319 (.split 20993105 (.split 20957133 .leaf (.split 20975108 .leaf .leaf)) (.split 21029168 (.split 21011125 .leaf .leaf) (.split 21047233 .leaf .leaf))) (.split 21137894 (.split 21101561 (.split 21083429 .leaf .leaf) (.split 21119716 .leaf .leaf)) (.split 21174318 (.split 21156095 .leaf .leaf) (.split 21192563 .leaf .leaf))))) (.split 21487613 (.split 21339352 (.split 21265775 (.split 21229123 .leaf (.split 21247437 .leaf .leaf)) (.split 21302517 (.split 21284134 .leaf .leaf) (.split 21320923 .leaf .leaf))) (.split 21413298 (.split 21376279 (.split 21357804 .leaf .leaf) (.split 21394776 .leaf .leaf)) (.split 21450410 (.split 21431843 .leaf .leaf) (.split 21468999 .leaf .leaf)))) (.split 21618555 (.split 21543591 (.split 21506250 .leaf (.split 21524909 .leaf .leaf)) (.split 21581027 (.split 21562297 .leaf .leaf) (.split 21599779 .leaf .leaf))) (.split 21693890 (.split 21656175 (.split 21637353 .leaf .leaf) (.split 21675020 .leaf .leaf)) (.split 21731699 (.split 21712782 .leaf .leaf) (.split 21750639 .leaf .leaf))))))

private theorem ok_S045 : checkMTree witness_S045 20690187 21769601 = true := by
  decide +kernel

theorem sound_S045 {v : ℝ} (hv : (20690187 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (21769601 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S045 hv

end Sphere.Work.M813
