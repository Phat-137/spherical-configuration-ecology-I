import SphereWork.M813.Core

namespace Sphere.Work.M813

private def witness_S042 : MTree := (.split 18308674 (.split 18091029 (.split 17990848 (.split 17933995 (.split 17905673 .leaf (.split 17919825 .leaf .leaf)) (.split 17962386 (.split 17948183 .leaf .leaf) (.split 17976608 .leaf .leaf))) (.split 18033676 (.split 18005106 .leaf (.split 18019383 .leaf .leaf)) (.split 18062316 (.split 18047986 .leaf .leaf) (.split 18076664 .leaf .leaf)))) (.split 18192090 (.split 18134233 (.split 18105412 .leaf (.split 18119814 .leaf .leaf)) (.split 18163125 (.split 18148671 .leaf .leaf) (.split 18177598 .leaf .leaf))) (.split 18250234 (.split 18221127 (.split 18206599 .leaf .leaf) (.split 18235671 .leaf .leaf)) (.split 18279418 (.split 18264817 .leaf .leaf) (.split 18294036 .leaf .leaf))))) (.split 18530434 (.split 18411643 (.split 18352693 (.split 18323328 .leaf (.split 18338002 .leaf .leaf)) (.split 18382132 (.split 18367403 .leaf .leaf) (.split 18396878 .leaf .leaf))) (.split 18470889 (.split 18441228 (.split 18426426 .leaf .leaf) (.split 18456050 .leaf .leaf)) (.split 18500624 (.split 18485748 .leaf .leaf) (.split 18515520 .leaf .leaf)))) (.split 18635352 (.split 18575287 (.split 18545367 .leaf (.split 18560317 .leaf .leaf)) (.split 18605281 (.split 18590274 .leaf .leaf) (.split 18620307 .leaf .leaf))) (.split 18695721 (.split 18665499 (.split 18650417 .leaf .leaf) (.split 18680601 .leaf .leaf)) (.split 18726018 (.split 18710859 .leaf .leaf) (.split 18741195 .leaf .leaf))))))

private theorem ok_S042 : checkMTree witness_S042 17891540 18756392 = true := by
  decide +kernel

theorem sound_S042 {v : ℝ} (hv : (17891540 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (18756392 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S042 hv

end Sphere.Work.M813
