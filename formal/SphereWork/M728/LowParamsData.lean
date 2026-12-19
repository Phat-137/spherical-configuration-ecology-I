import SphereWork.M728.FastCheckers
import SphereWork.M728.LowTargets
import SphereWork.M728.SideCover

/-! Pre-rounded Q40 parameter literals and soundness proofs for `M728`
low-order (`n ∈ {5, 8, 12, 17}` with bumped anchor targets) and high-order
(`n ∈ {24, 40, 80}`) angular coverings. -/
namespace Sphere.Proofs.M728Work
namespace ParamsData

open FastCheckers SideCover Sphere.Tasks Sphere.Work.M728

private theorem contains_q40 {lo hi : Int} {r : ℝ}
    (h1 : (lo : ℝ) ≤ (1099511627776 : ℝ) * r)
    (h2 : (1099511627776 : ℝ) * r ≤ (hi : ℝ)) :
    Contains ⟨lo, hi⟩ r := by
  unfold Contains
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  rw [hG]; exact ⟨h1, h2⟩

def pLow5 : LowParams :=
  ⟨5, ⟨1484340697497, 1484340697498⟩, ⟨45189927901, 45189927902⟩, ⟨202090237185, 202090237186⟩, ⟨1470710565096, 1470710565097⟩, ⟨2546612777779, 2546612777780⟩, ⟨1357269392424, 1357269392425⟩,
   [⟨2267742732288, 2267742732288⟩, ⟨1099511627776, 1099511627776⟩], ⟨-30129864557, -30129864556⟩⟩

theorem pLow5_sound (ref : ∀ n, normalizedJ n = referenceRadical n) :
    pLow5.Sound (0 : LowRow) (requiredSide (0 : LowRow) + (25 : ℝ) / 1000) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · exact contains_q40 (by norm_num [lowLambda]) (by norm_num [lowLambda])
  · exact contains_q40 (by norm_num [lowMu]) (by norm_num [lowMu])
  · exact contains_q40 (by norm_num [lowNu]) (by norm_num [lowNu])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · unfold pLow5 quotientCoeffs; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val]
    exact List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.nil))
  · have heq : requiredSide (0 : LowRow) + (25 : ℝ) / 1000 = (sideTargetRat (0 : LowRow)).value + (25 : ℝ) / 1000 := by
      rw [side_target_value ref (0 : LowRow)]
    rw [heq]; exact contains_q40 (by norm_num [IntRatio.value, sideTargetRat]) (by norm_num [IntRatio.value, sideTargetRat])

def pLow8 : LowParams :=
  ⟨8, ⟨3799912185593, 3799912185594⟩, ⟨-462014785992, -462014785991⟩, ⟨391755992976, 391755992977⟩, ⟨1393644265308, 1393644265309⟩, ⟨3272736370650, 3272736370651⟩, ⟨2001429791376, 2001429791377⟩,
   [⟨4420468745227, 4420468745228⟩, ⟨3924080763863, 3924080763864⟩, ⟨3217231152414, 3217231152415⟩, ⟨2267742732288, 2267742732288⟩, ⟨1099511627776, 1099511627776⟩], ⟨275048830606, 275048830607⟩⟩

theorem pLow8_sound (ref : ∀ n, normalizedJ n = referenceRadical n) :
    pLow8.Sound (3 : LowRow) (requiredSide (3 : LowRow) + (11 : ℝ) / 100) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · exact contains_q40 (by norm_num [lowLambda]) (by norm_num [lowLambda])
  · exact contains_q40 (by norm_num [lowMu]) (by norm_num [lowMu])
  · exact contains_q40 (by norm_num [lowNu]) (by norm_num [lowNu])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · unfold pLow8 quotientCoeffs; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val]
    exact List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.nil)))))
  · have heq : requiredSide (3 : LowRow) + (11 : ℝ) / 100 = (sideTargetRat (3 : LowRow)).value + (11 : ℝ) / 100 := by
      rw [side_target_value ref (3 : LowRow)]
    rw [heq]; exact contains_q40 (by norm_num [IntRatio.value, sideTargetRat]) (by norm_num [IntRatio.value, sideTargetRat])

def pLow12 : LowParams :=
  ⟨12, ⟨8549802417586, 8549802417587⟩, ⟨-749976881307, -749976881306⟩, ⟨646732739457, 646732739458⟩, ⟨1151482890701, 1151482890702⟩, ⟨3204700482509, 3204700482510⟩, ⟨2070853067642, 2070853067643⟩,
   [⟨4989299562113, 4989299562114⟩, ⟨5002503646114, 5002503646115⟩, ⟨4928673640543, 4928673640544⟩, ⟨4744129875856, 4744129875857⟩, ⟨4420468745227, 4420468745228⟩, ⟨3924080763863, 3924080763864⟩, ⟨3217231152414, 3217231152415⟩, ⟨2267742732288, 2267742732288⟩, ⟨1099511627776, 1099511627776⟩], ⟨362558063377, 362558063378⟩⟩

theorem pLow12_sound (ref : ∀ n, normalizedJ n = referenceRadical n) :
    pLow12.Sound (7 : LowRow) (requiredSide (7 : LowRow) + (19 : ℝ) / 100) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · exact contains_q40 (by norm_num [lowLambda]) (by norm_num [lowLambda])
  · exact contains_q40 (by norm_num [lowMu]) (by norm_num [lowMu])
  · exact contains_q40 (by norm_num [lowNu]) (by norm_num [lowNu])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · unfold pLow12 quotientCoeffs; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val]
    exact List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.nil)))))))))
  · have heq : requiredSide (7 : LowRow) + (19 : ℝ) / 100 = (sideTargetRat (7 : LowRow)).value + (19 : ℝ) / 100 := by
      rw [side_target_value ref (7 : LowRow)]
    rw [heq]; exact contains_q40 (by norm_num [IntRatio.value, sideTargetRat]) (by norm_num [IntRatio.value, sideTargetRat])

def pLow17 : LowParams :=
  ⟨17, ⟨17158978463072, 17158978463073⟩, ⟨-504016130173, -504016130172⟩, ⟨1308748690541, 1308748690542⟩, ⟨818592967264, 818592967265⟩, ⟨2521022668276, 2521022668277⟩, ⟨1674501719780, 1674501719781⟩,
   [⟨4195331481051, 4195331481052⟩, ⟨4410347131770, 4410347131771⟩, ⟨4607131264936, 4607131264937⟩, ⟨4776866161064, 4776866161065⟩, ⟨4908688752929, 4908688752930⟩, ⟨4989299562113, 4989299562114⟩, ⟨5002503646114, 5002503646115⟩, ⟨4928673640543, 4928673640544⟩, ⟨4744129875856, 4744129875857⟩, ⟨4420468745227, 4420468745228⟩, ⟨3924080763863, 3924080763864⟩, ⟨3217231152414, 3217231152415⟩, ⟨2267742732288, 2267742732288⟩, ⟨1099511627776, 1099511627776⟩], ⟨-270481067652, -270481067651⟩⟩

theorem pLow17_sound (ref : ∀ n, normalizedJ n = referenceRadical n) :
    pLow17.Sound (12 : LowRow) (requiredSide (12 : LowRow) + (35 : ℝ) / 100) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · exact contains_q40 (by norm_num [lowLambda]) (by norm_num [lowLambda])
  · exact contains_q40 (by norm_num [lowMu]) (by norm_num [lowMu])
  · exact contains_q40 (by norm_num [lowNu]) (by norm_num [lowNu])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · exact contains_q40 (by norm_num [cubicCoeffs]) (by norm_num [cubicCoeffs])
  · unfold pLow17 quotientCoeffs; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val]
    exact List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.cons (contains_q40 (by norm_num) (by norm_num)) (List.Forall₂.nil))))))))))))))
  · have heq : requiredSide (12 : LowRow) + (35 : ℝ) / 100 = (sideTargetRat (12 : LowRow)).value + (35 : ℝ) / 100 := by
      rw [side_target_value ref (12 : LowRow)]
    rw [heq]; exact contains_q40 (by norm_num [IntRatio.value, sideTargetRat]) (by norm_num [IntRatio.value, sideTargetRat])

def lamHigh24S : DInterval := ⟨44860074413260, 44860074413261⟩
def tgtHigh24S : DInterval := ⟨-1379887092859, -1379887092858⟩
theorem lamHigh24S_sound : Contains lamHigh24S ((204 : ℝ) / 5) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh24S_sound : Contains tgtHigh24S ((-251 : ℝ) / 200) :=
  contains_q40 (by norm_num) (by norm_num)

def lamHigh24W : DInterval := ⟨44860074413260, 44860074413261⟩
def tgtHigh24W : DInterval := ⟨-6547591743407, -6547591743406⟩
theorem lamHigh24W_sound : Contains lamHigh24W ((204 : ℝ) / 5) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh24W_sound : Contains tgtHigh24W ((-1191 : ℝ) / 200) :=
  contains_q40 (by norm_num) (by norm_num)

def lamHigh40S : DInterval := ⟨74766790688768, 74766790688768⟩
def tgtHigh40S : DInterval := ⟨-5442582557492, -5442582557491⟩
theorem lamHigh40S_sound : Contains lamHigh40S ((68 : ℝ) / 1) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh40S_sound : Contains tgtHigh40S ((-99 : ℝ) / 20) :=
  contains_q40 (by norm_num) (by norm_num)

def lamHigh40W : DInterval := ⟨74766790688768, 74766790688768⟩
def tgtHigh40W : DInterval := ⟨-13359066277479, -13359066277478⟩
theorem lamHigh40W_sound : Contains lamHigh40W ((68 : ℝ) / 1) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh40W_sound : Contains tgtHigh40W ((-243 : ℝ) / 20) :=
  contains_q40 (by norm_num) (by norm_num)

def lamHigh80S : DInterval := ⟨149533581377536, 149533581377536⟩
def tgtHigh80S : DInterval := ⟨-15723016277197, -15723016277196⟩
theorem lamHigh80S_sound : Contains lamHigh80S ((136 : ℝ) / 1) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh80S_sound : Contains tgtHigh80S ((-143 : ℝ) / 10) :=
  contains_q40 (by norm_num) (by norm_num)

def lamHigh80W : DInterval := ⟨149533581377536, 149533581377536⟩
def tgtHigh80W : DInterval := ⟨-30236569763840, -30236569763840⟩
theorem lamHigh80W_sound : Contains lamHigh80W ((136 : ℝ) / 1) :=
  contains_q40 (by norm_num) (by norm_num)
theorem tgtHigh80W_sound : Contains tgtHigh80W ((-55 : ℝ) / 2) :=
  contains_q40 (by norm_num) (by norm_num)

end ParamsData
end Sphere.Proofs.M728Work
