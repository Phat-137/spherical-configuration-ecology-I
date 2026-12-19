import SphereWork.M721.IntervalExtras
import Mathlib.Tactic.FieldSimp

/-! A proof-carrying scalar lift of the executable fixed-point operators.
Unlike choosing a lower endpoint and pretending it is the exact physical
value, the interface keeps endpoint bounds explicit for the near-force
matrix transfer. -/
noncomputable section
namespace Sphere.Proofs.M721Work

namespace Dyadic

def exactTick (n : ℤ) : Dyadic := ⟨n,n⟩
def tickValue (n : ℤ) : ℝ := (n:ℝ)/scale

lemma exactTick_sound (n : ℤ) : (exactTick n).encloses (tickValue n) := by
  have h : scale*((n:ℝ)/scale)=(n:ℝ) := by
    field_simp [scale_pos.ne']
  exact ⟨le_of_eq h.symm,le_of_eq h⟩

lemma lower_value {I : Dyadic} {x : ℝ} (h : I.encloses x) : tickValue I.lo≤x := by
  exact (div_le_iff₀ scale_pos).mpr (by simpa only [mul_comm x scale] using h.1)

lemma upper_value {I : Dyadic} {x : ℝ} (h : I.encloses x) : x≤tickValue I.hi := by
  exact (le_div_iff₀ scale_pos).mpr (by simpa only [mul_comm x scale] using h.2)

lemma positive_lower {I : Dyadic} {x : ℝ} (h : I.encloses x) (hi : 0<I.lo) : 0<x := by
  have hl : (0:ℝ)<(I.lo:ℝ) := by exact_mod_cast hi
  exact (div_pos hl scale_pos).trans_le (lower_value h)

end Dyadic

structure CheckedScalar where
  ticks : Dyadic
  value : ℝ
  sound : ticks.encloses value

namespace CheckedScalar

def nearest (d : Dyadic) (x : ℝ) (h : d.encloses x) : CheckedScalar := ⟨d,x,h⟩

def int (n : ℤ) : CheckedScalar := ⟨Dyadic.point n,(n:ℝ),Dyadic.exact_sound n⟩

def add (a b : CheckedScalar) : CheckedScalar :=
  ⟨a.ticks.add b.ticks,a.value+b.value,Dyadic.add_sound a.sound b.sound⟩

def sub (a b : CheckedScalar) : CheckedScalar :=
  ⟨a.ticks.sub b.ticks,a.value-b.value,Dyadic.sub_sound a.sound b.sound⟩

def neg (a : CheckedScalar) : CheckedScalar :=
  ⟨a.ticks.neg,-a.value,Dyadic.neg_sound a.sound⟩

def mul (a b : CheckedScalar) : CheckedScalar :=
  ⟨a.ticks.mul b.ticks,a.value*b.value,Dyadic.mul_sound a.sound b.sound⟩

def div (a b : CheckedScalar) (hb : 0<b.ticks.lo) : CheckedScalar :=
  ⟨a.ticks.div b.ticks,a.value/b.value,Dyadic.div_sound hb a.sound b.sound⟩

def sq (a : CheckedScalar) : CheckedScalar :=
  ⟨a.ticks.squareInterval,a.value^2,Dyadic.squareInterval_sound a.sound⟩

def sqrt (a : CheckedScalar) (hn : 0≤a.value)
    (h : Dyadic.sqrtCheck a.ticks a.ticks.sqrtInterval) : CheckedScalar :=
  ⟨a.ticks.sqrtInterval,Real.sqrt a.value,Dyadic.sqrtInterval_sound h a.sound hn⟩

def lower (a : CheckedScalar) : CheckedScalar :=
  ⟨Dyadic.exactTick a.ticks.lo,Dyadic.tickValue a.ticks.lo,Dyadic.exactTick_sound _⟩

def upper (a : CheckedScalar) : CheckedScalar :=
  ⟨Dyadic.exactTick a.ticks.hi,Dyadic.tickValue a.ticks.hi,Dyadic.exactTick_sound _⟩

lemma lower_le (a : CheckedScalar) : a.lower.value≤a.value := Dyadic.lower_value a.sound

lemma le_upper (a : CheckedScalar) : a.value≤a.upper.value := Dyadic.upper_value a.sound

end CheckedScalar
end Sphere.Proofs.M721Work
