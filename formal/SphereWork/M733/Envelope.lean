import SphereWork.M733.PowerError
namespace Sphere.M733Proof.Mid.QJet
open Sphere.Proofs.M732Work
def capQ (m d : ℚ) (k : ℕ) := ((k:ℚ)+2)*((k:ℚ)+1)/2*d^2*m^k
def curv (a : QJet) (y : ℚ) (k : ℕ) :=
  (capQ a.hi a.width k + capQ (a.hi+y) y k)/2
def lowEven (a : QJet) (y : ℚ) (k : ℕ) :=
  (a.slope (a.c^(k+2)+a.curv y k) (((k:ℚ)+2)*a.c^(k+1)) (a.curv y k)).scale ((4/5:ℚ)^(k+2))
lemma Fits.linear {a : QJet} {x : Coord} {v w : ℝ} {l c r : ℚ} (h : a.Fits x v)
    (e : |w-c-l*(v-a.c)| ≤ (r:ℝ)) : (a.slope c l r).Fits x w := by
  have f := Jet.I.slope h (c:=(c:ℝ)) (k:=(l:ℝ)) (r:=(r:ℝ)) (w:=w) e
  simpa [Fits,slope,real,Jet.slope] using f
lemma Fits.lowEven {a : QJet} {x : Coord} {p : Pulse} (h : a.Fits x p.v)
    (hx : ∀ i, |x i| ≤ 1) (hp : p.Sound) (hc : 0 ≤ a.c) {y : ℚ}
    (hy : |p.w| ≤ (y:ℝ)) (k : ℕ) :
    (a.lowEven y k).Fits x ((4/5:ℝ)^(k+2)*p.A (k+2)) := by
  have hw : |p.v-a.c| ≤ (a.width:ℝ) := by rw [width_eq];exact Jet.I.width_le h hx
  have m : (a.c:ℝ) ≤ a.hi := by rw [hi,Rat.cast_add];linarith [(abs_nonneg _).trans hw]
  have b := pair_rem hp (by exact_mod_cast hc : (0:ℝ) ≤ a.c) m (h.hi_le hx) hw hy k
  dsimp only at b
  have r : (a.curv y k : ℝ) = (capP a.hi a.width k+capP ((a.hi:ℝ)+y) y k)/2 := by
    simp [curv,capQ,capP]
  unfold QJet.lowEven
  rw [← show (Rat.cast ((4/5:ℚ)^(k+2)) : ℝ)=(4/5:ℝ)^(k+2) by simp]
  apply Fits.scale
  apply h.linear
  rw [Rat.cast_add,Rat.cast_pow,r,abs_le]
  push_cast
  constructor <;> linarith only [b.1,b.2]
def interval (l u : ℚ) : QJet := ⟨(l+u)/2,fun _ => 0,(u-l)/2⟩
lemma interval_ok {l u : ℚ} {w : ℝ} (x : Coord) (hl : (l:ℝ) ≤ w) (hu : w ≤ (u:ℝ)) :
    (interval l u).Fits x w := by
  simp [Fits,real,interval,Jet.I,Jet.eval,abs_le]
  constructor <;> linarith
#print axioms Fits.lowEven
end Sphere.M733Proof.Mid.QJet
