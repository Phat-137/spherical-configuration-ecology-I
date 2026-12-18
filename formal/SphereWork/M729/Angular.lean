import SphereWork.M729.Reference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! The first derivative and the two enclosures used for every edge. -/

open Real

def orient (b : Bool) : ℝ := if b then -1 else 1

lemma orient_sign (b : Bool) : Sign (orient b) := by cases b <;> simp [orient, Sign]
lemma orient_abs (b : Bool) : |orient b| = 1 := by cases b <;> simp [orient]

def dot0 (s v w u : ℝ) := cos v*cos w*cos u + s*sin v*sin w
def dotV (s v w u : ℝ) := -(sin v*cos w*cos u) + s*cos v*sin w
def dotW (s v w u : ℝ) := -(cos v*sin w*cos u) + s*sin v*cos w
def dotU (v w u : ℝ) := -(cos v*cos w*sin u)

def loss (s v w u R S W : ℝ) :=
  let a := -(sin v*sin w*cos u+s*cos v*cos w)*R*S
  let b := -(sin v*cos w*sin u)*R*W
  let c := -(cos v*sin w*sin u)*S*W
  (R^2+S^2)*max 0 (dot0 s v w u)/2 + W^2*max 0 (cos v*cos w*cos u)/2 +
    max (a+|b+c|) (-a+|b-c|) + (R+S+W)^3/6

private lemma derivative_dot (s t v w u x y z : ℝ) :
    deriv (fun h => angleDot s t (v+h*x) (w+h*y) (u+h*z)) 0 =
      (-(t*sin v*cos w*cos u) + s*cos v*sin w)*x +
      (-(t*cos v*sin w*cos u) + s*sin v*cos w)*y +
      (-(t*cos v*cos w*sin u))*z := by
  have ha (a b : ℝ) : HasDerivAt (fun h => a+h*b) b 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a)
  have h := (((((ha v x).cos.const_mul t).mul (ha w y).cos).mul (ha u z).cos).add
    (((ha v x).sin.const_mul s).mul (ha w y).sin)).deriv
  unfold angleDot
  simp only [Pi.mul_apply, zero_mul, add_zero] at h
  refine h.trans ?_
  ring

lemma edge_limits (hM432 : M432)
    {s v w u x y z R S W : ℝ} (hs : Sign s) (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    let b := dot0 s v w u + (dotV s v w u*x + dotW s v w u*y + dotU v w u*z)
    let t := dot0 s (v+x) (w+y) (u+z)
    b - min ((R+S+W)^2/2) (loss s v w u R S W) ≤ t ∧
    t ≤ b + (R+S+W)^2/2 := by
  have hl := hM432 s 1 v w u x y z R S W hs (.inl rfl) hx hy hz
  have hs' : Sign (-s) := by rcases hs with rfl | rfl <;> simp [Sign]
  have hu := hM432 (-s) (-1) v w u x y z R S W hs' (.inr rfl) hx hy hz
  dsimp only at hl hu ⊢
  rw [derivative_dot] at hl hu
  simp only [angleDot, zero_mul, one_mul, add_zero, neg_mul] at hl hu
  constructor
  · simpa only [dot0, dotV, dotW, dotU, loss, neg_mul] using hl
  · have ht := le_trans (sub_le_sub_left (min_le_left _ _) _) hu
    unfold dot0 dotV dotW dotU
    linarith only [ht]

end
end Sphere.Proofs.M729Work
