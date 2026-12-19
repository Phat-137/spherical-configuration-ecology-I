import SphereWork.M721.Dyadic
import SphereWork.M721.ScaledPowers

/-! Two-register streaming implementation of the 49 finite force levels.
The interval evaluator uses O(n) arithmetic, not an unrolled expression
tree that duplicates a previous S or L computation on each occurrence. -/
namespace Sphere.Proofs.M721Work

structure ForcePairTicks where
  S : Dyadic
  L : Dyadic

def forcePairStart : ForcePairTicks :=
  ⟨Dyadic.point 1,Dyadic.point 0⟩

def forcePairStep (g t w2 : Dyadic) (F : ForcePairTicks) : ForcePairTicks :=
  ⟨((t.mul F.S).add (w2.mul F.L)).div g, (F.S.add (t.mul F.L)).div g⟩

def forcePairTicks (g t w2 : Dyadic) : Nat → ForcePairTicks
  | 0 => forcePairStart
  | n+1 => forcePairStep g t w2 (forcePairTicks g t w2 n)

lemma forcePairTicks_sound {G T W : Dyadic} {g t w : ℝ} (hG : G.encloses g)
    (hpos : 0<G.lo) (hT : T.encloses t) (hW : W.encloses (w^2)) (n : ℕ) :
    let F := forcePairTicks G T W n
    let V := scaledPairState g t w n
    F.S.encloses V.1 ∧ F.L.encloses V.2 := by
  induction n with
  | zero =>
    exact ⟨Dyadic.exact_sound 1,Dyadic.exact_sound 0⟩
  | succ n ih =>
    exact ⟨Dyadic.div_sound hpos
      (Dyadic.add_sound (Dyadic.mul_sound hT ih.1) (Dyadic.mul_sound hW ih.2)) hG,
      Dyadic.div_sound hpos (Dyadic.add_sound ih.1 (Dyadic.mul_sound hT ih.2)) hG⟩

def forceSingleTicks (g t : Dyadic) : Nat → Dyadic
  | 0 => Dyadic.point 1
  | n+1 => ((forceSingleTicks g t n).mul t).div g

lemma forceSingleTicks_sound {G T : Dyadic} {g t : ℝ}
    (hG : G.encloses g) (hpos : 0<G.lo) (hT : T.encloses t) (n : ℕ) :
    (forceSingleTicks G T n).encloses (scaledSingleRow g t n) := by
  induction n with
  | zero => exact Dyadic.exact_sound 1
  | succ n ih => exact Dyadic.div_sound hpos (Dyadic.mul_sound ih hT) hG

end Sphere.Proofs.M721Work
