import SphereWork.M721.TableSourcesSound
import Mathlib.Tactic.FinCases

/-! Analytic meanings of the five extra finite state rows. The two
mirror rows are genuine Gram values; the three square rows need no
configuration side-condition for their lower endpoint clamp. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

def singleBasesTicks (O : Prepared) : Fin 5 → I :=
  let s := O.S
  let t := 1-s.a*s.b*O.cz
  let r := O.A*O.B
  fun i => (![t+r,t-r,2*sq s.u,2*sq s.v,2*sq s.b] i).nonnegativePart

def singleBasesReal (a b u v z : ℝ) : Fin 5 → ℝ :=
  let t := 1-a*b*Real.cos z
  let r := rimRadius a*rimRadius b
  ![t+r,t-r,2*u^2,2*v^2,2*b^2]

theorem single_bases_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 5) :
    (singleBasesTicks O i).encloses (singleBasesReal a b u v z i) := by
  have hh := Dyadic.sub_sound (Dyadic.exact_sound 1)
    (Dyadic.mul_sound (Dyadic.mul_sound h.ha h.hb) h.hCz)
  have hr : (O.A*O.B).encloses (rimRadius a*rimRadius b) :=
    Dyadic.mul_sound h.hA h.hB
  obtain ⟨hp,hm⟩ := shifted_mirror_rows_nonnegative a b u v x y z hQ
  fin_cases i
  · exact Dyadic.nonnegativePart_sound (Dyadic.add_sound hh hr) hp
  · exact Dyadic.nonnegativePart_sound (Dyadic.sub_sound hh hr) hm
  · exact Dyadic.nonnegativePart_sound (Dyadic.mul_sound (Dyadic.exact_sound 2)
      (Dyadic.squareInterval_sound h.hu)) (mul_nonneg (by norm_num) (sq_nonneg u))
  · exact Dyadic.nonnegativePart_sound (Dyadic.mul_sound (Dyadic.exact_sound 2)
      (Dyadic.squareInterval_sound h.hv)) (mul_nonneg (by norm_num) (sq_nonneg v))
  · exact Dyadic.nonnegativePart_sound (Dyadic.mul_sound (Dyadic.exact_sound 2)
      (Dyadic.squareInterval_sound h.hb)) (mul_nonneg (by norm_num) (sq_nonneg b))

def singleTicks (G T : I) : Nat → I
  | 0 => Dyadic.point 1
  | n+1 => ((singleTicks G T n).mul T).div G

theorem single_ticks_sound {G T : I} {g t : ℝ}
    (hG : G.encloses g) (hg : 0<G.lo) (ht : T.encloses t) (n : ℕ) :
    (singleTicks G T n).encloses (scaledSingleRow g t n) := by
  induction n with
  | zero => exact Dyadic.exact_sound 1
  | succ n ih => exact Dyadic.div_sound hg (Dyadic.mul_sound ih ht) hG

theorem table_numeric_single_state_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 5) (n : ℕ) :
    (singleTicks (c 1400) (singleBasesTicks O i) n).encloses
      ((singleBasesReal a b u v z i)^n/((7:ℝ)/5)^n) := by
  have hG : (c 1400).encloses ((7:ℝ)/5) := by
    convert decimal_sound 1400 using 1 <;> norm_num
  have hs := single_ticks_sound hG (by decide) (single_bases_sound h hQ i) n
  rw [scaledSingle_exact (by norm_num : (7:ℝ)/5≠0)] at hs
  exact hs

end Sphere.Proofs.M721Work.TickForce
