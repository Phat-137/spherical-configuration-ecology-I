import SphereWork.M712.Edges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases

noncomputable section
open Real
namespace Sphere.M712Bridge
open Sphere.Tasks

abbrev unit : ℝ := 1099511627776
def initial : Box := ![(0,549755813888),(0,549755813888),(0,549755813888),
  (0,1099511627776),(0,1099511627776),(0,1099511627776)]

def angle (p : Fin 6 → ℝ) (i : Fin 6) := π * (p i / unit)

def chart (p : Fin 6 → ℝ) (a b m h k d : ℝ) : Prop :=
  p 4 + p 3 ≤ unit ∧ p 3 ≤ p 5 ∧
  a = cos (angle p 0) * cos (angle p 3) ∧
  h = cos (angle p 0) * sin (angle p 3) ∧
  b+d = cos (angle p 1) * cos (angle p 4) ∧
  m-k = cos (angle p 1) * sin (angle p 4) ∧
  b-d = cos (angle p 2) * cos (angle p 5) ∧
  -m-k = -(cos (angle p 2) * sin (angle p 5))

private theorem radius {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : ℝ, (0 ≤ u ∧ u ≤ 549755813888) ∧ cos (π * (u/unit)) = x := by
  refine ⟨arccos x / π * unit, ⟨by unfold unit; exact mul_nonneg (div_nonneg (arccos_nonneg x) pi_pos.le) (by norm_num), ?_⟩, ?_⟩
  · have h : arccos x / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr
      (by linarith [arccos_le_pi_div_two.mpr hx.1])
    unfold unit; linarith
  · rw [mul_div_cancel_right₀ _ (show unit ≠ 0 by unfold unit; norm_num),
      mul_div_cancel₀ _ pi_pos.ne']
    exact cos_arccos (by linarith [hx.1]) hx.2

theorem normalize {a b m h k d : ℝ} (hs : sortedSeven a b m h k d) :
    ∃ p, contains initial p ∧ chart p a b m h k d := by
  obtain ⟨_,_,_,_,η,x,y,l,r,q,hη,hx,hy,hxη,hηy,hl,hr,hq,e0,e1,e2,e3,e4,e5⟩ := hs
  obtain ⟨u,hu,eu⟩ := radius hl
  obtain ⟨v,hv,ev⟩ := radius hr
  obtain ⟨w,hw,ew⟩ := radius hq
  refine ⟨![u,v,w,unit*η,unit*x,unit*y],?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [initial] <;>
      first | exact hu | exact hv | exact hw | exact hη | exact hx | exact hy
  · rw [show π*(1-η) = π-π*η by ring,cos_pi_sub] at e0
    rw [show π*(1-η) = π-π*η by ring,sin_pi_sub] at e1
    rw [show π*(2-y) = 2*π-π*y by ring,cos_two_pi_sub] at e4
    rw [show π*(2-y) = 2*π-π*y by ring,sin_two_pi_sub] at e5
    have hunit : 0 < unit := by unfold unit; norm_num
    simp [chart,angle,mul_div_cancel_left₀ _ hunit.ne',eu,ev,ew]
    exact ⟨by rw [← mul_add]; exact mul_le_of_le_one_right hunit.le hxη,
      hηy,by linarith,e1,e2,e3,e4,by linarith⟩

theorem outside {a b m h k d : ℝ} {p : Fin 6 → ℝ} {B : Box}
    (hc : chart p a b m h k d) (hm : contains B p)
    (bad : 1099511627776 < (B 4).1 + (B 3).1 ∨ (B 5).2 < (B 3).1) : False := by
  rcases bad with bad|bad
  · have h : (1099511627776:ℝ) < ((B 4).1:ℝ) + (B 3).1 := by exact_mod_cast bad
    have h' := hc.1
    unfold unit at h'
    linarith [(hm 4).1,(hm 3).1]
  · have h : ((B 5).2:ℝ) < (B 3).1 := by exact_mod_cast bad
    linarith [hc.2.1,(hm 5).2,(hm 3).1]

theorem assemble {α : Type} {leaf : Box → α → Bool} {t : Tree α}
    (ok : check leaf initial t = true)
    (spec : ∀ f a b m h k d, ShiftSeries f → sortedSeven a b m h k d →
      pairedCritical f (oneFixed a b m h k d) →
      Energy (dot f) (oneFixed a b m h k d) ≤ Energy (dot f) reference7 →
      ∀ p, chart p a b m h k d → ∀ B v, contains B p → leaf B v = true →
      sevenRegion a b m h k d 0.28) : M712 := by
  intro f a b m h k d hs hx hp he
  obtain ⟨p,mem,hc⟩ := normalize hx
  exact sound (spec f a b m h k d hs hx hp he p hc) initial t mem ok

end Sphere.M712Bridge

