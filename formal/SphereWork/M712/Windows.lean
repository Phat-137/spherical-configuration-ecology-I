import SphereWork.M712.Natural
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

inductive Windows where
  | tail (w : Witness) (u : ℤ)
  | chord (w : Witness) (k : ℕ) (u v : ℤ) (rest : Windows)

/-- Only the formulas already in the cloud arithmetic shards. -/
def Arithmetic (n : ℕ) : Windows → Prop
  | .tail w u => Sphere.Numerics.tail w.s w.c (n+1 : ℕ) u = true
  | .chord w k u v r => Sphere.Numerics.chord w.s w.c (n+1 : ℕ) k u v = true ∧
      Arithmetic k r

def checkWindows (test : Witness → ℕ → Bool) (n : ℕ) : Windows → Bool
  | .tail w u => test w n && decide ((refI (n+1)).2 ≤ u)
  | .chord w k u v r => test w n && decide ((refI (n+1)).2 ≤ u) &&
      decide ((refI k).2 ≤ v) && checkWindows test k r

def Cover (Y : Points 7) (n : ℕ) : Prop :=
  ∀ j : ℕ, n+1 ≤ j → ∃ m : ℕ, ∃ w : Witness, m+1 ≤ j ∧ Minorant Y w m ∧
    EndpointComparison j m w.s w.c

theorem cover_ok {Y : Points 7} {test : Witness → ℕ → Bool}
    (href : M320) (sound : ∀ w n, test w n = true → Minorant Y w n)
    {n : ℕ} {ws : Windows} (ar : Arithmetic n ws)
    (ok : checkWindows test n ws = true) : Cover Y n := by
  induction ws generalizing n with
  | tail w u =>
    simp only [checkWindows,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [Arithmetic] at ar
    exact fun j hj => ⟨n,w,hj,sound w n ok.1,tail_endpoint href hj ar ok.2⟩
  | chord w k u v rest ih =>
    simp only [checkWindows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ht,hu⟩,hv⟩,hr⟩ := ok
    rw [Arithmetic] at ar
    intro j hj
    rcases le_or_gt j k with h|h
    · exact ⟨n,w,hj,sound w n ht,chord_endpoint href hj h ar.1 hu hv⟩
    · exact ih ar.2 hr j h

theorem bound_of_cover {Y : Points 7} (h : Cover Y 2) : Bound Y := by
  intro j hj
  obtain ⟨m,w,hm,⟨z,hz,hs,hc⟩,e⟩ := h j hj
  exact ⟨m,z,w.s,w.c,hm,hz,hs,hc,e⟩

def degreeCheck (B : Box) (ws : Windows) :=
  inside B && checkWindows (validLine (row B).T) 2 ws

theorem degree_ok {B : Box} {ws : Windows} (href : M320)
    {a b m h k d : ℝ} {p : Fin 6 → ℝ} (hc : chart p a b m h k d) (hm : contains B p)
    (ar : Arithmetic 2 ws) (ok : degreeCheck B ws = true) : Bound (oneFixed a b m h k d) := by
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp ok
  exact bound_of_cover (cover_ok href (fun _ _ => natural_ok (row_ok hc hm hb).ht) ar ht)

theorem assemble_natural {index : Box → ℕ → Bool} {t : Tree Entry}
    (mom : M122) (href : M320) (bal : M711)
    (ok : check (accepts index) initial t = true)
    (degrees : ∀ B v, index B v = true → ∃ ws, Arithmetic 2 ws ∧ degreeCheck B ws = true) :
    M712 := by
  apply connect mom href bal ok
  intro a b m h k d hs p hc B v hm hv
  obtain ⟨ws,ar,ht⟩ := degrees B v hv
  exact degree_ok href hc hm ar ht
end Sphere.M712Bridge.Fx

