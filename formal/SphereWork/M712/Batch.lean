import SphereWork.M712.Repair
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

/-- A batch exports only its geometric assertion on the given subbox. -/
def Closed (B : Box) : Prop :=
  M320 → ∀ a b m h k d p, chart p a b m h k d → contains initial p →
    contains B p → ∃ C, contains C p ∧ Leaf a b m h k d C

theorem oldOutside {B : Box}
    (out : ∀ {a b m h k d : ℝ} {p : Fin 6 → ℝ}, chart p a b m h k d → contains B p → False) :
    Closed B := fun _ _ _ _ _ _ _ _ hc _ hm => (out hc hm).elim

theorem byRegion {B : Box} (tag : ℕ) (ok : selected B tag = true) : Closed B :=
  fun _ _ _ _ _ _ _ _ hc hr hm => ⟨B,hm,selected_ok hc hr hm ok⟩

theorem byDegree {B : Box} (ws : Windows) (ar : Arithmetic 2 ws)
    (ok : repair B ws = true) : Closed B := by
  obtain ⟨_,ha,hb⟩ := repair_ok ar ok
  intro href a b m h k d p hc _ hm
  exact ⟨B,hm,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (degree_ok href hc hm ha hb)))))⟩

theorem combine {B U L : Box} (i : Fin 6) (hu : Closed U) (hl : Closed L)
    (eq : ∀ j, U j = hi B i j ∧ L j = lo B i j) : Closed B := by
  rw [show U = hi B i from funext (fun j => (eq j).1)] at hu
  rw [show L = lo B i from funext (fun j => (eq j).2)] at hl
  intro href a b m h k d p hc hr hm
  rcases le_total (mid B i : ℝ) (p i) with z|z
  · apply hu href a b m h k d p hc hr
    intro j
    by_cases e : j = i
    · subst j; simpa [hi] using And.intro z (hm i).2
    · simpa [hi,e] using hm j
  · apply hl href a b m h k d p hc hr
    intro j
    by_cases e : j = i
    · subst j; simpa [lo] using And.intro (hm i).1 z
    · simpa [lo,e] using hm j

theorem finish (closed : Closed initial) (mom : M122) (href : M320) (bal : M711) : M712 := by
  intro f a b m h k d hf hs hp he
  obtain ⟨p,hm,hc⟩ := normalize hs
  obtain ⟨B,hm,leaf⟩ := closed href a b m h k d p hc hm hm
  rcases leaf with bad|⟨u,r,s,t,i,j,l⟩|⟨u,q,r,s,t,i,j,l⟩|bad|⟨u,v,r,s⟩|bound
  · exact (outside hc hm bad).elim
  · exact small _ _ _ _ _ _ hs u r s t i j l
  · exact large _ _ _ _ _ _ hs u q r s t i j l
  · exact (Angular.exclude_five bal hf hs hp bad).elim
  · exact (PairTurn.exclude_last _ _ _ _ _ _ hf hs hp u v r s).elim
  · exact (exclude_high mom href hs.1 hf he (bound_high _ _ _ _ _ _ hs.1 bound)).elim

end Sphere.M712Bridge.Fx
