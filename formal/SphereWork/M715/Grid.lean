import SphereWork.M715.Join
namespace Sphere.M715
open Sphere.Tasks

def NodeOK (b : Bool) (p : Box36) : Prop :=
  ∀ x ∈ rootSet b, holds p x → viable b x → LeafDirection x

theorem oldLeaf {p : Box36} {b : Bool}
    (f : ∀ {x : Params}, (∀ i, ((p i).lo:ℝ) ≤ 68719476736*x i ∧ 68719476736*x i ≤ ((p i).hi:ℝ)) →
        ¬ viable b x) : NodeOK b p := by
  intro x _ hp hv
  exact (f (by intro i; rw [mul_comm]; exact hp i) hv).elim

def splitOK (p u d : Box36) (i : Fin 6) (m : ℤ) : Bool :=
  decide (∀ j, u j = (if i = j then ⟨m,(p j).hi⟩ else p j) ∧
    d j = (if i = j then ⟨(p j).lo,m⟩ else p j))

theorem joinNode {p u d : Box36} {b : Bool} (i : Fin 6) (m : ℤ)
    (hu : NodeOK b u) (hd : NodeOK b d) (ok : splitOK p u d i m = true) : NodeOK b p := by
  simp only [splitOK,decide_eq_true_eq] at ok
  intro x hr hp hv
  rcases le_total (m:ℝ) (x i*68719476736) with h|h
  · apply hu x hr _ hv
    intro j
    rw [(ok j).1]
    split
    · subst j; exact ⟨h,(hp i).2⟩
    exact hp j
  · apply hd x hr _ hv
    intro j
    rw [(ok j).2]
    split
    · subst j; exact ⟨(hp i).1,h⟩
    exact hp j

def rootBox (large : Bool) : Box36 :=
  let a := fun l h => R.mk (l*R.S/1000) ((h*R.S+999)/1000)
  if large then ![a 700 870,a 70 300,a 620 800,a 0 240,a 0 1000,a 0 1000]
  else ![a 620 807,a 0 300,a 550 807,a 0 400,a 0 1000,a 0 1000]

set_option maxHeartbeats 1500000 in
theorem root_holds {large : Bool} {x : Params} (hr : x ∈ rootSet large) :
    holds (rootBox large) x := by
  obtain ⟨ha,hb,hc⟩ := hr
  cases large <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hc <;>
    obtain ⟨e,f,g,h⟩ := hc <;>
    simp only [Set.mem_Icc] at ha hb e f g h <;>
    intro i <;> fin_cases i <;> norm_num [rootBox,R.S,R.Has] <;> constructor <;> linarith

theorem root_complete (hs : NodeOK false (rootBox false)) (hl : NodeOK true (rootBox true)) : M715 := by
  have ok (l : Bool) : RootGoal l := by
    intro a b m H R w root hr hH hR hR' hw hm
    have hp : Admissible a b m H R w := ⟨hr,hH,hR,hR',hw,hm⟩
    obtain ⟨j,r,v⟩ := choose_domain root.2.1.1 hp
    have cert : NodeOK j (rootBox j) := by cases j; exact hs; exact hl
    exact wins_of_direction hr.1 (cert ![a,b,m,H,R,w] r (root_holds r) v hp)
  exact assemble (ok false) (ok true)

theorem pure_node (old : M404) {large : Bool} {p : Box36} (α β μ : ℤ) (r : Raw)
    (valid : r.Valid) (ok : mixedOK (tighten p large) large α β μ r = true) :
    NodeOK large p :=
  fun _ hr hp hv => pure_leaf old hv valid (mixedOK_sound (tighten_ok hp hv hr) hv ok)

end Sphere.M715
