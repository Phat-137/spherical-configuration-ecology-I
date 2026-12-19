import SphereWork.M733.Input
namespace Sphere.M733Proof.Mid
open Sphere.Tasks
structure Narrow (p : Pose) : Prop where
  cap : MaxLe p.cloud 0.370
  c : |p.b-p.c| < 0.08
  a : |p.b-p.a| < 0.08
  d : |p.d| < 0.03

def Target (p : Pose) := Narrow p → Goal p
theorem finish (one : Covers first Target) (two : Covers second Target) :
    M202 → M401 → M201 → M733 := by
  apply assemble
  intro c a b m h k d hc hn hx hm hne
  have hle : MaxLe (twoFixed c a b m h k d) 0.370 := fun i j hij => (hn.1 i j hij).le
  obtain ⟨p,hp,hh,hk,hd⟩ := realize hc hm hle
  rw [← hp] at hc hx ⊢
  rw [← hh,← hk,← hd] at hne
  have ph : 0 ≤ p.h := hh.symm ▸ hn.2.2.2.1
  have pc : p.c = c := congrArg (fun X : Points 8 => X 0 0) hp
  have pa : p.a = a := congrArg (fun X : Points 8 => X 2 0) hp
  have pb : p.b = b := by
    have e : -p.b+p.d = -b+d := congrArg (fun X : Points 8 => X 4 0) hp
    linarith only [e,hd]
  have narrow : Narrow p := by
    constructor
    · rw [hp]; exact hle
    · rw [pb,pc]; exact hn.2.2.2.2.2.2.2.1
    · rw [pb,pa]; exact hn.2.2.2.2.2.2.2.2.1
    · rw [hd]; exact hn.2.2.2.2.2.1
  have cert : Target p := (roots p).elim (one p 1 (.inl rfl)) (two p 1 (.inl rfl))
  obtain ⟨B,C,M,N,ht⟩ := sectors_sound ph hne (cert narrow hc ph hx)
  exact ht.ascent hc
#print axioms finish
end Sphere.M733Proof.Mid
