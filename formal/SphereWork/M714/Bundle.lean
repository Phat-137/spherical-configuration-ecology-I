import SphereWork.M714.Pair
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 2100000
structure Bundle where
  h : Q
  t : Fin 12 → Q
  g : Fin 12 → Q
  s : Fin 12 → Q
  X : Pair
  Y : Pair
  P : Pair
  N : Pair

structure Bundle.Has (b : Bundle) (H : ℝ) (z a : Fin 12 → ℝ) : Prop where
  he : b.h.Has H
  ht : ∀ i, (b.t i).Has (z i)
  hg : ∀ i, (b.g i).Has (a i)
  single : ∀ i, i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 7 → (b.s i).Has (a i/H)
  X : b.X.Has H (z 1) (z 2) (a 1) (a 2)
  Y : b.Y.Has H (z 4) (z 5) (a 4) (a 5)
  P : b.P.Has H (z 8) (z 9) (a 8) (a 9)
  N : b.N.Has H (z 10) (z 11) (a 10) (a 11)

def Bundle.flip (b : Bundle) : Bundle :=
  ⟨b.h,fun i => (b.t i).neg,b.g,b.s,b.X.flip,b.Y.flip,b.P.flip,b.N.flip⟩

variable {b : Bundle} {H : ℝ} {z a : Fin 12 → ℝ}
theorem Bundle.Has.flip (d : b.Has H z a) : b.flip.Has H (-z) a :=
  ⟨d.he,fun i => (d.ht i).neg,d.hg,d.single,d.X.flip,d.Y.flip,d.P.flip,d.N.flip⟩

def Bundle.lower (b : Bundle) (i j : Fin 12) : ℤ :=
  if i=j then 0 else ((b.s j).mul ((b.t j).sub (b.t i)).pos).lo

def Bundle.duo (b : Bundle) (p : Pair) (i j k : Fin 12) :=
  pairLower p b.h (b.t j) (b.t k) (b.g j) (b.g k) (b.t i) (i==j) (i==k)

def Bundle.valid (b : Bundle) (p : Pair) (i j k : Fin 12) :=
  pairLegal p b.h (b.t j) (b.t k) (b.t i) (i==j) (i==k)

def Bundle.all (b : Bundle) (i : Fin 12) :=
  b.valid b.X i 1 2 && b.valid b.Y i 4 5 && b.valid b.P i 8 9 && b.valid b.N i 10 11

def Bundle.cost (b : Bundle) (i : Fin 12) :=
  b.lower i 0 + b.lower i 3 + b.lower i 6 + b.lower i 7 +
  b.duo b.X i 1 2 + b.duo b.Y i 4 5 + b.duo b.P i 8 9 + b.duo b.N i 10 11

theorem Bundle.Has.cost (d : b.Has H z a) (hp : 0 < H) (i : Fin 12) (ok : b.all i = true) :
    H*M715.decode (b.cost i) ≤ truncPower a z 1 (z i) := by
  have single (j : Fin 12) (hj : j = 0 ∨ j = 3 ∨ j = 6 ∨ j = 7) :
      H*M715.decode (b.lower i j) ≤ a j*max 0 (z j-z i) := by
    unfold Bundle.lower
    split
    next e => subst j; simp [M715.decode]
    next =>
      have h := lower_decode ((d.single j hj).mul ((d.ht j).sub (d.ht i)).pos) le_rfl
      apply (mul_le_mul_of_nonneg_left h hp.le).trans
      rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  have duo (p : Pair) (j k : Fin 12) (hh : p.Has H (z j) (z k) (a j) (a k))
      (test : b.valid p i j k = true) :
      H*M715.decode (b.duo p i j k) ≤ twin (z j) (z k) (a j) (a k) (z i) :=
    pairLower_ok hh d.he hp (d.ht j) (d.ht k) (d.hg j) (d.hg k) (d.ht i)
      (fun h => congrArg z (eq_of_beq h).symm) (fun h => congrArg z (eq_of_beq h).symm) test
  simp only [Bundle.all,Bool.and_eq_true] at ok
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (single 0 (by decide)) (single 3 (by decide))) (single 6 (by decide))) (single 7 (by decide)))
    (duo _ 1 2 d.X ok.1.1.1)) (duo _ 4 5 d.Y ok.1.1.2)) (duo _ 8 9 d.P ok.1.2)) (duo _ 10 11 d.N ok.2)
  have add (n m : Int) : H*M715.decode (n+m) = H*M715.decode n + H*M715.decode m := by
    simp only [M715.decode,Int.cast_add,add_div,mul_add]
  simp only [Bundle.cost,add]
  apply h.trans
  simp [truncPower,twin,Fin.sum_univ_succ]
  exact le_of_eq (by ring)

end Sphere.M714Work.Moving
