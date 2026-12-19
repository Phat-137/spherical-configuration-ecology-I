import SphereWork.M715.Reduced
namespace Sphere.M715

structure PairData where
  p : R
  c : R
  i : R
  j : R

structure PairData.Has (t : PairData) (H U V A B : ℝ) : Prop where
  rep : ∃ p c i j, t.p.Has p ∧ t.c.Has c ∧ t.i.Has i ∧ t.j.Has j ∧
    U = p+H*c ∧ V = p-H*c ∧ A = H*i+j ∧ B = H*i-j

def PairData.test (t : PairData) (H w : R) (n : ℤ) :=
  pairOK t.p t.c t.i t.j H w n

theorem PairData.Has.lower {t : PairData} {h w : R} {H U V A B W : ℝ} {n : ℤ}
    (ht : t.Has H U V A B) (hh : h.Has H) (hw : w.Has W) (hH : 0 < H)
    (ok : t.test h w n = true) :
    H*decode n ≤ A*max 0 (U-W)+B*max 0 (V-W) := by
  obtain ⟨p,c,i,j,hp,hc,hi,hj,rfl,rfl,rfl,rfl⟩ := ht.rep
  exact pairOK_sound hp hc hi hj hh hw hH ok

structure AtData where
  H : R
  X : PairData
  Y : PairData
  P : PairData
  Z : R
  Z1 : R
  W : R
  W1 : R

structure AtData.Has (t : AtData) (q : Packet) : Prop where
  H : t.H.Has q.H
  X : t.X.Has q.H q.X q.Y (q.e-q.H*q.B) (-q.e-q.H*q.B)
  Y : t.Y.Has q.H q.Yh q.Yl q.ya q.yb
  P : t.P.Has q.H q.Pp q.Pm q.pa q.pb
  Z : t.Z.Has q.Z
  Z1 : t.Z1.Has q.Z1
  W : t.W.Has q.W
  W1 : t.W1.Has q.W1

def AtData.residue (t : AtData) (w : R) :=
  ((R.two.mul t.Z1).mul (t.Z.sub w).pos).add (t.W1.mul (t.W.sub w).pos)

def AtData.test (t : AtData) (w : R) (x y p n : ℤ) :=
  t.X.test t.H w x && t.Y.test t.H w y && t.P.test t.H w p &&
   decide (n ≤ (t.residue w).lo + 2*x+y+2*p)

theorem AtData.sound {t : AtData} {q : Packet} {w : R} {W : ℝ} {x y p n : ℤ}
    (ht : t.Has q) (hw : w.Has W) (hH : 0 < q.H) (ok : t.test w x y p n = true) :
    checkAt q W (decode n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,hp⟩,hs⟩ := ok
  have h := ((R.two_ok.mul ht.Z1).mul (ht.Z.sub hw).pos).add (ht.W1.mul (ht.W.sub hw).pos)
  refine ⟨_,_,_,decode (t.residue w).lo,ht.X.lower ht.H hw hH hx,
    ht.Y.lower ht.H hw hH hy,ht.P.lower ht.H hw hH hp,lower_decode h le_rfl,?_⟩
  have e : (n : ℝ) ≤ ((t.residue w).lo:ℝ)+2*x+y+2*p := by exact_mod_cast hs
  change (n:ℝ)/68719476736 ≤ ((t.residue w).lo:ℝ)/68719476736 + 2*((x:ℝ)/68719476736)+(y:ℝ)/68719476736+2*((p:ℝ)/68719476736)
  linarith only [e]

end Sphere.M715
