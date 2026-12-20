import SphereWork.M733.ArchiveCuts
import SphereWork.M733.KeepCell
namespace Sphere.M733Proof.Mid.Archive
open Sphere.Numerics
structure FrameBox where
  bl : ℤ
  bh : ℤ
  ml : ℤ
  mh : ℤ
  low : Fin 8 → ℤ
namespace FrameBox
variable (f : FrameBox)
def sign (i : Fin 8) : ℤ := if i.val < 4 then 1 else -1
def up (l u x : ℤ) := (if 0 ≤ x then u else l)*x
def rhs (i : Fin 8) (e : ℤ) (v : Grid) :=
  let s := sign i * e
  if i.val%4 = 3 then up f.bl f.bh (s*v 2)+up f.ml f.mh (s*v 1)
  else 4294967296*(s*v ⟨i.val%4%3,by omega⟩)
def entry (i j : Fin 8) (e u : ℤ) (a b c : Grid) :=
  [f.low i,u,f.rhs i e a,if u=0 then 0 else f.rhs j e a,
     f.rhs i e b,if u=0 then 0 else f.rhs j e b,
     f.rhs i e c,if u=0 then 0 else f.rhs j e c]
def line (code : ℕ) (e : ℤ) (a b c : Grid) :=
  let i : Fin 8 := ⟨code/9%8,by omega⟩
  let j : Fin 8 := ⟨code%9%8,by omega⟩
  f.entry i j e (if code%9=8 then 0 else f.low j) a b c
def exactLine (l : Ledger) (k : ℕ) (e : ℤ) (a b c : Grid) :=
  if hk : k < l.rows.size then decide (l.rows[k]=f.line (l.codes[k]?.getD 0) e a b c) else false
def reject (l : Ledger) : CutOK := fun ip im a b c =>
  f.exactLine l ip 1 a b c && f.exactLine l im (-1) a b c
structure Valid (p : Pose) (e : ℤ) : Prop where
  bl : (f.bl:ℝ) ≤ 4294967296*p.b
  bh : 4294967296*p.b ≤ (f.bh:ℝ)
  ml : (f.ml:ℝ) ≤ 4294967296*p.m
  mh : 4294967296*p.m ≤ (f.mh:ℝ)
  lb : ∀ i, (f.low i:ℝ) ≤ 4294967296*((sign i*e:ℤ):ℝ)*
    (![p.h,p.k,p.d,p.b*p.d+p.m*p.k] (⟨i.val%4,by omega⟩:Fin 4))
variable {f} {p : Pose} {e : ℤ}
def Valid.face (h : f.Valid p e) (i : Fin 8) : Face p.b p.m :=
  if i.val%4 = 3 then .mixed (sign i*e) ⟨_,_,h.bl,h.bh⟩ ⟨_,_,h.ml,h.mh⟩
  else .axis ⟨i.val%4%3,by omega⟩ (sign i*e)
lemma Valid.lower (h : f.Valid p e) (i : Fin 8) :
    (f.low i:ℝ) ≤ 4294967296*(h.face i).eval ![p.h,p.k,p.d] := by
  have g := h.lb i
  rw [mul_assoc] at g
  fin_cases i <;> exact g
lemma Valid.upper (h : f.Valid p e) (i : Fin 8) (v : Grid) :
    (h.face i).rhs v = f.rhs i e v := by
  fin_cases i <;> rfl
theorem Valid.drop {l : Ledger} (h : f.Valid p e) (old : l.Good)
    {k : ℕ} {a b c : Grid} {P : Prop} (ok : f.exactLine l k e a b c = true) :
    Sector ![p.h,p.k,p.d] (vertex a) (vertex b) (vertex c) P := by
  unfold exactLine at ok
  split at ok
  · rename_i hk
    have w := old k hk
    rw [of_decide_eq_true ok] at w
    unfold line at w
    dsimp only at w
    generalize (l.codes[k]?.getD 0) = n at w
    let i : Fin 8 := ⟨n/9%8,by omega⟩
    let j : Fin 8 := ⟨n%9%8,by omega⟩
    refine rejected (a:=a) (c:=b) (d:=c) (P:=P) (h.face i) (h.face j) (u:=if n%9=8 then 0 else f.low j) (h.lower i) ?_ ?_
    · intro hn
      split at hn
      · exact (hn rfl).elim
      · rename_i hne; rw [if_neg hne]; exact h.lower j
    · simp only [h.upper]
      exact w
  · contradiction
end FrameBox
end Sphere.M733Proof.Mid.Archive
