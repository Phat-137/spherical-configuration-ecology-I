import SphereWork.M712.Fixed
import SphereWork.M712.Leaves

namespace Sphere.M712Bridge.Fx
open Sphere.Tasks
open scoped RealInnerProductSpace
def le (x : R) (i : ℤ) := decide (1000*x.2 ≤ i*S)
def ge (x : R) (i : ℤ) := decide (i*S ≤ 1000*x.1)
def near (x : R) (i : ℤ) := le x i && ge x (-i)

variable {a : R} {x : ℝ}
theorem Fits.le (hx : Fits a x) {i : ℤ} (h : Fx.le a i = true) : x ≤ (i:ℝ)/1000 := by
  have hi : (1000:ℝ)*a.2 ≤ (i:ℝ)*unit := by
    have h' : 1000*a.2 ≤ i*S := of_decide_eq_true h
    unfold unit; exact_mod_cast h'
  have hu := hx.2
  unfold unit at hi hu
  linarith
theorem Fits.ge (hx : Fits a x) {i : ℤ} (h : Fx.ge a i = true) : (i:ℝ)/1000 ≤ x := by
  have hi : (i:ℝ)*unit ≤ (1000:ℝ)*a.1 := by
    have h' : i*S ≤ 1000*a.1 := of_decide_eq_true h
    unfold unit; exact_mod_cast h'
  have hu := hx.1
  unfold unit at hi hu
  linarith
theorem Fits.near (hx : Fits a x) {i : ℤ} (h : Fx.near a i = true) : |x| ≤ (i:ℝ)/1000 := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have hn := hx.ge hr
  rw [Int.cast_neg,neg_div] at hn
  exact abs_le.mpr ⟨hn,hx.le hl⟩
theorem Fits.lt {b : R} {y : ℝ} (ha : Fits a x) (hb : Fits b y) (h : a.2 < b.1) : x < y :=
  lt_of_mul_lt_mul_left (ha.2.trans_lt ((show (a.2:ℝ) < b.1 by exact_mod_cast h).trans_le hb.1)) pos.le
theorem Fits.cmp {b : R} {y : ℝ} (ha : Fits a x) (hb : Fits b y) (h : a.2 ≤ b.1) : x ≤ y :=
  le_of_mul_le_mul_left (ha.2.trans ((show (a.2:ℝ) ≤ b.1 by exact_mod_cast h).trans hb.1)) pos
theorem Fits.positive (ha : Fits a x) (h : 0 < a.1) : 0 < x :=
  pos_of_mul_pos_right ((show (0:ℝ)<a.1 by exact_mod_cast h).trans_le ha.1) pos.le
theorem Fits.negative (ha : Fits a x) (h : a.2 < 0) : x < 0 :=
  lt_of_mul_lt_mul_left (by rw [mul_zero]; exact ha.2.trans_lt (by exact_mod_cast h)) pos.le

structure Row where
  A : R
  B : R
  M : R
  H : R
  K : R
  D : R
  T : Fin 12 → R

structure Valid (r : Row) (a b m h k d : ℝ) : Prop where
  ha : Fits r.A a
  hb : Fits r.B b
  hm : Fits r.M m
  hh : Fits r.H h
  hk : Fits r.K k
  hd : Fits r.D d
  ht : ∀ i, Fits (r.T i) (edges (oneFixed a b m h k d) i)

def tag3 (r : Row) :=
  decide (∀ i, le (r.T i) 300 = true) && ge r.A 620 && ge r.B 0 && ge r.M 550 &&
    le r.H 260 && near r.K 200 && near r.D 200

def tag4 (r : Row) :=
  le (r.T 3) 520 && decide (∀ i, i ≠ 3 → le (r.T i) 420 = true) &&
    ge r.A 700 && le r.A 870 && ge r.B 70 && le r.B 280 && ge r.M 620 && le r.M 800 &&
    le r.H 160 && near r.K 120 && near r.D 120

def tag5 (r : Row) := decide (
    ((r.T 0).2 ≤ (r.T 2).1 ∧ (r.T 1).2 ≤ (r.T 2).1 ∧ (sub r.H (add r.K r.K)).2 < 0) ∨
    ((r.T 2).2 < (r.T 1).1 ∧ r.K.2 < 0) ∨
    (0 < r.D.1 ∧ (add r.K r.K).2 < r.H.1 ∧ (mul r.K (add r.A r.B)).2 < (mul r.M r.D).1 ∧
      (r.T 0).2 ≤ (r.T 2).1) ∨
    ((mul r.A r.K).2 < (mul r.H r.B).1 ∧ 0 < (add (mul r.A r.M) (mul r.H r.D)).1 ∧
      (r.T 7).2 < (r.T 6).1 ∧ (r.T 10).2 < (r.T 9).1))

variable {r : Row} {a b m h k d : ℝ} {box : Box}

theorem leaf3 (v : Valid r a b m h k d) (ok : tag3 r = true) : Leaf a b m h k d box := by
  simp only [tag3,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨e,u⟩,w⟩,l⟩,s⟩,t⟩,z⟩ := ok
  right; left
  refine ⟨fun i => ?_,?_,?_,?_,?_,?_,?_⟩
  · convert (v.ht i).le (e i) using 1; norm_num
  · convert v.ha.ge u using 1; norm_num
  · convert v.hb.ge w using 1; norm_num
  · convert v.hm.ge l using 1; norm_num
  · convert v.hh.le s using 1; norm_num
  · convert v.hk.near t using 1; norm_num
  · convert v.hd.near z using 1; norm_num

theorem leaf4 (v : Valid r a b m h k d) (ok : tag4 r = true) : Leaf a b m h k d box := by
  simp only [tag4,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,e⟩,u⟩,u'⟩,w⟩,w'⟩,l⟩,l'⟩,s⟩,t⟩,z⟩ := ok
  right; right; left
  refine ⟨?_,fun i hi => ?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · convert (v.ht 3).le f using 1; norm_num
  · convert (v.ht i).le (e i hi) using 1; norm_num
  · convert v.ha.ge u using 1; norm_num
  · convert v.ha.le u' using 1; norm_num
  · convert v.hb.ge w using 1; norm_num
  · convert v.hb.le w' using 1; norm_num
  · convert v.hm.ge l using 1; norm_num
  · convert v.hm.le l' using 1; norm_num
  · convert v.hh.le s using 1; norm_num
  · convert v.hk.near t using 1; norm_num
  · convert v.hd.near z using 1; norm_num

theorem leaf5 (v : Valid r a b m h k d) (ok : tag5 r = true) : Leaf a b m h k d box := by
  have g : Fits (r.T 0) (-a) := by
    have h0 := v.ht 0
    have ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
      rw [PiLp.inner_apply,Fin.sum_univ_three]
      simp [RCLike.inner_apply,conj_trivial,mul_comm]
    simpa [edges,oneFixed,pairPoint,ip,xyz] using h0
  have g1 := v.ht 1
  have g2 := v.ht 2
  have ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [RCLike.inner_apply,conj_trivial,mul_comm]
  simp [edges,oneFixed,pairPoint,ip,xyz] at g1 g2
  right; right; right
  unfold tag5 at ok
  rcases of_decide_eq_true ok with ⟨p,q,t⟩|⟨p,q⟩|⟨p,q,t,u⟩|⟨p,q,t,u⟩
  · exact Or.inl (Or.inl ⟨g.cmp g2 p,g1.cmp g2 q,by linarith [(v.hh.sub (v.hk.add v.hk)).negative t]⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨g2.lt g1 p,v.hk.negative q⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨v.hd.positive p,by linarith [(v.hk.add v.hk).lt v.hh q],
      (v.hk.mul (v.ha.add v.hb)).lt (v.hm.mul v.hd) t,g.cmp g2 u⟩))
  · exact Or.inr (Or.inl ⟨sub_pos.mpr ((v.ha.mul v.hk).lt (v.hh.mul v.hb) p),
      ((v.ha.mul v.hm).add (v.hh.mul v.hd)).positive q,(v.ht 7).lt (v.ht 6) t,
      (v.ht 10).lt (v.ht 9) u⟩)

end Sphere.M712Bridge.Fx

