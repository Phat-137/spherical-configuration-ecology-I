import SphereWork.M715.AtData
namespace Sphere.M715

def isZeroI (t : R) : Prop := t.lo = 0 ∧ t.hi = 0
instance (t : R) : Decidable (isZeroI t) := by unfold isZeroI; infer_instance

theorem isZeroI_sound {t : R} {x : ℝ} (h : t.Has x) (e : isZeroI t) : x = 0 :=
  le_antisymm (h.npos e.2.le) (h.nonneg e.1.ge)

structure OrderI where
  n : NI
  e : R
  X : R
  Yh : R
  Pp : R
  Z : R
  W : R
  W1 : R
  yb : R
  pb : R
  diagonal : Bool

structure OrderI.Has (t : OrderI) (q : Packet) (B0 B1 : ℝ) : Prop where
  n : t.n.Has q B0 B1
  e : t.e.Has q.e
  X : t.X.Has q.X
  Yh : t.Yh.Has q.Yh
  Pp : t.Pp.Has q.Pp
  Z : t.Z.Has q.Z
  W : t.W.Has q.W
  W1 : t.W1.Has q.W1
  yb : t.yb.Has q.yb
  pb : t.pb.Has q.pb
  factor : t.diagonal = true → 0 < B1

def OrderI.test (t : OrderI) : Bool :=
  let n := t.n
  let l := max n.Np.hi n.Nm.hi
  decide (0 ≤ n.B.lo ∧ 0 ≤ t.e.lo ∧ t.yb.hi ≤ 0 ∧ t.pb.hi ≤ 0 ∧ n.nb.hi ≤ 0 ∧
   0 ≤ n.D1.lo ∧ 0 ≤ n.B0.lo ∧ (if t.diagonal then n.D.hi ≤ 0 else 0 < (n.B1.sub (n.D.mul n.B0)).lo) ∧
   n.D.hi ≤ n.Np.lo ∧ n.D.hi ≤ n.Nm.lo ∧ n.D.hi ≤ n.Yl.lo ∧ n.D.hi ≤ n.Pm.lo ∧ n.D.hi ≤ n.Y.lo ∧
   l ≤ t.Yh.lo ∧ l ≤ t.Pp.lo ∧ l ≤ t.Z.lo ∧ l ≤ t.X.lo ∧
   (isZeroI n.B ∨ (0 ≤ n.B1.lo ∧ 0 ≤ n.a.lo ∧ n.D.hi ≤ n.a.neg.lo ∧ n.a.neg.hi ≤ n.Np.lo ∧
    n.a.neg.hi ≤ n.Nm.lo ∧ n.a.neg.hi ≤ n.Yl.lo ∧ n.a.neg.hi ≤ n.Pm.lo ∧ n.a.neg.hi ≤ n.Y.lo)) ∧
   (isZeroI t.W1 ∨ l ≤ t.W.lo))

theorem OrderI.sound {t : OrderI} {q : Packet} {B0 B1 : ℝ} (h : t.Has q B0 B1)
    (ok : t.test = true) : q.Orders B0 B1 := by
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,r,s,u,v⟩ := ok
  have least {z : R} {w : ℝ} (hz : z.Has w) (hw : max t.n.Np.hi t.n.Nm.hi ≤ z.lo) :
      max q.Np q.Nm ≤ w := by
    obtain ⟨u,v⟩ := max_le_iff.mp hw
    exact max_le (h.n.Np.le hz u) (h.n.Nm.le hz v)
  have strict : 0 < B1 - q.D*B0 := by
    split at i
    · rename_i hd
      exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (h.n.D.npos i)
        (h.n.h0.nonneg g)).trans_lt (h.factor hd))
    · exact (h.n.h1.sub (h.n.D.mul h.n.h0)).strict i
  refine ⟨h.n.B.nonneg a,⟨h.e.nonneg b,h.yb.npos c,h.pb.npos d,h.n.nb.npos e⟩,
    h.n.D1.nonneg f,h.n.h0.nonneg g,strict,
    ⟨h.n.D.le h.n.Np j,h.n.D.le h.n.Nm k,h.n.D.le h.n.Yl l,h.n.D.le h.n.Pm m,h.n.D.le h.n.Y n⟩,
    ⟨least h.Yh o,least h.Pp p,least h.Z r,least h.X s⟩,?_,v.imp (isZeroI_sound h.W1) (least h.W)⟩
  rcases u with e|⟨u1,u2,u3,u4,u5,u6,u7,u8⟩
  · exact Or.inl (isZeroI_sound h.n.B e)
  exact Or.inr ⟨h.n.h1.nonneg u1,h.n.a.nonneg u2,h.n.D.le h.n.a.neg u3,
    h.n.a.neg.le h.n.Np u4,h.n.a.neg.le h.n.Nm u5,h.n.a.neg.le h.n.Yl u6,
    h.n.a.neg.le h.n.Pm u7,h.n.a.neg.le h.n.Y u8⟩

end Sphere.M715
