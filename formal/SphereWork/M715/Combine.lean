import SphereWork.M715.Knots
import SphereWork.M715.Angular
import SphereWork.M715.Kinks
import SphereWork.M715.BasicBool

noncomputable section
namespace Sphere.M715

open scoped RealInnerProductSpace
open Sphere.Tasks Sphere.Numerics Sphere.SevenSlope

structure Shift where
  da : ℝ
  db : ℝ
  dm : ℝ
  dh : ℝ
  dk : ℝ
  dd : ℝ

def point (x : Params) :=
  oneFixed (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3)

def variation (x : Params) (v : Shift) :=
  velocity (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3)
    v.da v.db v.dm v.dh v.dk v.dd

def npCheck (direct other order alt : ℤ) : Bool :=
  decide (0 ≤ direct+other ∨ (0 ≤ order ∧ 0 ≤ alt))

theorem np_sound {q : Packet} {A B0 B1 : ℝ} {direct other order alt : ℤ}
    (ok : npCheck direct other order alt = true)
    (hd : decode direct ≤ A)
    (ho : decode other ≤ 4*q.nb*max 0 (-q.c))
    (hm : decode order ≤ min q.Y (min q.Yl q.Pm)-q.Np)
    (hc : 0 ≤ order → decode alt ≤
      B1-q.Np*B0+2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)+4*q.nb*max 0 q.c) :
    0 ≤ A+4*q.nb*max 0 (-q.c) ∨
      (q.Np ≤ q.Y ∧ q.Np ≤ q.Yl ∧ q.Np ≤ q.Pm ∧
        0 ≤ B1-q.Np*B0+2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)+4*q.nb*max 0 q.c) := by
  have nn (n : ℤ) (h : 0 ≤ n) : 0 ≤ decode n :=
    div_nonneg (Int.cast_nonneg h) (by change (0:ℝ) ≤ 68719476736; norm_num)
  simp only [npCheck,decide_eq_true_eq] at ok
  rcases ok with h|⟨h,k⟩
  · left
    have he := nn _ h
    rw [show decode (direct+other) = decode direct+decode other by simp [decode,add_div]] at he
    exact he.trans (add_le_add hd ho)
  · obtain ⟨hy,hp⟩ := le_min_iff.mp (sub_nonneg.mp ((nn _ h).trans hm))
    exact Or.inr ⟨hy,(le_min_iff.mp hp).1,(le_min_iff.mp hp).2,(nn _ k).trans (hc h)⟩

structure PacketAt (x : Params) (v : Shift) (p : Packet) : Prop where
  labels : ∃ σ : Equiv.Perm (Fin 12),
    (∀ i, p.g i = weights (point x) (variation x v) (σ i)) ∧
    (∀ i, p.t i = knots (point x) (σ i))
  bounds : ∃ B0 B1 A, p.Checks B0 B1 A

theorem ordinary_leaf (old : M404) {x : Params} {large : Bool} (hv : viable large x)
    {v : Shift} {p : Packet} (h : PacketAt x v p) : LeafDirection x := by
  intro hp
  obtain ⟨σ,hg,ht⟩ := h.labels
  obtain ⟨B0,B1,A,hc⟩ := h.bounds
  obtain ⟨mass,pos,br⟩ := p.packet_moments old hc
  have htangent : ∀ i, ⟪point x i,variation x v i⟫ = 0 := by
    apply tangentV
    all_goals
      cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv <;>
        obtain ⟨_,hfeas,_⟩ := hv <;>
        first | linarith only [hfeas.2.1] | linarith only [hfeas.2.2.1] | linarith only [hfeas.2.2.2.1]
  apply direction old _ (X := point x) (W := variation x v) _ hc.within mass pos br
  · intro τ hτ i
    have eh := hp.1.1.1 ((hτ i).symm.trans (mates (twins ..) i))
    rw [eh]
    exact mates (twinV ..) i
  · intro n
    rw [twelve (X := point x) (W := variation x v) (twins ..) (twinV ..) htangent]
    symm
    exact Fintype.sum_equiv σ _ _ fun i => by rw [hg,ht]

structure AngularTest (x : Params) : Prop where
  side : centerP (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) +
      spanP (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) ≤
      centerM (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) +
      spanM (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3)
  center : x 2*(2*x 5*(1-x 4))-x 0*x 4 ≤ 0
  gap : x 0-2*x 5*(x 1+1/4) > 0
  base : 0 ≤ x 0-x 0*x 1-(2*x 5*((1-x 4)*x 3))*((1-x 4)*x 3)+
      x 3*(x 2*(2*x 5*(1-x 4))-x 0*x 4)

structure Raw where
  g : Fin 12 → ℤ
  z : Fin 12 → ℤ
  l : Fin 12 → ℤ
  d : ℤ
  c : ℤ
  w : ℤ

structure Raw.Valid (r : Raw) : Prop where
  strictRow : strict r.d r.c = true
  split : r.w < 0
  right : kink true r.w r.c r.d (triples r.g r.z r.l) = true
  left : kink false r.w r.c r.d (triples r.g r.z r.l) = true
  rk : ∀ i, 0 < r.g i → r.w ≤ r.z i → kink true (r.z i) r.c r.d (triples r.g r.z r.l) = true
  lk : ∀ i, 0 < r.g i → r.l i ≤ r.w → kink false (r.l i) r.c r.d (triples r.g r.z r.l) = true

structure AngularBounds (x : Params) (v : Shift) (r : Raw) : Prop where
  mass : decode r.d ≤ ∑ i, weights (point x) (variation x v) i
  moment : decode r.c ≤ ∑ i, weights (point x) (variation x v) i * knots (point x) i
  hg : ∀ i, decode (r.g i) ≤ weights (point x) (variation x v) i
  hz : ∀ i, if 0 ≤ r.g i then decode (r.z i) ≤ knots (point x) i else knots (point x) i ≤ decode (r.z i)
  hl : ∀ i, if 0 ≤ r.g i then knots (point x) i ≤ decode (r.l i) else decode (r.l i) ≤ knots (point x) i

theorem pure_leaf (old : M404) {x : Params} {large : Bool} (hv : viable large x)
    {v : Shift} {r : Raw} (ok : r.Valid) (h : AngularBounds x v r) : LeafDirection x := by
  apply ready_leaf old hv
  exact ⟨v.da,v.db,v.dm,v.dh,v.dk,v.dd,
    kink_direction old ok.strictRow h.mass h.moment h.hg h.hz h.hl ok.split ok.right ok.left ok.rk ok.lk⟩

def covered (large : Bool) (s : Set Params) (code : Nat) : Prop :=
  ∀ x ∈ s, viable large x →
    (code = 1 ∧ x ∈ rootSet large ∧ AngularTest x) ∨
    (code = 2 ∧ ∃ v p, PacketAt x v p) ∨
    (10 ≤ code ∧ ∃ v r, Raw.Valid r ∧ AngularBounds x v r)

theorem finish (old : M404) (trees : Bool → Tree)
    (cert : ∀ large, certify (covered large) (rootSet large) (trees large)) : Sphere.Tasks.M715 := by
  apply assemble_viable _ cert
  intro large s code hc x hx hv
  rcases hc x hx hv with ⟨_,hr,h⟩|⟨_,v,p,h⟩|⟨_,v,r,ok,h⟩
  · exact from_angles old hv hr h.side h.center h.gap h.base
  · exact ordinary_leaf old hv h
  · exact pure_leaf old hv ok h

end Sphere.M715

