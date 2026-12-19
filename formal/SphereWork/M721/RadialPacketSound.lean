import SphereWork.M721.TableSourcesSound
import SphereWork.M721.ForceRealTerms

/-! The three real coefficients multiplying the common compensation.
The guards record the exact successful divisions used by packetMatrix;
no sign or positive-denominator claim is lost when extracting a packet. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce

structure ForceGeomIn (O : Prepared) (T : ForceTerms) : Prop where
  a : O.S.a.encloses T.a
  b : O.S.b.encloses T.b
  u : O.S.u.encloses T.u
  v : O.S.v.encloses T.v
  ra : O.A.encloses T.A
  rb : O.B.encloses T.B
  ru : O.U.encloses T.U
  rv : O.V.encloses T.V
  sx : O.sx.encloses T.sx
  sy : O.sy.encloses T.sy
  sz : O.sz.encloses T.sz
  cx : O.cx.encloses T.cx
  cy : O.cy.encloses T.cy
  cz : O.cz.encloses T.cz

lemma actual_geometry_in {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (n : ℕ) :
    ForceGeomIn O (actualForceTerms n a b u v x y z) :=
  ⟨h.ha,h.hb,h.hu,h.hv,h.hA,h.hB,h.hU,h.hV,
    h.hSx,h.hSy,h.hSz,h.hCx,h.hCy,h.hCz⟩

structure ForcePacketIn (Q : Packet) (T : ForceTerms) : Prop where
  S : ∀ i, (Q.S i).encloses (T.S i)
  C : ∀ i, (Q.C i).encloses (T.C i)
  J : ∀ i, (Q.J i).encloses (T.J i)
  h : Q.h.encloses (2*(T.C 0*T.sx+T.C 1*T.sy)/T.a)
  l2 : Q.l2.encloses T.lat2
  l3 : Q.l3.encloses T.lat3

lemma c2_sound : (2 : I).encloses 2 := Dyadic.exact_sound 2

def angularTicks (O : Prepared) (Q : Packet) : I :=
  Q.h+O.S.b*O.sz*(Q.S 6+Q.S 7)

lemma angular_ticks_sound {O : Prepared} {Q : Packet} {T : ForceTerms}
    (ho : ForceGeomIn O T) (hq : ForcePacketIn Q T) :
    (angularTicks O Q).encloses T.angularH :=
  Dyadic.add_sound hq.h (Dyadic.mul_sound (Dyadic.mul_sound ho.b ho.sz)
    (Dyadic.add_sound (hq.S 6) (hq.S 7)))

theorem packet_radialP_sound {O : Prepared} {Q : Packet} {T : ForceTerms} {u₁ DP : I}
    (ho : ForceGeomIn O T) (hq : ForcePacketIn Q T)
    (hu : posDiv (O.S.u*O.V) O.U=some u₁)
    (hP : posDiv (2*O.S.u*Q.S 8+2*O.S.a*Q.J 0-2*O.S.b*Q.J 2+
      (-O.S.v+u₁)*Q.J 5+angularTicks O Q*O.sx) O.cx=some DP) :
    DP.encloses T.radialP := by
  have hur := posDiv_sound hu (Dyadic.mul_sound ho.u ho.rv) ho.ru
  exact posDiv_sound hP (Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound
    (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.u) (hq.S 8))
      (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.a) (hq.J 0)))
    (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.b) (hq.J 2)))
    (Dyadic.mul_sound (Dyadic.add_sound (Dyadic.neg_sound ho.v) hur) (hq.J 5)))
    (Dyadic.mul_sound (angular_ticks_sound ho hq) ho.sx)) ho.cx

theorem packet_radialN_sound {O : Prepared} {Q : Packet} {T : ForceTerms} {v₁ DN : I}
    (ho : ForceGeomIn O T) (hq : ForcePacketIn Q T)
    (hv : posDiv (O.S.v*O.U) O.V=some v₁)
    (hN : posDiv (2*O.S.v*Q.S 9-2*O.S.a*Q.J 1+2*O.S.b*Q.J 3+
      (-O.S.u+v₁)*Q.J 5-angularTicks O Q*O.sy) O.cy=some DN) :
    DN.encloses T.radialN := by
  have hvr := posDiv_sound hv (Dyadic.mul_sound ho.v ho.ru) ho.rv
  exact posDiv_sound hN (Dyadic.sub_sound (Dyadic.add_sound (Dyadic.add_sound
    (Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.v) (hq.S 9))
      (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.a) (hq.J 1)))
    (Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.b) (hq.J 3)))
    (Dyadic.mul_sound (Dyadic.add_sound (Dyadic.neg_sound ho.u) hvr) (hq.J 5)))
    (Dyadic.mul_sound (angular_ticks_sound ho hq) ho.sy)) ho.cy

theorem packet_radialB_sound {O : Prepared} {Q : Packet} {T : ForceTerms} {ab : I}
    (ho : ForceGeomIn O T) (hq : ForcePacketIn Q T)
    (hab : posDiv O.A O.B=some ab) :
    (2*O.S.b*(Q.S 10+Q.l2+Q.l3)+2*O.S.v*Q.J 3-2*O.S.u*Q.J 2-
      O.S.a*O.cz*(Q.S 6+Q.S 7)-O.S.b*ab*(Q.S 6-Q.S 7)-angularTicks O Q*O.sz).encloses
      T.radialB := by
  have hRatio := posDiv_sound hab ho.ra ho.rb
  have h1 := Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.b)
    (Dyadic.add_sound (Dyadic.add_sound (hq.S 10) hq.l2) hq.l3)
  have h2 := Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.v) (hq.J 3)
  have h3 := Dyadic.mul_sound (Dyadic.mul_sound c2_sound ho.u) (hq.J 2)
  have h4 := Dyadic.mul_sound (Dyadic.mul_sound ho.a ho.cz) (Dyadic.add_sound (hq.S 6) (hq.S 7))
  have h5 := Dyadic.mul_sound (Dyadic.mul_sound ho.b hRatio) (Dyadic.sub_sound (hq.S 6) (hq.S 7))
  exact Dyadic.sub_sound (Dyadic.sub_sound (Dyadic.sub_sound
    (Dyadic.sub_sound (Dyadic.add_sound h1 h2) h3) h4) h5)
    (Dyadic.mul_sound (angular_ticks_sound ho hq) ho.sz)

end Sphere.Proofs.M721Work.TickForce
