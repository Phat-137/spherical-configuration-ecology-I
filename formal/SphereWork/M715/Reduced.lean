import SphereWork.M715.FreezeI
noncomputable section
namespace Sphere.M715
open Sphere.Tasks

def checkAt (q : Packet) (w L : ℝ) : Prop :=
  ∃ x y p z,
    q.H*x ≤ (q.e-q.H*q.B)*max 0 (q.X-w)+(-q.e-q.H*q.B)*max 0 (q.Y-w) ∧
    q.H*y ≤ q.ya*max 0 (q.Yh-w)+q.yb*max 0 (q.Yl-w) ∧
    q.H*p ≤ q.pa*max 0 (q.Pp-w)+q.pb*max 0 (q.Pm-w) ∧
    z ≤ 2*q.Z1*max 0 (q.Z-w)+q.W1*max 0 (q.W-w) ∧
    L ≤ z+2*x+y+2*p

theorem checkAt.sound {q : Packet} {w L : ℝ} (h : checkAt q w L)
    (hh : 0 < q.H) : q.H*L ≤ q.base w := by
  obtain ⟨x,y,p,z,hx,hy,hp,hz,hL⟩ := h
  unfold Packet.base
  linarith only [hx,hy,hp,mul_le_mul_of_nonneg_left hz hh.le,mul_le_mul_of_nonneg_left hL hh.le]

theorem checked_packet {x : Params} {B L z dk e : ℝ} {sp sy : Bool}
    (ha : Admissible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hr : radii x) {t : NI} {direct other order alt : ℤ}
    (ok : t.check direct other order alt = true)
    (h : let q := packetFor x B (-x 3*L) z dk e sp sy
         let B0 := B0F (1-x 4) (x 5) z dk
         let B1 := B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e
         t.Has q B0 B1 ∧ q.Orders B0 B1 ∧
         (q.W1 ≠ 0 → checkAt q q.W 0) ∧ checkAt q q.Yh 0 ∧ checkAt q q.Pp 0 ∧
         checkAt q q.Z 0 ∧ checkAt q q.X 0 ∧ checkAt q q.Np (decode direct)) :
    let q := packetFor x B (-x 3*L) z dk e sp sy
    q.Checks (B0F (1-x 4) (x 5) z dk)
      (B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e) (decode direct) := by
  let q := packetFor x B (-x 3*L) z dk e sp sy
  obtain ⟨hp,ord,hw,hy,hp',hz,hx,hn⟩ := h
  have hh : 0 < q.H := ha.2.1
  obtain ⟨mass,moment⟩ := balance x B L z dk e sp sy ha.2.1 hr
  have base (w : ℝ) (h : checkAt q w 0) : 0 ≤ q.base w := by
    simpa only [mul_zero] using h.sound hh
  refine ⟨hh,ord.B,ord.signs,ord.D1,mass,moment,ord.nonneg,ord.strict,
    packetFor_within x B _ z dk e sp sy ha.2.1 ha.1.1,ord.least,ord.fixed hh,
    packetFor_gap x B _ z dk e sp sy ha.2.1,?_,?_,hn.sound hh,NI.sound hp le_rfl ok⟩
  · by_cases he : q.W1 = 0
    · exact Or.inl he
    exact Or.inr ⟨ord.third.resolve_left he,base _ (hw he)⟩
  · obtain ⟨a,b,c,d⟩ := ord.high
    intro w h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨a,base _ hy⟩
    · exact ⟨b,base _ hp'⟩
    · exact ⟨c,base _ hz⟩
    · exact ⟨d,base _ hx⟩

end Sphere.M715
