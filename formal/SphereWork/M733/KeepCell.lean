import SphereWork.M733.Clipping
import SphereWork.M733.ArchiveRoute
namespace Sphere.M733Proof.Mid.Archive
def Table.Has (tab : Table) (q : QForm) := ∃ n, n < tab.n ∧ tab.matches n q = true
def Table.System (tab : Table) (a : Input) (u : Plan) : Prop :=
  ∀ x z, (∀ q, tab.Has q → Input.Positive q x z) → a.Checks u x z
def extend (x : Coord) (i : ℕ) := if h : 1 ≤ i ∧ i ≤ 7 then x ⟨i-1,by omega⟩ else 0
lemma extend_ok {x : Coord} (hx : ∀ i, |x i| ≤ 1) : ∀ i, |extend x i| ≤ 1 := by
  intro i
  unfold extend
  split
  · exact hx _
  · norm_num
lemma restrict (x : Coord) : (fun i : Fin 7 => extend x (i.val+1)) = x := by
  funext i
  simp [extend,show i.val+1 ≤ 7 by omega]
set_option maxHeartbeats 800000 in
lemma Table.kept {tab : Table} {a : Input} {u : Plan} {p : Pose} {x : Coord} {t : ℝ}
    (rows : tab.System a u) (regular : a.regular = true) (clip : a.clipAll u.a = true)
    (ht : t=1 ∨ t= -1) (hx : ∀ i, |x i| ≤ 1) (f : a.Fits x p t)
    (hz : a.z.Fits x (t*(p.b*p.d+p.m*p.k))) (n : Narrow p) (hc : Sphere.Configuration p.cloud) :
    Kept tab ![p.h,p.k,p.d] (Pass p) := by
  intro c cert i j k hi hj hk hk' he
  let v := c.rates.atPoint i j k
  let z : Trial := ⟨p,v.x,v.y,v.z⟩
  have onCell : c.On z i j k := by
    refine ⟨hi,hj,hk,hk',?_,rfl⟩
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    simp [Triple.vec] at e0 e1 e2
    simp [direction,z,e0,e1,e2]
  have data : Input.Data a x z t := ⟨f,hx,ht,regular⟩
  refine ⟨v.x,v.y,v.z,u.cutoff,data.passAt hc (cert.rateCap onCell)
    (data.clipped n hc hz clip) (rows x z ?_)⟩
  rintro q ⟨j,hj,hm⟩
  have e := cert.positive onCell hj (extend_ok hx) hm
  rw [restrict] at e
  exact e
#print axioms Table.kept
end Sphere.M733Proof.Mid.Archive
