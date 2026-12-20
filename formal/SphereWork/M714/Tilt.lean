import SphereWork.M714.Moving
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 3500000

noncomputable def move (n : Nat) (a b m H G : ℝ) : Shift :=
  if n = 16 then ⟨0,0,-1/2,0,1/2,0⟩ else
  let β := ((n:ℝ)/2)*G/(2*m)
  ⟨-2*H*β,-H*β,-H/(2*m),1,1/2,((n:ℝ)/2)*(a+b)/(2*m)⟩

def speeds (n : Nat) (p : Chart) (H G : Q) : Speeds :=
  let half := M715.R.rat 1 2
  if n = 16 then ⟨zero,zero,half.neg,zero,half,zero⟩ else
  let η := M715.R.rat n 2
  let denom := M715.R.two.mul p.m
  let β := (η.mul G).div denom
  ⟨(M715.R.two.neg.mul H).mul β,H.neg.mul β,H.neg.div denom,M715.R.one,half,
    (η.mul (p.a.add p.b)).div denom⟩

variable {p : Chart} {a b m h k d r u w H G : ℝ} {T U : Q}

theorem speeds_ok (n : Nat) (hp : p.Has a b m h k d r u w) (ht : T.Has H) (hu : U.Has G)
    (safe : 0 < (M715.R.two.mul p.m).lo) :
    (speeds n p T U).Has (move n a b m H G) := by
  have half : (M715.R.rat 1 2).Has (1/2) := by simpa using (M715.R.rat_ok (a := 1) (b := 2) (by decide))
  have η : (M715.R.rat n 2).Has ((n:ℝ)/2) := by simpa using (M715.R.rat_ok (a := n) (b := 2) (by decide))
  have den := M715.R.two_ok.mul hp.hm
  have β := (η.mul hu).div den safe
  unfold speeds move
  split
  · exact ⟨zero_ok,zero_ok,by simpa only [neg_div] using half.neg,zero_ok,half,zero_ok⟩
  · exact ⟨(M715.R.two_ok.neg.mul ht).mul β,ht.neg.mul β,ht.neg.div den safe,
      M715.R.one_ok,half,(η.mul (hp.ha.add hp.hb)).div den safe⟩

def mass (n : Nat) (p : Chart) : Q :=
  if n = 16 then (RV 4).mul ((M715.R.two.mul p.k).sub p.h) else zero

def moment (n : Nat) (p : Chart) (T U L : Q) : Q :=
  let two := M715.R.two
  let four := RV 4
  if n = 16 then
    let yy := (two.mul p.h.square).add (four.mul (p.m.square.add p.k.square))
    let zz := (((RV 6).sub (two.mul p.a.square)).sub (four.mul (p.b.square.add p.d.square))).sub yy
    let xy := ((two.mul p.a).mul p.h).neg.add (four.mul ((p.d.mul p.m).sub (p.b.mul p.k)))
    two.mul (((zz.sub yy).mul (p.m.sub p.k)).sub (xy.neg.pos.neg.mul (p.b.add p.d)))
  else
    let B := M715.R.one.sub L
    let x := ((p.a.mul L).add (two.mul ((p.b.mul B).sub (p.m.mul U)))).pos
    let η := M715.R.rat n 2
    (((four.mul T).mul (M715.R.one.sub η)).mul x).mul ((p.a.add p.b).add ((p.d.mul T).div p.m))

theorem moments_ok (n : Nat) {L : ℝ} {l : Q}
    (hp : p.Has a b m (L*H) ((1-L)*H) (G*H) r u w) (ht : T.Has H) (hu : U.Has G) (hl : l.Has L)
    (safe : 0 < p.m.lo) (hxy : 2*m*G ≤ a*L+2*b*(1-L)) (hH : 0 ≤ H) :
    let v := move n a b m H G
    (mass n p).Has (massF a b (L*H) ((1-L)*H) v.da v.db v.dh v.dk) ∧
    (moment n p T U l).Has (momentF a b m (L*H) ((1-L)*H) (G*H) v.da v.db v.dm v.dh v.dk v.dd) := by
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have six : (RV 6).Has 6 := by simpa using rv_ok 6
  have two := M715.R.two_ok
  have η : (M715.R.rat n 2).Has ((n:ℝ)/2) := by simpa using (M715.R.rat_ok (a := n) (b := 2) (by decide))
  have useEq {i : Q} {x y : ℝ} (hi : i.Has x) (e : x = y) : i.Has y := e ▸ hi
  by_cases hh : n = 16
  · simp only [move,mass,moment,if_pos hh]
    have yy := (two.mul hp.hh.square).add (four.mul (hp.hm.square.add hp.hk.square))
    have zz := ((six.sub (two.mul hp.ha.square)).sub (four.mul (hp.hb.square.add hp.hd.square))).sub yy
    have xy := ((two.mul hp.ha).mul hp.hh).neg.add (four.mul ((hp.hd.mul hp.hm).sub (hp.hb.mul hp.hk)))
    have cut := xy.neg.pos.neg
    rw [max_eq_right (by linarith only [mul_le_mul_of_nonneg_right hxy hH] :
      0 ≤ -(-(2*a*(L*H))+4*(G*H*m-b*((1-L)*H)))),neg_neg] at cut
    refine ⟨useEq (four.mul ((two.mul hp.hk).sub hp.hh)) ?_,
      useEq (two.mul (((zz.sub yy).mul (hp.hm.sub hp.hk)).sub (cut.mul (hp.hb.add hp.hd)))) ?_⟩
    · unfold massF; ring
    · unfold momentF; ring
  · simp only [move,mass,moment,if_neg hh]
    have x := ((hp.ha.mul hl).add (two.mul ((hp.hb.mul (M715.R.one_ok.sub hl)).sub (hp.hm.mul hu)))).pos
    rw [max_eq_right (by linarith only [hxy] : 0 ≤ a*L+2*(b*(1-L)-m*G))] at x
    have e := (((four.mul ht).mul (M715.R.one_ok.sub η)).mul x).mul ((hp.ha.add hp.hb).add ((hp.hd.mul ht).div hp.hm safe))
    have pp : (0:ℝ) < p.m.lo := by exact_mod_cast safe
    have hm : 0 < m := by linarith only [pp,hp.hm.1]
    refine ⟨useEq zero_ok ?_,useEq e ?_⟩
    · unfold massF; ring
    · unfold momentF; field_simp; ring
end Sphere.M714Work.Moving
