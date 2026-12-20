import SphereWork.M715.Tighten
namespace Sphere.M715

def capB (large : Bool) := R.rat (if large then 420 else 300) 1000
def capM (large : Bool) := R.rat (if large then 843 else 807) 1000
def capK (large : Bool) := R.rat (if large then 120 else 200) 1000
def capH (large : Bool) := R.rat (if large then 160 else 260) 1000
def floorA (large : Bool) := R.rat (if large then 240 else 350) 1000

def tighten (p : Box36) (large : Bool) : Box36 :=
  let a := p 0
  let b := p 1
  let m := p 2
  let H := p 3
  let w := p 5
  let R0 := (p 4).cutLow m ((a.mul w).add b)
  let K := R.one.sub R0
  let dmax := min (capK large).hi ((capB large).hi-b.lo)
  let kmax := min (capK large).hi ((capM large).hi-m.lo)
  let hmax := (capH large).hi
  let T := ((H.shorten R0 dmax).shorten K kmax).shorten ((R.two.mul w).mul K) hmax
  let B := b.limit ((capB large).hi-(T.mul R0).lo)
  let M := m.limit ((capM large).hi-(T.mul K).lo)
  let R1 := R0.shorten T dmax
  let W := w.shorten ((R.two.mul T).mul K) hmax
  let h := ((R.two.mul T).mul W).mul K
  let A := a.limit (((R.one.sub (floorA large)).sub h.square).rootPos.hi)
  ![A,B,M,T,R1,W]

theorem bound_caps {x : Params} {large : Bool} (hv : viable large x) :
    let k := (1-x 4)*x 3
    let d := x 4*x 3
    let h := 2*x 5*k
    (x 1+d)*68719476736 ≤ ((capB large).hi:ℝ) ∧
    (x 2+k)*68719476736 ≤ ((capM large).hi:ℝ) ∧
    max k d*68719476736 ≤ ((capK large).hi:ℝ) ∧
    h*68719476736 ≤ ((capH large).hi:ℝ) := by
  cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv <;>
    obtain ⟨_,hf,hh,hk,hd⟩ := hv <;>
    have hm := max_le hk hd <;>
    norm_num [capB,capM,capK,capH,R.rat,R.up,R.S] <;>
    exact ⟨by linarith only [hf.1],by nlinarith only [hf.2.2.2.1,sq_nonneg (x 1-x 4*x 3)],
      by linarith only [hm],by linarith only [hh]⟩

set_option maxHeartbeats 2000000 in
theorem tighten_ok {p : Box36} {large : Bool} {x : Params}
    (hp : holds p x) (hv : viable large x) (hr : x ∈ rootSet large) :
    holds (tighten p large) x := by
  obtain ⟨br,mr,kr,wr⟩ := bound_caps hv
  obtain ⟨hR,hw,hr⟩ := hr
  have hH : 0 ≤ x 3 := by
    cases large <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hr <;> exact hr.2.2.2.1
  have mix : (x 0*x 5+x 1)*(1-x 4)<x 2*x 4 := by linarith only [hv.1]
  have R0 := (hp 4).cutLow (hp 2) (((hp 0).mul (hp 5)).add (hp 1)) hR mix
  have K := R.one_ok.sub R0
  let dmax := min (capK large).hi ((capB large).hi-(p 1).lo)
  let kmax := min (capK large).hi ((capM large).hi-(p 2).lo)
  have db : x 3*x 4*68719476736 ≤ (dmax:ℝ) := by
    simp only [dmax,Int.cast_min,Int.cast_sub]
    exact le_min (by linarith only [kr,le_max_right ((1-x 4)*x 3) (x 4*x 3)])
      (by linarith only [br,(hp 1).1])
  have kb : x 3*(1-x 4)*68719476736 ≤ (kmax:ℝ) := by
    simp only [kmax,Int.cast_min,Int.cast_sub]
    exact le_min (by linarith only [kr,le_max_left ((1-x 4)*x 3) (x 4*x 3)])
      (by linarith only [mr,(hp 2).1])
  have T := (((hp 3).shorten R0 hH db).shorten K hH kb).shorten ((R.two_ok.mul (hp 5)).mul K) hH
    (n:=(capH large).hi) (by linarith only [wr])


  have R1 := R0.shorten T hR.1 (n:=dmax) (by linarith only [db])
  have W := (hp 5).shorten ((R.two_ok.mul T).mul K) hw.1 (n:=(capH large).hi) (by linarith only [wr])
  have HH := ((R.two_ok.mul T).mul W).mul K
  have lo : (floorA large).Has (((if large then 240 else 350:ℤ):ℝ)/1000) := by
    simpa only [Int.cast_ofNat,floorA] using (R.rat_ok (a:=if large then 240 else 350) (b:=1000) (by decide))
  have A := ((R.one_ok.sub lo).sub HH.square).rootPos
  have e := (min2 hv).1
  have e' : x 0 ≤ Real.sqrt (1-(((if large then 240 else 350:ℤ):ℝ)/1000)-(2*x 3*x 5*(1-x 4))^2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [e]
  intro i
  fin_cases i
  · exact (hp 0).limit (by linarith only [A.2,e'])
  · exact (hp 1).limit (by rw [Int.cast_sub]; linarith only [br,(T.mul R0).1])
  · exact (hp 2).limit (by rw [Int.cast_sub]; linarith only [mr,(T.mul K).1])
  · exact T
  · exact R1
  · exact W

end Sphere.M715
