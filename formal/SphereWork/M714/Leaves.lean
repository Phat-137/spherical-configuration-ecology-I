import SphereWork.M714.Reduction

noncomputable section
namespace Sphere.M714Work
set_option maxHeartbeats 1600000

/-- Integer endpoints in the same units as the seven-point reader. -/
abbrev Grid := Fin 6 → Int
def decode (l : Grid) : Params := fun i => (l i : ℝ) / 33554432
def domain (l u : Grid) := Set.Icc (decode l) (decode u)

/-- Lower bounds for h, k, d. -/
def hl (l : Params) := l 5 * l 3
def kl (l u : Params) := (1-u 5) * l 3
def dl (l : Params) := l 4 * l 3

def first (l u : Params) : Prop :=
  (u 0*u 5+2*u 1*(1-l 5) < 2*l 2*l 4) ∨
  (u 0+u 1 < 3*l 2*l 4) ∨
  ((u 0+u 1)*(1-l 5) < l 2*l 4)

def second (q hc kc wide : ℝ) (l u : Params) : Prop :=
  hc < hl l ∨ kc < kl l u ∨ kc < dl l ∨ q < l 1 + dl l ∨
  u 1 - dl l < -u 0 ∨ wide < l 2 + kl l u

def third (q w : ℝ) (l u : Params) : Prop :=
  1 - (l 0)^2 - (hl l)^2 < w ∨
  1 - (l 1 + dl l)^2 - (max 0 (l 2 - (1-l 5)*u 3))^2 < (1-q)/2 ∨
  1 - (max 0 (l 1 - u 4*u 3))^2 - (l 2 + kl l u)^2 < (1-q)/2 ∨
  1 - (max 0 (dl l - u 1))^2 - (l 2 + kl l u)^2 < (1-q)/2

def basic (q w hc kc wide : ℝ) (l u : Grid) (code : Nat) : Prop :=
  (∀ i, 0 ≤ decode l i) ∧ decode u 5 ≤ 1 ∧
  ((code = 1 ∧ first (decode l) (decode u)) ∨
   (code = 2 ∧ second q hc kc wide (decode l) (decode u)) ∨
   (code = 3 ∧ third q w (decode l) (decode u)))

private theorem sqBound {t y : ℝ} (le : t ≤ y) : (max 0 t)^2 ≤ y^2 := by
  rcases le_total t 0 with h|h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith

theorem basic_sound {q w hc kc wide : ℝ} {l u : Grid} {code : Nat}
    (ok : basic q w hc kc wide l u code) {x : Params} (hx : x ∈ domain l u) :
    Good (Bounds q w hc kc wide) x := by
  apply geometric
  intro h
  obtain ⟨nn,one,pr⟩ := ok
  obtain ⟨lo,hi⟩ := hx
  obtain ⟨⟨hh,hk,hd,xq,ya,mw,rr,uu,vv,_⟩,s,t,z⟩ := h
  have xn := fun i => (nn i).trans (lo i)
  have un := fun i => (xn i).trans (hi i)
  have bx : 0 ≤ 1-x 5 := sub_nonneg.mpr ((hi 5).trans one)
  have hp := mul_le_mul (lo 5) (lo 3) (nn 3) (xn 5)
  have kp := mul_le_mul (sub_le_sub_left (hi 5) 1) (lo 3) (nn 3) bx
  have dp := mul_le_mul (lo 4) (lo 3) (nn 3) (xn 4)
  have mp := mul_le_mul (lo 2) (lo 4) (nn 4) (xn 2)
  rcases pr with ⟨_,p⟩ | ⟨_,p⟩ | ⟨_,p⟩
  · have a := mul_le_mul (hi 0) (hi 5) (xn 5) (un 0)
    have b := mul_le_mul (hi 1) (sub_le_sub_left (lo 5) 1) bx (un 1)
    have c := mul_le_mul (add_le_add (hi 0) (hi 1)) (sub_le_sub_left (lo 5) 1)
      bx (add_nonneg (un 0) (un 1))
    rcases p with p|p|p <;> linarith only [a,b,c,p,mp,s,t,z,hi 0,hi 1]
  · unfold second hl kl dl at p
    rcases p with p|p|p|p|p|p <;> linarith only [p,hp,kp,dp,hh,hk,hd,xq,ya,mw,lo 1,hi 0,hi 1,lo 2]
  · unfold third hl kl dl at p
    have ku := mul_le_mul (sub_le_sub_left (lo 5) 1) (hi 3) (xn 3)
      (show 0 ≤ 1-decode l 5 by linarith only [bx,lo 5])
    have du := mul_le_mul (hi 4) (hi 3) (xn 3) (un 4)
    have h₂ := pow_le_pow_left₀ (mul_nonneg (nn 5) (nn 3)) hp 2
    have a₂ := pow_le_pow_left₀ (nn 0) (lo 0) 2
    have x₂ := pow_le_pow_left₀ (add_nonneg (nn 1) (mul_nonneg (nn 4) (nn 3))) (add_le_add (lo 1) dp) 2
    have m₂ := pow_le_pow_left₀ (add_nonneg (nn 2) (mul_nonneg (sub_nonneg.mpr one) (nn 3))) (add_le_add (lo 2) kp) 2
    have y₂ := sqBound (sub_le_sub (lo 1) du)
    have y₃ := sqBound (sub_le_sub dp (hi 1))
    have k₂ := sqBound (sub_le_sub (lo 2) ku)
    rcases p with p|p|p|p
    · linarith only [p,a₂,h₂,rr]
    · linarith only [p,x₂,k₂,uu]
    · linarith only [p,m₂,y₂,vv]
    · linarith only [p,m₂,y₃,vv]

/-- Code 4 uses a lower bound for the inner product of a pair of points.
Here the two heights are bounded from below using the within-pair edges. -/
def fourth (q w : ℝ) (l u : Params) : Prop :=
  let z := (1-q)/2
  let h := u 5*u 3
  let k := (1-l 5)*u 3
  let d := u 4*u 3
  let p := Real.sqrt w * Real.sqrt z
  q < (l 1)^2-d^2-(u 2)^2+(kl l u)^2+z ∨
  q < -(u 0*(u 1+d)) + hl l*l 2 - h*k + p ∨
  q < -(u 0*u 1) + l 0*dl l - h*(u 2+k) + p

theorem fourth_sound {q w hc kc wide : ℝ} {l u : Grid}
    (nn : ∀ i, 0 ≤ decode l i) (one : decode u 5 ≤ 1)
    (p : fourth q w (decode l) (decode u)) {x : Params} (hx : x ∈ domain l u) :
    Good (Bounds q w hc kc wide) x := by
  apply geometric
  intro h
  obtain ⟨lo,hi⟩ := hx
  obtain ⟨⟨_,_,_,_,_,_,rr,uu,vv,zq,pq,nq⟩,_⟩ := h
  have xn := fun i => (nn i).trans (lo i)
  have un := fun i => (xn i).trans (hi i)
  have bx := sub_nonneg.mpr ((hi 5).trans one)
  have hp := mul_le_mul (lo 5) (lo 3) (nn 3) (xn 5)
  have kp := mul_le_mul (sub_le_sub_left (hi 5) 1) (lo 3) (nn 3) bx
  have dp := mul_le_mul (lo 4) (lo 3) (nn 3) (xn 4)
  have ku := mul_le_mul (sub_le_sub_left (lo 5) 1) (hi 3) (xn 3)
    (show 0 ≤ 1-decode l 5 by linarith only [bx,lo 5])
  have du := mul_le_mul (hi 4) (hi 3) (xn 3) (un 4)
  have hu := mul_le_mul (hi 5) (hi 3) (xn 3) (un 5)
  have n := mul_nonneg (un 5) (un 3)
  have j := mul_nonneg bx (xn 3)
  unfold fourth hl kl dl at p
  dsimp only at p
  rcases p with p|p|p
  · have z := mul_le_mul (Real.sqrt_le_sqrt uu) (Real.sqrt_le_sqrt vv)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have zs : (1-q)/2 ≤ Real.sqrt ((1-q)/2) * Real.sqrt ((1-q)/2) := by
      rcases le_total ((1-q)/2) 0 with hz|hz
      · exact hz.trans (mul_self_nonneg _)
      · exact (Real.mul_self_sqrt hz).ge
    linarith only [zq,p,z,zs,pow_le_pow_left₀ (nn 1) (lo 1) 2,
      pow_le_pow_left₀ (mul_nonneg (xn 4) (xn 3)) du 2,pow_le_pow_left₀ (xn 2) (hi 2) 2,
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr one) (nn 3)) kp 2]
  · have z := mul_le_mul (Real.sqrt_le_sqrt rr) (Real.sqrt_le_sqrt uu)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [p,pq,z,mul_le_mul (hi 0) (add_le_add (hi 1) du)
      (add_nonneg (xn 1) (mul_nonneg (xn 4) (xn 3))) (un 0),
      mul_le_mul hp (lo 2) (nn 2) (mul_nonneg (xn 5) (xn 3)),mul_le_mul hu ku j n]
  · have z := mul_le_mul (Real.sqrt_le_sqrt rr) (Real.sqrt_le_sqrt vv)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [p,nq,z,mul_le_mul (hi 0) (hi 1) (xn 1) (un 0),
      mul_le_mul (lo 0) dp (mul_nonneg (nn 4) (nn 3)) (xn 0),
      mul_le_mul hu (add_le_add (hi 2) ku) (add_nonneg (xn 2) j) n]

end Sphere.M714Work
