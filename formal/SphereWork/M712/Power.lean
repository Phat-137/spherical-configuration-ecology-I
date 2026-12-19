import SphereWork.M712.Connect
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

def Ione := point S
def Iscale : R := (865278899203,865278899204)
theorem one_ok : Fits Ione 1 := by norm_num [Fits,Ione,point,S,unit]
theorem scale_ok : Fits Iscale scale := by norm_num [Fits,Iscale,scale,unit]

def power (a : R) : ℕ → R
  | 0 => Ione
  | n+1 => mul (power a n) a

theorem power_ok {a : R} {x : ℝ} (hx : Fits a x) (n : ℕ) :
    Fits (power a n) (x^n) := by
  induction n with
  | zero => simpa [power] using one_ok
  | succ n ih => rw [pow_succ]; exact ih.mul hx

def total : {n : ℕ} → (Fin n → R) → R
  | 0,_ => point 0
  | n+1,f => add (f 0) (total (n:=n) (fun i => f i.succ))

theorem total_ok {n : ℕ} {f : Fin n → R} {g : Fin n → ℝ}
    (h : ∀ i, Fits (f i) (g i)) : Fits (total f) (∑ i, g i) := by
  induction n with
  | zero => simp [total,Fits,point]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i => h i.succ))

def times (x : R) (n : ℕ) : R := (x.1*n,x.2*n)
theorem times_ok {x : R} {t : ℝ} (h : Fits x t) (n : ℕ) :
    Fits (times x n) ((n:ℝ)*t) := by
  simp only [Fits,times,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm (n:ℝ),← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (by positivity),
    mul_le_mul_of_nonneg_right h.2 (by positivity)⟩

def weightedTotal (f : Fin 12 → R) :=
  total (fun i => if 3 ≤ i.val ∧ i.val < 6 then f i else times (f i) 2)

theorem weighted_ok {f : Fin 12 → R} {g : Fin 12 → ℝ}
    (h : ∀ i, Fits (f i) (g i)) :
    Fits (weightedTotal f) (∑ i, weight i*g i) := by
  apply total_ok
  intro i
  unfold weight
  split
  · simpa using h i
  · simpa using times_ok (h i) 2

noncomputable abbrev a0 := (1 + Real.sqrt 14) / 6
noncomputable abbrev b0 := (2*a0-1)/4
noncomputable abbrev m0 := Real.sqrt (7/12)

theorem ref_eq : reference7 = oneFixed a0 b0 m0 0 0 0 := by
  simp [reference7,oneFixed,pairPoint,pairBack,a0,b0,m0]

def au : Coord := ⟨(-868917905282,-868917905281),point 0,(673726571758,673726571763)⟩
def av : Coord := ⟨(159581045696,159581045697),(839765876961,839765876962),
  (691558371617,691558371626)⟩
def aw : Coord := ⟨av.x,neg av.y,av.z⟩

private theorem sqrt_fit (l u : ℤ) (x : ℝ)
    (hl : 0 ≤ (l:ℝ)) (hu : 0 ≤ (u:ℝ))
    (lo : (l:ℝ)^2 ≤ unit^2*x) (hi : unit^2*x ≤ (u:ℝ)^2) :
    Fits (l,u) (Real.sqrt x) := by
  have hp : 0 ≤ x := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) lo) (by unfold unit; norm_num)
  have he : (unit*Real.sqrt x)^2 = unit^2*x := by rw [mul_pow,Real.sq_sqrt hp]
  have hn := mul_nonneg pos.le (Real.sqrt_nonneg x)
  exact ⟨by dsimp; nlinarith,by dsimp; nlinarith⟩

set_option maxHeartbeats 900000 in
theorem ref_edges : ∀ i, Fits ((twelve au av aw).T i) (edges reference7 i) := by
  have ha : Fits (868917905281,868917905282) a0 := by
    norm_num [Fits,unit,a0]
    constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 14 by norm_num),Real.sqrt_nonneg 14]
  have hb : Fits av.x b0 := by
    norm_num [Fits,unit,av,b0] at ha ⊢
    constructor <;> linarith
  have hm : Fits av.y m0 := by
    apply sqrt_fit <;> norm_num [unit]
  have u : Projects au (-a0) 0 := by
    refine ⟨by simpa [au,neg] using ha.neg,by norm_num [Fits,au,point],?_⟩
    apply sqrt_fit <;> norm_num [unit]
    all_goals
      norm_num [Fits,unit] at ha
      nlinarith [ha.1,ha.2]
  have v : Projects av b0 m0 := by
    refine ⟨hb,hm,?_⟩
    apply sqrt_fit <;> norm_num [unit]
    all_goals
      norm_num [Fits,av,unit] at hb hm
      nlinarith [hb.1,hb.2,hm.1,hm.2]
  have w : Projects aw b0 (-m0) := by
    refine ⟨hb,hm.neg,?_⟩
    rw [neg_sq]; exact v.hz
  rw [ref_eq]
  exact (valid_twelve (a:=a0) (b:=b0) (m:=m0) (h:=0) (d:=0) (k:=0)
    u (by simpa using v) (by simpa using w)).ht

def refI (n : ℕ) := weightedTotal (fun i => power (mul Iscale (add Ione ((twelve au av aw).T i))) n)

theorem ref_ok (n : ℕ) : ref n ≤ (refI n).2 := by
  have h := weighted_ok (fun i => power_ok (scale_ok.mul (one_ok.add (ref_edges i))) n)
  unfold ref
  rw [ref_eq,← scaled,← ref_eq]
  exact h.2

end Sphere.M712Bridge.Fx

