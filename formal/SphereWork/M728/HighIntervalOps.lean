import SphereWork.M728.Interval

namespace Sphere.Proofs.M728Work.DInterval

private lemma castMax (x y : Int) : ((max x y : Int) : ℝ) = max (x:ℝ) (y:ℝ) := by
  rcases le_total x y with h|h
  · have h' : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast h
    rw [max_eq_right h,max_eq_right h']
  · have h' : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast h
    rw [max_eq_left h,max_eq_left h']

private lemma castAbs (x : Int) : ((|x| : Int) : ℝ) = |(x:ℝ)| := by
  by_cases h : 0 ≤ x
  · have h' : 0 ≤ (x:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg h,abs_of_nonneg h']
  · have hn : x ≤ 0 := le_of_not_ge h
    have hn' : (x:ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonpos hn,abs_of_nonpos hn',Int.cast_neg]

def absI (A : DInterval) : DInterval :=
  ⟨max 0 (max A.lo (-A.hi)),max (|A.lo|) (|A.hi|)⟩

theorem absI_lo_nonneg (A : DInterval) : 0 ≤ (absI A).lo := by
  exact le_max_left _ _

theorem contains_absI {A : DInterval} {x : ℝ} (hx : Contains A x) :
    Contains (absI A) |x| := by
  have hs : (grid:ℝ)*|x| = |(grid:ℝ)*x| := by
    rw [abs_mul,abs_of_pos cast_grid_pos]
  unfold Contains absI
  simp only [castMax,Int.cast_zero,Int.cast_neg,castAbs,hs]
  refine ⟨max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _)) ?_),?_⟩
  · exact (neg_le_neg hx.2).trans (neg_le_abs _)
  · apply abs_le.mpr
    exact ⟨((neg_le_neg (le_max_left (|(A.lo:ℝ)|) (|(A.hi:ℝ)|))).trans (neg_abs_le _)).trans hx.1,
      hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

def squareI (A : DInterval) : DInterval :=
  let B := absI A
  ⟨down (B.lo*B.lo) grid,up (B.hi*B.hi) grid⟩

theorem contains_squareI {A : DInterval} {x : ℝ} (hx : Contains A x) :
    Contains (squareI A) (x^2) := by
  let B := absI A
  have hb : Contains B |x| := contains_absI hx
  have hLo : (0:ℝ) ≤ (B.lo:ℝ) := by exact_mod_cast (absI_lo_nonneg A)
  have hHi : (0:ℝ) ≤ (grid:ℝ)*|x| := mul_nonneg cast_grid_pos.le (abs_nonneg _)
  have h1 := pow_le_pow_left₀ hLo hb.1 2
  have h2 := pow_le_pow_left₀ hHi hb.2 2
  have he : ((grid:ℝ)*|x|)^2 = ((grid:ℝ)*x^2)*(grid:ℝ) := by rw [mul_pow,sq_abs]; ring
  rw [he] at h1 h2
  have hl : (down (B.lo*B.lo) grid:ℝ)*(grid:ℝ) ≤ (B.lo:ℝ)^2 := by
    rw [sq]
    exact_mod_cast down_mul_le (B.lo*B.lo) grid_pos
  have hr : (B.hi:ℝ)^2 ≤ (up (B.hi*B.hi) grid:ℝ)*(grid:ℝ) := by
    rw [sq]
    exact_mod_cast le_up_mul (B.hi*B.hi) grid_pos
  exact ⟨(mul_le_mul_iff_left₀ cast_grid_pos).mp (hl.trans h1),
    (mul_le_mul_iff_left₀ cast_grid_pos).mp (h2.trans hr)⟩

def divInt (A : DInterval) (k : Int) : DInterval :=
  ⟨down A.lo k,up A.hi k⟩

theorem contains_divInt {A : DInterval} {x : ℝ} (h : Contains A x) {k : Int} (hk : 0 < k) :
    Contains (divInt A k) (x/(k:ℝ)) := by
  have hk' : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  have hl : (down A.lo k:ℝ)*(k:ℝ) ≤ (A.lo:ℝ) := by exact_mod_cast down_mul_le A.lo hk
  have hh : (A.hi:ℝ) ≤ (up A.hi k:ℝ)*(k:ℝ) := by exact_mod_cast le_up_mul A.hi hk
  change (down A.lo k:ℝ) ≤ (grid:ℝ)*(x/(k:ℝ)) ∧
    (grid:ℝ)*(x/(k:ℝ)) ≤ (up A.hi k:ℝ)
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hk').mpr (hl.trans h.1),(div_le_iff₀ hk').mpr (h.2.trans hh)⟩

def timesInt (A : DInterval) (k : Int) : DInterval :=
  if 0 ≤ k then ⟨A.lo*k,A.hi*k⟩ else ⟨A.hi*k,A.lo*k⟩

theorem contains_timesInt {A : DInterval} {x : ℝ} (h : Contains A x) (k : Int) :
    Contains (timesInt A k) (x*(k:ℝ)) := by
  unfold timesInt
  have he : (grid:ℝ)*x*(k:ℝ) = (grid:ℝ)*(x*(k:ℝ)) := by ring
  split
  next hk =>
    have hk' : (0:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hl := mul_le_mul_of_nonneg_right h.1 hk'
    have hh := mul_le_mul_of_nonneg_right h.2 hk'
    simpa only [Contains,Int.cast_mul,he] using And.intro hl hh
  next hk =>
    have hk' : (k:ℝ) ≤ (0:ℝ) := by exact_mod_cast le_of_not_ge hk
    have hl := mul_le_mul_of_nonpos_right h.2 hk'
    have hh := mul_le_mul_of_nonpos_right h.1 hk'
    simpa only [Contains,Int.cast_mul,he] using And.intro hl hh

/-- Same order of rounded products as the original integer repeated squaring. -/
def powLoop (acc base : DInterval) (n : ℕ) : DInterval :=
  if hn : n=0 then acc
  else powLoop (if n%2=1 then mul acc base else acc) (mul base base) (n/2)
termination_by n
decreasing_by omega

theorem contains_powLoop (n : ℕ) {acc base : DInterval} {u v : ℝ}
    (hu : Contains acc u) (hv : Contains base v) : Contains (powLoop acc base n) (u*v^n) := by
  induction n using Nat.strong_induction_on generalizing acc base u v with
  | ind n ih =>
    rw [powLoop]
    split
    next hn => simpa [hn] using hu
    next hn =>
      have hdiv : n/2 < n := by omega
      have hdec : v^n = v^(n%2)*(v*v)^(n/2) := by
        calc
          _ = v^(n%2+2*(n/2)) := congrArg (fun k : ℕ => v^k) (by omega)
          _ = _ := by rw [pow_add,pow_mul,pow_two]
      split
      next he =>
        have h' := ih (n/2) hdiv (contains_mul hu hv) (contains_mul hv hv)
        rw [hdec,he,pow_one,← mul_assoc]
        exact h'
      next he =>
        have h0 : n%2 = 0 := by omega
        have h' := ih (n/2) hdiv hu (contains_mul hv hv)
        rw [hdec,h0,pow_zero,one_mul]
        exact h'

def powI (A : DInterval) (n : ℕ) : DInterval := powLoop (singleton grid) A n

theorem contains_powI {A : DInterval} {u : ℝ} (h : Contains A u) (n : ℕ) :
    Contains (powI A n) (u^n) := by
  have hu : Contains (singleton grid) (1:ℝ) := by
    simpa only [div_self cast_grid_pos.ne'] using contains_singleton grid
  simpa only [powI,one_mul] using contains_powLoop n hu h

end Sphere.Proofs.M728Work.DInterval
