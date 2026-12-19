import SphereWork.M721.BranchCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The original rational root partitions. The near domain uses 20
left-closed/right-closed d-intervals, the middle uses 12 intervals in d,
and the outer domain uses six intervals in a, clipped at .817. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def tick1000 (n : ℤ) : Dyadic :=
  (Dyadic.point n).div (Dyadic.point 1000)

def band1000 (lo hi : ℤ) : Dyadic :=
  ⟨(tick1000 lo).lo,(tick1000 hi).hi⟩

private lemma tick_sound (n : ℤ) : (tick1000 n).encloses ((n:ℝ)/1000) := by
  refine Dyadic.div_sound ?_ (Dyadic.exact_sound n) (Dyadic.exact_sound 1000)
  decide

lemma band_sound {lo hi : ℤ} {x : ℝ}
    (h₁ : (lo:ℝ)/1000≤x) (h₂ : x≤(hi:ℝ)/1000) :
    (band1000 lo hi).encloses x := by
  exact ⟨(tick_sound lo).1.trans (mul_le_mul_of_nonneg_left h₁ Dyadic.scale_pos.le),
    (mul_le_mul_of_nonneg_left h₂ Dyadic.scale_pos.le).trans (tick_sound hi).2⟩

def nearRoot (i : Fin 20) : Dyadic :=
  band1000 (5*(i.val:ℤ)) (5*((i.val:ℤ)+1))

def middleD (i : Fin 12) : Dyadic :=
  band1000 (100+25*(i.val:ℤ)) (100+25*((i.val:ℤ)+1))

def outerA (i : Fin 6) : Dyadic :=
  band1000 (746+12*(i.val:ℤ)) (min 817 (746+12*((i.val:ℤ)+1)))

def middleRoot (i : Fin 12) : CubeBox :=
  ![middleD i,band1000 250 750,band1000 (-200) 200,band1000 (-200) 200]

def outerRoot (i : Fin 6) : CubeBox :=
  ![outerA i,band1000 312 425,band1000 312 425,band1000 746 817]

lemma near_roots_cover {x : ℝ} (h₁ : 0≤x) (h₂ : x≤(1:ℝ)/10) :
    ∃ i : Fin 20, (nearRoot i).encloses x := by
  have hUp : x ≤ 0+((19:ℝ)+1)*(5/1000) := by norm_num; exact h₂
  obtain ⟨j,hj,hL,hU⟩ := closed_roots_cover (l:=0) (dx:=5/1000) h₁ 19 hUp
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,band_sound ?_ ?_⟩
  · push_cast
    convert hL using 1
    ring
  · push_cast
    convert hU using 1
    ring

lemma middle_d_cover {x : ℝ} (h₁ : (1:ℝ)/10≤x) (h₂ : x≤(2:ℝ)/5) :
    ∃ i : Fin 12, (middleD i).encloses x := by
  have hUp : x ≤ 1/10+((11:ℝ)+1)*(25/1000) := by norm_num; exact h₂
  obtain ⟨j,hj,hL,hU⟩ := closed_roots_cover (l:=1/10) (dx:=25/1000) h₁ 11 hUp
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,band_sound ?_ ?_⟩
  · push_cast
    convert hL using 1
    ring
  · push_cast
    convert hU using 1
    ring

lemma outer_a_cover {x : ℝ} (h₁ : (746:ℝ)/1000≤x) (h₂ : x≤(817:ℝ)/1000) :
    ∃ i : Fin 6, (outerA i).encloses x := by
  have hUp : x ≤ 746/1000+((5:ℝ)+1)*(12/1000) := by
    norm_num
    linarith only [h₂]
  obtain ⟨j,hj,hL,hU⟩ := closed_roots_cover (l:=746/1000) (dx:=12/1000) h₁ 5 hUp
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,band_sound ?_ ?_⟩
  · push_cast
    convert hL using 1
    ring
  · have hclipped : x ≤ (min (817:ℝ) (746+12*((j:ℝ)+1)))/1000 := by
      apply (le_div_iff₀ (show (0:ℝ)<1000 by norm_num)).mpr
      apply le_min
      · exact (le_div_iff₀ (show (0:ℝ)<1000 by norm_num)).mp h₂
      · nlinarith only [hU]
    push_cast
    simpa using hclipped

end Sphere.Proofs.M721Work
