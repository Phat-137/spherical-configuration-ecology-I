import SphereWork.M733.CutForm
import SphereWork.M733.Forest
namespace Sphere.M733Proof.Mid.Archive.FrameBox
def within (lo hi : ℤ) (a : QJet) :=
  decide ((lo:ℚ) ≤ 4294967296*a.lo ∧ 4294967296*a.hi ≤ (hi:ℚ))
def sides (lo hi : ℤ) (a : QJet) (s : ℤ) :=
  decide (((lo:ℚ) ≤ 4294967296*a.lo ∨ (s=1 ∧ lo ≤ 0)) ∧
          (4294967296*a.hi ≤ -(hi:ℚ) ∨ (s= -1 ∧ hi ≤ 0)))
def checks (f : FrameBox) (a : Input) (s4 s5 s6 : ℤ) :=
  within f.bl f.bh a.b && within f.ml f.mh a.m &&
  sides (f.low 0) (f.low 4) a.h s4 &&
  sides (f.low 1) (f.low 5) a.k s5 &&
  sides (f.low 3) (f.low 7) a.z s6 &&
  decide ((f.low 2:ℚ) ≤ -4294967296*3/100 ∧ (f.low 6:ℚ) ≤ -4294967296*3/100)
variable {x : Coord} {a : QJet} {v : ℝ} {l h s : ℤ}
lemma within_ok (k : within l h a = true) (hx : ∀ i, |x i| ≤ 1) (e : a.Fits x v) :
    (l:ℝ) ≤ 4294967296*v ∧ 4294967296*v ≤ (h:ℝ) := by
  obtain ⟨u,w⟩ := of_decide_eq_true k
  have i := Rat.cast_le (K := ℝ) |>.mpr u
  have j := Rat.cast_le (K := ℝ) |>.mpr w
  push_cast at i j
  constructor <;> linarith only [i,j,e.hi_le hx,e.lo_le hx]
lemma sides_ok (k : sides l h a s = true) (hx : ∀ i, |x i| ≤ 1)
    (e : a.Fits x v) (hs : 0 ≤ (s:ℝ)*v) :
    (l:ℝ) ≤ 4294967296*v ∧ (h:ℝ) ≤ -4294967296*v := by
  obtain ⟨u,w⟩ := of_decide_eq_true k
  constructor
  · rcases u with u|⟨rfl,u⟩
    · have i := Rat.cast_le (K := ℝ) |>.mpr u
      push_cast at i
      linarith only [i,e.lo_le hx]
    · norm_num at hs
      exact (show (l:ℝ) ≤ 0 by exact_mod_cast u).trans (by positivity)
  · rcases w with w|⟨rfl,w⟩
    · have i := Rat.cast_le (K := ℝ) |>.mpr w
      push_cast at i
      linarith only [i,e.hi_le hx]
    · norm_num at hs
      linarith only [hs,show (h:ℝ) ≤ 0 by exact_mod_cast w]
set_option maxHeartbeats 900000
theorem complete {f : FrameBox} {l : Ledger} {tab : Table} {u : Plan} {inp : Input}
    {s4 s5 s6 : ℤ} (fee : f.checks inp s4 s5 s6 = true) (valid : l.Good)
    (quad : Quad tab (f.reject l)) (system : tab.System inp u)
    (reg : inp.regular = true) (clip : inp.clipAll u.a = true) :
    inp.VCert s4 s5 s6 := by
  intro p t x ht hx e hz h4 h5 h6 n hc _ _
  refine quad.sectors (Table.kept system reg clip ht hx e hz n hc) ?_
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at fee
  obtain ⟨⟨⟨⟨⟨ub,um⟩,uh⟩,uk⟩,uz⟩,ld,rd⟩ := fee
  obtain ⟨bl,bh⟩ := within_ok ub hx e.B
  obtain ⟨ml,mh⟩ := within_ok um hx e.M
  obtain ⟨hl,hh⟩ := sides_ok uh hx e.H h4
  obtain ⟨kl,kh⟩ := sides_ok uk hx e.K h5
  obtain ⟨zl,zh⟩ := sides_ok uz hx hz h6
  have dl := Rat.cast_le (K := ℝ) |>.mpr ld
  have dh := Rat.cast_le (K := ℝ) |>.mpr rd
  push_cast at dl dh
  have ad := abs_lt.mp n.d
  intro ip im a b c ok
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp ok
  have good (j : ℤ) (hj : (j:ℝ) = t) : f.Valid p j := by
    refine ⟨bl,bh,ml,mh,?_⟩
    intro i
    fin_cases i <;> norm_num [sign,hj] <;>
      first | linarith only [hl,hh,kl,kh,zl,zh] | rcases ht with rfl|rfl <;> linarith only [dl,dh,ad.1,ad.2]
  rcases ht with rfl|rfl
  · exact (good 1 (by norm_num)).drop valid hp
  · exact (good (-1) (by norm_num)).drop valid hm
#print axioms complete
end Sphere.M733Proof.Mid.Archive.FrameBox
