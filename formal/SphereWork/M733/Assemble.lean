import SphereWork.M733.Tail

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks

structure Test (t : Trial) (N : ℕ) : Prop where
  first : 0 < t.first
  finite : ∀ n : ℕ, 2 ≤ n → n < N → 0 < t.moment n
  tail : Nonempty (Tail t N)

lemma Test.ascent {t : Trial} {N : ℕ} (ok : Test t N)
    (hc : Configuration t.cloud) : Ascent t.cloud := by
  have pos : 0 < edgePowerD t.cloud t.velocity 1 := by
    rw [t.powerD,t.moment_one]
    exact mul_pos (by norm_num) ok.first
  refine ⟨t.velocity,t.tangent,t.paired hc,?_,1,pos⟩
  intro n
  rw [t.powerD]
  rcases n with _|(_|n)
  · rw [t.moment_zero]; positivity
  · rw [← t.powerD];exact pos.le
  · by_cases hn : n+2 < N
    · exact (ok.finite _ (by omega) hn).le
    · obtain ⟨tail⟩ := ok.tail
      exact (tail.pos (by omega)).le

def Pass (p : Pose) : Prop :=
  ∃ B C M : ℝ, ∃ N : ℕ, Test ⟨p,B,C,M⟩ N

lemma close (cert : ∀ p : Pose, Configuration p.cloud → 0 ≤ p.h →
    0.280 < maxDot p.cloud → Sectors p.h p.k p.d (Pass p)) :
    M202 → M401 → M201 → M733 := by
  apply assemble
  intro c a b m h k d hc hn hx hm hne
  have hle : MaxLe (twoFixed c a b m h k d) 0.370 := fun i j hij => (hn.1 i j hij).le
  obtain ⟨p,hp,hh,hk,hd⟩ := realize hc hm hle
  rw [← hp] at hc hx ⊢
  rw [← hh,← hk,← hd] at hne
  have ph : 0 ≤ p.h := hh.symm ▸ hn.2.2.2.1
  obtain ⟨B,C,M,N,ht⟩ := sectors_sound ph hne (cert p hc ph hx)
  exact ht.ascent hc

#print axioms close
end Sphere.M733Proof.Mid
