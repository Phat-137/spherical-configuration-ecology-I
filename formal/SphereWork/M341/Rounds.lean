import SphereWork.M341.Phases

/-!
Transport one complete round on both layers, then induct on the number
of rounds. The final test is applied only when the split flag is false.
-/
namespace Sphere.Work.M341.Far.Fast
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

@[simp] lemma transfer_chkSecondOne (d _H dH : I) (p : Lay) (ef other : I) :
    Option.map toLay (chkSecondOne d _H dH p ef other) =
      Cert.chkSecondOne (toI d) (toI _H) (toI dH) (toLay p) (toI ef) (toI other) := by
  unfold chkSecondOne Cert.chkSecondOne
  iterate 6
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  iterate 3
    refine transferBind toI ?_ ?_
    · simp
    intro
  simp

@[simp] lemma transfer_oneStep (_d H T : I) (p : Lay) (ef P dd : I) :
    Option.map toTriple (oneStep _d H T p ef P dd) =
      Cert.oneStep (toI _d) (toI H) (toI T) (toLay p) (toI ef) (toI P) (toI dd) := by
  unfold oneStep Cert.oneStep
  iterate 3
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  · simp

@[simp] lemma transfer_chkRound (d H L2 : I) (b : Box) :
    Option.map toBox (chkRound d H L2 b) =
      Cert.chkRound (toI d) (toI H) (toI L2) (toBox b) := by
  unfold chkRound Cert.chkRound
  refine transferBind toLay ?_ ?_
  · simp
  intro
  refine transferBind toI ?_ ?_
  · simp
  intro
  refine transferBind toLay ?_ ?_
  · simp
  intro
  iterate 3
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  iterate 3
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferBind toTriple ?_ ?_
  · simp
  rintro ⟨_, _, _⟩
  refine transferBind toTriple ?_ ?_
  · simp
  rintro ⟨_, _, _⟩
  iterate 2
    refine transferBind toLay ?_ ?_
    · simp
    intro
  simp

@[simp] lemma transfer_chkFinal (_d H : I) (b : Box) :
    Option.map toBox (chkFinal _d H b) =
      Cert.chkFinal (toI _d) (toI H) (toBox b) := by
  unfold chkFinal Cert.chkFinal
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  simp

@[simp] lemma transfer_chkRounds (d H L2 : I) (n : Nat) (b : Box) (split : Bool) :
    Option.map toBox (chkRounds d H L2 n b split) =
      Cert.chkRounds (toI d) (toI H) (toI L2) n (toBox b) split := by
  unfold chkRounds
  induction n generalizing b with
  | zero => rw [repeatRounds, Cert.chkRounds]; simp
  | succ n ih =>
    rw [repeatRounds, Cert.chkRounds]
    refine transferBind toBox ?_ ?_
    · exact transfer_chkRound d H L2 b
    exact ih

@[simp] lemma transfer_chkOpt (v : Box) (rounds : Nat) (split : Bool) :
    Option.map toBox (chkOpt v rounds split) =
      Cert.chkOpt (toBox v) rounds split := by
  simp [chkOpt, Cert.chkOpt]

end Sphere.Work.M341.Far.Fast
