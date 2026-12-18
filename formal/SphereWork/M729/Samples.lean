import SphereWork.M729.Faces
import SphereWork.M729.Envelope
import SphereWork.M729.BandResult

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! All geometric predicates used in the tree are pointwise enclosures.
    In particular a sample must be shared by every edge and moment. -/

structure Box.Covers (b : Box) (ω : Seven ℝ) : Prop where
  a : b.a.Valid ω.a
  l : b.l.Valid ω.l
  p : b.p.Valid ω.p
  q : b.q.Valid ω.q
  x : b.x.Valid ω.x
  y : b.y.Valid ω.y
  z : b.z.Valid ω.z

structure Samples (b : Box) (ω z : Seven ℝ) : Prop where
  a : Sample b.a ω.a z.a
  l : Sample b.l ω.l z.l
  p : Sample b.p ω.p z.p
  q : Sample b.q ω.q z.q
  x : Sample b.x ω.x z.x
  y : Sample b.y ω.y z.y
  z : Sample b.z ω.z z.z

lemma Box.Covers.samples {b : Box} {ω : Seven ℝ} (h : b.Covers ω) (hr : b.ready = true) :
    ∃ z, Samples b ω z := by
  simp only [ready, Bool.and_eq_true, Nat.ble_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨ra,rl⟩,rp⟩,rq⟩,rx⟩,ry⟩,rz⟩ := hr
  obtain ⟨a,ha⟩ := h.a.sample ra
  obtain ⟨l,hl⟩ := h.l.sample rl
  obtain ⟨p,hp⟩ := h.p.sample rp
  obtain ⟨q,hq⟩ := h.q.sample rq
  obtain ⟨x,hx⟩ := h.x.sample rx
  obtain ⟨y,hy⟩ := h.y.sample ry
  obtain ⟨z,hz⟩ := h.z.sample rz
  exact ⟨⟨a, l, p, q, x, y, z⟩, ha, hl, hp, hq, hx, hy, hz⟩

lemma Samples.unit {b : Box} {ω z : Seven ℝ} (h : Samples b ω z) : UnitOffsets z :=
  ⟨h.a.bound, h.l.bound, h.p.bound, h.q.bound, h.x.bound, h.y.bound, h.z.bound⟩

def edges (ω : Seven ℝ) : Rows ℝ :=
  ⟨dot0 (orient false) 0 0 (2*ω.a),
    dot0 (orient false) 0 0 (2*ω.l),
    dot0 (orient false) 0 0 (2*ω.p),
    dot0 (orient false) 0 0 (2*ω.q),
    dot0 (orient false) ω.l 0 (ω.x + orient true*ω.a),
    dot0 (orient false) ω.l 0 (ω.x + orient false*ω.a),
    dot0 (orient false) ω.p 0 (ω.y + orient true*ω.a),
    dot0 (orient false) ω.p 0 (ω.y + orient false*ω.a),
    dot0 (orient false) ω.q 0 (ω.z + orient true*ω.a),
    dot0 (orient false) ω.q 0 (ω.z + orient false*ω.a),
    dot0 (orient true) ω.l ω.p (ω.x + orient true*ω.y),
    dot0 (orient false) ω.l ω.p (ω.x + orient true*ω.y),
    dot0 (orient true) ω.l ω.q (ω.x + orient false*ω.z),
    dot0 (orient false) ω.l ω.q (ω.x + orient false*ω.z),
    dot0 (orient true) ω.p ω.q (ω.y + orient false*ω.z),
    dot0 (orient false) ω.p ω.q (ω.y + orient false*ω.z)⟩

lemma Rows.emit_map {α β : Type} (f : α → β) (d : Rows α) (i : Fin 28) :
    (map f d).emit i = f (d.emit i) := by
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
lemma Rows.each {α β : Type} (p : α → β → Prop) (s : Rows α) (t : Rows β)
    (h0 : p s.t0 t.t0)
    (h1 : p s.t1 t.t1)
    (h2 : p s.t2 t.t2)
    (h3 : p s.t3 t.t3)
    (h4 : p s.t4 t.t4)
    (h5 : p s.t5 t.t5)
    (h6 : p s.t6 t.t6)
    (h7 : p s.t7 t.t7)
    (h8 : p s.t8 t.t8)
    (h9 : p s.t9 t.t9)
    (h10 : p s.t10 t.t10)
    (h11 : p s.t11 t.t11)
    (h12 : p s.t12 t.t12)
    (h13 : p s.t13 t.t13)
    (h14 : p s.t14 t.t14)
    (h15 : p s.t15 t.t15) :
    ∀ i, p (s.emit i) (t.emit i) := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

def Enclosed (r : Rows Enclosure) (z : Seven ℝ) (t : Rows ℝ) : Prop :=
  ∀ i, (r.emit i).Valid z (t.emit i)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma faces_ok (hM432 : M432) {b : Box} {ω z} (hs : Samples b ω z) :
    Enclosed (faces b) z (edges ω) := by
  have hz := hs.unit
  refine Rows.each (fun (g : Enclosure) t => g.Valid z t) (faces b) (edges ω)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    cases b
    dsimp only [faces, edges]
  · exact envelope_ok hM432 hz false sample_flat sample_flat (twice_at hs.a) (pack := (fun _ _ k _ => ⟨k, bias, bias, bias, bias, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false sample_flat sample_flat (twice_at hs.l) (pack := (fun _ _ k _ => ⟨bias, k, bias, bias, bias, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false sample_flat sample_flat (twice_at hs.p) (pack := (fun _ _ k _ => ⟨bias, bias, k, bias, bias, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false sample_flat sample_flat (twice_at hs.q) (pack := (fun _ _ k _ => ⟨bias, bias, bias, k, bias, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.l sample_flat (phase_at true hs.x hs.a) (pack := (fun i _ k l => ⟨l, i, bias, bias, k, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.l sample_flat (phase_at false hs.x hs.a) (pack := (fun i _ k l => ⟨l, i, bias, bias, k, bias, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.p sample_flat (phase_at true hs.y hs.a) (pack := (fun i _ k l => ⟨l, bias, i, bias, bias, k, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.p sample_flat (phase_at false hs.y hs.a) (pack := (fun i _ k l => ⟨l, bias, i, bias, bias, k, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.q sample_flat (phase_at true hs.z hs.a) (pack := (fun i _ k l => ⟨l, bias, bias, i, bias, bias, k⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.q sample_flat (phase_at false hs.z hs.a) (pack := (fun i _ k l => ⟨l, bias, bias, i, bias, bias, k⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz true hs.l hs.p (phase_at true hs.x hs.y) (pack := (fun i j k l => ⟨bias, i, j, bias, k, l, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.l hs.p (phase_at true hs.x hs.y) (pack := (fun i j k l => ⟨bias, i, j, bias, k, l, bias⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz true hs.l hs.q (phase_at false hs.x hs.z) (pack := (fun i j k l => ⟨bias, i, bias, j, k, bias, l⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.l hs.q (phase_at false hs.x hs.z) (pack := (fun i j k l => ⟨bias, i, bias, j, k, bias, l⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz true hs.p hs.q (phase_at false hs.y hs.z) (pack := (fun i j k l => ⟨bias, bias, i, j, bias, k, l⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)
  · exact envelope_ok hM432 hz false hs.p hs.q (phase_at false hs.y hs.z) (pack := (fun i j k l => ⟨bias, bias, i, j, bias, k, l⟩)) (by
      intro i j k l
      simp only [Seven.linear]
      ring)

lemma Enclosed.minorants {r z t} (h : Enclosed r z t) :
    Minorants (r.map Enclosure.low) z t.emit := by
  intro i
  rw [Rows.emit_map]
  exact (h i).1

lemma Enclosure.Valid.high {g : Enclosure} {z t} (h : g.Valid z t)
    (hz : UnitOffsets z) {m : ℕ} (hm : g.above m = true) :
    (m:ℝ)/1000 ≤ t := by
  simp only [above, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at hm
  have hm' : (64000+(m:ℝ))*den + 1000*g.low.spread ≤ 1000*(g.low.c:ℝ) :=
    by exact_mod_cast hm
  have he := h.1
  rw [Jet.value, Jet.eval, div_le_iff₀ den_pos, Jet.raw, Nat.cast_one, mul_one] at he
  have hb := (abs_le.mp (linear_abs g.low hz)).1
  apply le_of_mul_le_mul_right _ den_pos
  linarith only [he, hm', hb, bias_real]

lemma Enclosure.Valid.low {g : Enclosure} {z t} (h : g.Valid z t)
    (hm : g.below = true) : t < 0.370 := by
  simp only [below, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at hm
  have hm' : 1000*(g.upper:ℝ)+1 ≤ 128370*(den:ℝ) := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_right _ den_pos.le
  rw [show (0.370:ℝ) = 37/100 by norm_num]
  linarith only [h.2,hm']

def EdgeRanges (t : Rows ℝ) : Prop :=
  ∀ i : Fin 28, t.emit i < (if i.val < 4 then 530 else 485 : ℕ) / (1000:ℝ)

set_option maxHeartbeats 700000 in
lemma Enclosed.not_forbidden {r z t} (h : Enclosed r z t)
    (hz : UnitOffsets z) (ht : EdgeRanges t) (hc : forbidden r = true) : False := by
  simp only [forbidden, Bool.or_eq_true] at hc
  rcases hc with (((((((((((((((p | p) | p) | p) | p) | p) | p) | p) | p) | p) | p) | p) | p) | p) | p) | p)
  · exact (not_le.mpr (ht 0)) ((h 0).high hz p)
  · exact (not_le.mpr (ht 1)) ((h 1).high hz p)
  · exact (not_le.mpr (ht 2)) ((h 2).high hz p)
  · exact (not_le.mpr (ht 3)) ((h 3).high hz p)
  · exact (not_le.mpr (ht 4)) ((h 4).high hz p)
  · exact (not_le.mpr (ht 5)) ((h 5).high hz p)
  · exact (not_le.mpr (ht 6)) ((h 6).high hz p)
  · exact (not_le.mpr (ht 7)) ((h 7).high hz p)
  · exact (not_le.mpr (ht 8)) ((h 8).high hz p)
  · exact (not_le.mpr (ht 9)) ((h 9).high hz p)
  · exact (not_le.mpr (ht 10)) ((h 10).high hz p)
  · exact (not_le.mpr (ht 11)) ((h 11).high hz p)
  · exact (not_le.mpr (ht 12)) ((h 12).high hz p)
  · exact (not_le.mpr (ht 13)) ((h 13).high hz p)
  · exact (not_le.mpr (ht 14)) ((h 14).high hz p)
  · exact (not_le.mpr (ht 15)) ((h 15).high hz p)

lemma Enclosed.all_below {r z t} (h : Enclosed r z t) (hc : allBelow r = true) :
    ∀ i, t.emit i < 0.370 := by
  simp only [allBelow, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := hc
  intro i
  apply (h i).low
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

end
end Sphere.Proofs.M729Work
