import OMAStatements.S_mo_244692
import Mathlib

namespace OMA.P_mo_244692
open OMA.S_mo_244692

/-- Integer coordinates `(4 x, 2 y)` of the nine vertices of the motif: two grid points, the
subdivision point between them, and the six subdivision points on the boundary of the square. -/
def q : Fin 9 → ℤ × ℤ := ![(1,1),(3,1),(2,1),(0,1),(4,1),(1,0),(1,2),(3,0),(3,2)]

/-- The point with integer coordinates `a`: `(a.1 / 4, a.2 / 2)`. -/
noncomputable def P (a : ℤ × ℤ) : Pt := ((a.1:ℝ)/4, (a.2:ℝ)/2)

noncomputable def p (v : Fin 9) : Pt := P (q v)

def pos (z : ℤ × ℤ) (v : Fin 9) : ℤ × ℤ := ((q v).1 + 4*z.1, (q v).2 + 2*z.2)

/-- Adjacency of the subdivided square grid in integer coordinates. -/
def H (a b : ℤ × ℤ) : Prop :=
  ((a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨ (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1))) ∧
    ((a.1 % 2 = 1 ∧ a.2 % 2 = 1) ∨ (b.1 % 2 = 1 ∧ b.2 % 2 = 1))

instance (a b : ℤ × ℤ) : Decidable (H a b) := by
  unfold H
  infer_instance

theorem H_mk (a1 a2 b1 b2 : ℤ)
    (h : ((a1 = b1 ∧ (a2 = b2 + 1 ∨ b2 = a2 + 1)) ∨ (a2 = b2 ∧ (a1 = b1 + 1 ∨ b1 = a1 + 1))) ∧
      ((a1 % 2 = 1 ∧ a2 % 2 = 1) ∨ (b1 % 2 = 1 ∧ b2 % 2 = 1))) : H (a1, a2) (b1, b2) := h

theorem H_symm {a b : ℤ × ℤ} (h : H a b) : H b a := by
  unfold H at *
  omega

theorem H_ne {a b : ℤ × ℤ} (h : H a b) : a ≠ b := by
  rintro rfl
  unfold H at h
  omega

/-- The motif. -/
def G0 : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun v w => H (q v) (q w)

theorem q_inj : ∀ v w : Fin 9, q v = q w → v = w := by decide

theorem adj0 (v w : Fin 9) : G0.Adj v w ↔ H (q v) (q w) := by
  simp only [G0, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact H_symm h
  · intro h
    exact ⟨fun e => H_ne h (by rw [e]), Or.inl h⟩

theorem P_inj : Function.Injective P := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [P, Prod.mk.injEq] at h
  obtain ⟨h1,h2⟩ := h
  have h1' : (a:ℝ) = c := by linarith
  have h2' : (b:ℝ) = d := by linarith
  exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')

theorem shift_p (z : ℤ × ℤ) (v : Fin 9) : shift z (p v) = P (pos z v) := by
  refine Prod.ext ?_ ?_ <;> simp [shift, p, P, pos] <;> ring

theorem pos_H (z : ℤ × ℤ) (v w : Fin 9) : H (pos z v) (pos z w) ↔ H (q v) (q w) := by
  simp only [H, pos]
  omega

theorem H_lift_aux (a b : ℤ × ℤ) (h : H a b) (ha : a.1 % 2 = 1 ∧ a.2 % 2 = 1) :
    ∃ (z : ℤ × ℤ) (v w : Fin 9), H (q v) (q w) ∧ a = pos z v ∧ b = pos z w := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [H] at h
  simp only at ha
  obtain ⟨hd, -⟩ := h
  have e0 : q 0 = (1,1) := rfl
  have e1 : q 1 = (3,1) := rfl
  have e2 : q 2 = (2,1) := rfl
  have e3 : q 3 = (0,1) := rfl
  have e4 : q 4 = (4,1) := rfl
  have e5 : q 5 = (1,0) := rfl
  have e6 : q 6 = (1,2) := rfl
  have e7 : q 7 = (3,0) := rfl
  have e8 : q 8 = (3,2) := rfl
  have hr : a1 % 4 = 1 ∨ a1 % 4 = 3 := by omega
  rcases hr with hr | hr
  · rcases hd with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 0, 5, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e0, e5] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 0, 6, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e0, e6] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 0, 3, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e0, e3] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 0, 2, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e0, e2] <;> omega
  · rcases hd with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 1, 7, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e1, e7] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 1, 8, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e1, e8] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 1, 2, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e1, e2] <;> omega
    · refine ⟨(a1 / 4, (a2 - 1) / 2), 1, 4, by decide, ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> simp only [pos, e1, e4] <;> omega

theorem H_lift (a b : ℤ × ℤ) (h : H a b) :
    ∃ (z : ℤ × ℤ) (v w : Fin 9), H (q v) (q w) ∧ a = pos z v ∧ b = pos z w := by
  have h' := h
  unfold H at h'
  rcases h'.2 with ha | hb
  · exact H_lift_aux a b h ha
  · obtain ⟨z, v, w, hvw, e1, e2⟩ := H_lift_aux b a (H_symm h) hb
    exact ⟨z, w, v, H_symm hvw, e2, e1⟩

/-- The periodic graph of the example: the subdivided square grid. -/
noncomputable abbrev G : SimpleGraph Pt := periodic G0 p

theorem G_adj (x y : Pt) : G.Adj x y ↔ ∃ a b : ℤ × ℤ, H a b ∧ x = P a ∧ y = P b := by
  simp only [periodic, SimpleGraph.fromRel_adj, shift_p, adj0]
  constructor
  · rintro ⟨_, ⟨z, v, w, h, hx, hy⟩ | ⟨z, v, w, h, hx, hy⟩⟩
    · exact ⟨_, _, (pos_H z v w).2 h, hx, hy⟩
    · exact ⟨_, _, H_symm ((pos_H z v w).2 h), hy, hx⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    refine ⟨fun e => H_ne h (P_inj e), Or.inl ?_⟩
    obtain ⟨z, v, w, hvw, rfl, rfl⟩ := H_lift a b h
    exact ⟨z, v, w, hvw, rfl, rfl⟩

theorem G_adj_P (a b : ℤ × ℤ) : G.Adj (P a) (P b) ↔ H a b := by
  rw [G_adj]
  constructor
  · rintro ⟨a', b', h, e1, e2⟩
    rw [P_inj e1, P_inj e2]
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

/-! ### The automorphism -/

def rot (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, a.1)

def rot' (a : ℤ × ℤ) : ℤ × ℤ := (a.2, -a.1)

theorem H_rot {a b : ℤ × ℤ} (h : H a b) : H (rot a) (rot b) := by
  simp only [H, rot] at *
  omega

theorem H_rot' {a b : ℤ × ℤ} (h : H a b) : H (rot' a) (rot' b) := by
  simp only [H, rot'] at *
  omega

/-- The linear map `(x, y) ↦ (-y / 2, 2 x)`. -/
noncomputable def σ : Pt ≃ Pt where
  toFun x := (-x.2 / 2, 2 * x.1)
  invFun x := (x.2 / 2, -(2 * x.1))
  left_inv x := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem σ_P (a : ℤ × ℤ) : σ (P a) = P (rot a) := by
  refine Prod.ext ?_ ?_ <;> simp [σ, P, rot] <;> ring

theorem σ_symm_P (a : ℤ × ℤ) : σ.symm (P a) = P (rot' a) := by
  refine Prod.ext ?_ ?_ <;> simp [σ, P, rot'] <;> ring

theorem σ_adj (x y : Pt) (h : G.Adj x y) : G.Adj (σ x) (σ y) := by
  rw [G_adj] at h
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  rw [σ_P, σ_P, G_adj_P]
  exact H_rot hab

theorem σ_symm_adj (x y : Pt) (h : G.Adj x y) : G.Adj (σ.symm x) (σ.symm y) := by
  rw [G_adj] at h
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  rw [σ_symm_P, σ_symm_P, G_adj_P]
  exact H_rot' hab

/-- The automorphism of the example. -/
noncomputable def φ : G ≃g G where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have h2 := σ_symm_adj _ _ h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
    · exact σ_adj x y

theorem φ_P (a : ℤ × ℤ) : φ (P a) = P (rot a) := σ_P a

/-! ### Connectedness -/

theorem adj_cell (z : ℤ × ℤ) (v w : Fin 9) (h : H (q v) (q w)) :
    G.Adj (P (pos z v)) (P (pos z w)) :=
  (G_adj_P _ _).2 ((pos_H z v w).2 h)

theorem reach_centre (z : ℤ × ℤ) (v : Fin 9) : G.Reachable (P (pos z v)) (P (pos z 0)) := by
  have key : ∀ v : Fin 9, H (q v) (q 0) ∨ H (q v) (q 1) ∨ v = 0 ∨ v = 1 := by decide
  have r1 : G.Reachable (P (pos z 1)) (P (pos z 0)) :=
    (adj_cell z 1 2 (by decide)).reachable.trans (adj_cell z 2 0 (by decide)).reachable
  rcases key v with h | h | rfl | rfl
  · exact (adj_cell z v 0 h).reachable
  · exact (adj_cell z v 1 h).reachable.trans r1
  · exact SimpleGraph.Reachable.refl _
  · exact r1

theorem step1 (a b : ℤ) : G.Reachable (P (pos (a, b) 0)) (P (pos (a + 1, b) 0)) := by
  have h1 := reach_centre (a, b) 4
  have h2 := reach_centre (a + 1, b) 3
  have e : pos (a + 1, b) 3 = pos (a, b) 4 := by
    have e3 : q 3 = (0,1) := rfl
    have e4 : q 4 = (4,1) := rfl
    refine Prod.ext ?_ ?_ <;> simp only [pos, e3, e4] <;> omega
  rw [e] at h2
  exact h1.symm.trans h2

theorem step2 (a b : ℤ) : G.Reachable (P (pos (a, b) 0)) (P (pos (a, b + 1) 0)) := by
  have h1 := reach_centre (a, b) 6
  have h2 := reach_centre (a, b + 1) 5
  have e : pos (a, b + 1) 5 = pos (a, b) 6 := by
    have e5 : q 5 = (1,0) := rfl
    have e6 : q 6 = (1,2) := rfl
    refine Prod.ext ?_ ?_ <;> simp only [pos, e5, e6] <;> omega
  rw [e] at h2
  exact h1.symm.trans h2

theorem reach_row (b a : ℤ) : G.Reachable (P (pos (0, b) 0)) (P (pos (a, b) 0)) := by
  refine Int.induction_on a ?_ ?_ ?_
  · exact SimpleGraph.Reachable.refl _
  · intro i ih
    exact ih.trans (step1 _ _)
  · intro i ih
    have h := step1 (-(i:ℤ) - 1) b
    rw [sub_add_cancel] at h
    exact ih.trans h.symm

theorem reach_col (b : ℤ) : G.Reachable (P (pos (0, 0) 0)) (P (pos (0, b) 0)) := by
  refine Int.induction_on b ?_ ?_ ?_
  · exact SimpleGraph.Reachable.refl _
  · intro i ih
    exact ih.trans (step2 _ _)
  · intro i ih
    have h := step2 0 (-(i:ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.symm

theorem reach_origin (z : ℤ × ℤ) (v : Fin 9) :
    G.Reachable (P (pos (0, 0) 0)) (P (pos z v)) := by
  obtain ⟨a, b⟩ := z
  exact ((reach_col b).trans (reach_row b a)).trans (reach_centre (a, b) v).symm

theorem connected : ConnectedOnVertices G0 p := by
  intro z z' v v'
  rw [shift_p, shift_p]
  exact (reach_origin z v).symm.trans (reach_origin z' v')

/-! ### The embedding -/

theorem q_bounds : ∀ i : Fin 9, 0 ≤ (q i).1 ∧ (q i).1 ≤ 4 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 2 := by
  decide

theorem seg_coords {u w x : Pt} (hx : x ∈ openSegment ℝ u w) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.1 = (1 - t) * u.1 + t * w.1 ∧ x.2 = (1 - t) * u.2 + t * w.2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have ha' : a = 1 - b := by linarith
  subst ha'
  exact ⟨b, hb, by linarith, by simp, by simp⟩

/-- A point of an open edge segment lies strictly inside a unit segment of the integer grid
(in the coordinates `(4 x, 2 y)`), vertical or horizontal, with lower or left end `(m1, m2)`. -/
theorem segH (a b : ℤ × ℤ) (h : H a b) {x : Pt} (hx : x ∈ openSegment ℝ (P a) (P b)) :
    ∃ m1 m2 : ℤ,
      (4 * x.1 = m1 ∧ (m2:ℝ) < 2 * x.2 ∧ 2 * x.2 < m2 + 1 ∧ m1 % 2 = 1 ∧
        ((a = (m1, m2) ∧ b = (m1, m2 + 1)) ∨ (b = (m1, m2) ∧ a = (m1, m2 + 1)))) ∨
      (2 * x.2 = m2 ∧ (m1:ℝ) < 4 * x.1 ∧ 4 * x.1 < m1 + 1 ∧ m2 % 2 = 1 ∧
        ((a = (m1, m2) ∧ b = (m1 + 1, m2)) ∨ (b = (m1, m2) ∧ a = (m1 + 1, m2)))) := by
  obtain ⟨t, t0, t1, e1, e2⟩ := seg_coords hx
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [P] at e1 e2
  simp only [H] at h
  obtain ⟨hd, hpar⟩ := h
  rcases hd with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have r1 : (a1:ℝ) = b1 := by exact_mod_cast h1
    have r2 : (a2:ℝ) = b2 + 1 := by exact_mod_cast h2
    rw [r1] at e1
    rw [r2] at e2
    refine ⟨b1, b2, Or.inl ⟨?_, ?_, ?_, by omega, Or.inr ⟨rfl, Prod.ext h1 h2⟩⟩⟩
    · rw [e1]; ring
    · rw [e2]; linarith
    · rw [e2]; linarith
  · have r1 : (a1:ℝ) = b1 := by exact_mod_cast h1
    have r2 : (b2:ℝ) = a2 + 1 := by exact_mod_cast h2
    rw [r1] at e1
    rw [r2] at e2
    refine ⟨a1, a2, Or.inl ⟨?_, ?_, ?_, by omega, Or.inl ⟨rfl, Prod.ext h1.symm h2⟩⟩⟩
    · rw [e1, r1]; ring
    · rw [e2]; linarith
    · rw [e2]; linarith
  · have r1 : (a2:ℝ) = b2 := by exact_mod_cast h1
    have r2 : (a1:ℝ) = b1 + 1 := by exact_mod_cast h2
    rw [r1] at e2
    rw [r2] at e1
    refine ⟨b1, b2, Or.inr ⟨?_, ?_, ?_, by omega, Or.inr ⟨rfl, Prod.ext h2 h1⟩⟩⟩
    · rw [e2]; ring
    · rw [e1]; linarith
    · rw [e1]; linarith
  · have r1 : (a2:ℝ) = b2 := by exact_mod_cast h1
    have r2 : (b1:ℝ) = a1 + 1 := by exact_mod_cast h2
    rw [r1] at e2
    rw [r2] at e1
    refine ⟨a1, a2, Or.inr ⟨?_, ?_, ?_, by omega, Or.inl ⟨rfl, Prod.ext h2 h1.symm⟩⟩⟩
    · rw [e2, r1]; ring
    · rw [e1]; linarith
    · rw [e1]; linarith

theorem seg_same (a b a' b' : ℤ × ℤ) (h : H a b) (h' : H a' b') {x : Pt}
    (hx : x ∈ openSegment ℝ (P a) (P b)) (hx' : x ∈ openSegment ℝ (P a') (P b')) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  obtain ⟨m1, m2, ⟨c1, c2, c3, -, hor⟩ | ⟨c1, c2, c3, -, hor⟩⟩ := segH a b h hx <;>
    obtain ⟨n1, n2, ⟨d1, d2, d3, -, hor'⟩ | ⟨d1, d2, d3, -, hor'⟩⟩ := segH a' b' h' hx'
  · have i1 : m1 = n1 := by exact_mod_cast (by linarith : (m1:ℝ) = n1)
    have i2 : m2 < n2 + 1 := by exact_mod_cast (by linarith : (m2:ℝ) < n2 + 1)
    have i3 : n2 < m2 + 1 := by exact_mod_cast (by linarith : (n2:ℝ) < m2 + 1)
    have i4 : m2 = n2 := by omega
    subst i1 i4
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · exfalso
    have i2 : n1 < m1 := by exact_mod_cast (by linarith : (n1:ℝ) < m1)
    have i3 : m1 < n1 + 1 := by exact_mod_cast (by linarith : (m1:ℝ) < n1 + 1)
    omega
  · exfalso
    have i2 : m1 < n1 := by exact_mod_cast (by linarith : (m1:ℝ) < n1)
    have i3 : n1 < m1 + 1 := by exact_mod_cast (by linarith : (n1:ℝ) < m1 + 1)
    omega
  · have i1 : m2 = n2 := by exact_mod_cast (by linarith : (m2:ℝ) = n2)
    have i2 : m1 < n1 + 1 := by exact_mod_cast (by linarith : (m1:ℝ) < n1 + 1)
    have i3 : n1 < m1 + 1 := by exact_mod_cast (by linarith : (n1:ℝ) < m1 + 1)
    have i4 : m1 = n1 := by omega
    subst i1 i4
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem seg_interior (v w : Fin 9) (h : H (q v) (q w)) :
    openSegment ℝ (p v) (p w) ⊆ openSquare := by
  intro x hx
  have bv := q_bounds v
  have bw := q_bounds w
  change 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1
  obtain ⟨m1, m2, ⟨c1, c2, c3, par, hor⟩ | ⟨c1, c2, c3, par, hor⟩⟩ := segH _ _ h hx
  · have k : 1 ≤ m1 ∧ m1 ≤ 3 ∧ 0 ≤ m2 ∧ m2 + 1 ≤ 2 := by
      rcases hor with ⟨e, e'⟩ | ⟨e, e'⟩
      · have f1 : (q v).1 = m1 := congrArg Prod.fst e
        have f2 : (q v).2 = m2 := congrArg Prod.snd e
        have f3 : (q w).2 = m2 + 1 := congrArg Prod.snd e'
        omega
      · have f1 : (q w).1 = m1 := congrArg Prod.fst e
        have f2 : (q w).2 = m2 := congrArg Prod.snd e
        have f3 : (q v).2 = m2 + 1 := congrArg Prod.snd e'
        omega
    have k1 : (1:ℝ) ≤ m1 := by exact_mod_cast k.1
    have k2 : (m1:ℝ) ≤ 3 := by exact_mod_cast k.2.1
    have k3 : (0:ℝ) ≤ m2 := by exact_mod_cast k.2.2.1
    have k4 : (m2:ℝ) + 1 ≤ 2 := by exact_mod_cast k.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have k : 1 ≤ m2 ∧ m2 ≤ 1 ∧ 0 ≤ m1 ∧ m1 + 1 ≤ 4 := by
      rcases hor with ⟨e, e'⟩ | ⟨e, e'⟩
      · have f1 : (q v).1 = m1 := congrArg Prod.fst e
        have f2 : (q v).2 = m2 := congrArg Prod.snd e
        have f3 : (q w).1 = m1 + 1 := congrArg Prod.fst e'
        omega
      · have f1 : (q w).1 = m1 := congrArg Prod.fst e
        have f2 : (q w).2 = m2 := congrArg Prod.snd e
        have f3 : (q v).1 = m1 + 1 := congrArg Prod.fst e'
        omega
    have k1 : (1:ℝ) ≤ m2 := by exact_mod_cast k.1
    have k2 : (m2:ℝ) ≤ 1 := by exact_mod_cast k.2.1
    have k3 : (0:ℝ) ≤ m1 := by exact_mod_cast k.2.2.1
    have k4 : (m1:ℝ) + 1 ≤ 4 := by exact_mod_cast k.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem seg_vertex (u v w : Fin 9) (h : H (q v) (q w)) : p u ∉ openSegment ℝ (p v) (p w) := by
  intro hx
  obtain ⟨m1, m2, ⟨c1, c2, c3, -, -⟩ | ⟨c1, c2, c3, -, -⟩⟩ := segH _ _ h hx
  · simp only [p, P] at c2 c3
    have i2 : m2 < (q u).2 := by exact_mod_cast (by linarith : (m2:ℝ) < (q u).2)
    have i3 : (q u).2 < m2 + 1 := by exact_mod_cast (by linarith : ((q u).2:ℝ) < m2 + 1)
    omega
  · simp only [p, P] at c2 c3
    have i2 : m1 < (q u).1 := by exact_mod_cast (by linarith : (m1:ℝ) < (q u).1)
    have i3 : (q u).1 < m1 + 1 := by exact_mod_cast (by linarith : ((q u).1:ℝ) < m1 + 1)
    omega

theorem embedded : Embedded G0 p where
  inj := fun a b h => q_inj a b (P_inj h)
  mem := fun v => by
    obtain ⟨b1, b2, b3, b4⟩ := q_bounds v
    have c1 : (0:ℝ) ≤ ((q v).1:ℝ) := by exact_mod_cast b1
    have c2 : ((q v).1:ℝ) ≤ 4 := by exact_mod_cast b2
    have c3 : (0:ℝ) ≤ ((q v).2:ℝ) := by exact_mod_cast b3
    have c4 : ((q v).2:ℝ) ≤ 2 := by exact_mod_cast b4
    change 0 ≤ ((q v).1:ℝ)/4 ∧ ((q v).1:ℝ)/4 ≤ 1 ∧ 0 ≤ ((q v).2:ℝ)/2 ∧ ((q v).2:ℝ)/2 ≤ 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  edge_interior := fun v w h => seg_interior v w ((adj0 v w).1 h)
  vertex_off_edge := fun u v w h => seg_vertex u v w ((adj0 v w).1 h)
  edges_disjoint := fun v w v' w' h h' hne => by
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    rcases seg_same _ _ _ _ ((adj0 v w).1 h) ((adj0 v' w').1 h') hx hx' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [q_inj _ _ e1, q_inj _ _ e2]
    · rw [q_inj _ _ e1, q_inj _ _ e2]
      exact Sym2.eq_swap

/-! ### No twins -/

/-- `a` is a vertex: not both coordinates even. -/
def V (a : ℤ × ℤ) : Prop := ¬ (a.1 % 2 = 0 ∧ a.2 % 2 = 0)

/-- `a` is a grid point (degree four): both coordinates odd. -/
def OO (a : ℤ × ℤ) : Prop := a.1 % 2 = 1 ∧ a.2 % 2 = 1

theorem pos_V (z : ℤ × ℤ) (v : Fin 9) : V (pos z v) := by
  have key : ∀ v : Fin 9, ¬ ((q v).1 % 2 = 0 ∧ (q v).2 % 2 = 0) := by decide
  have := key v
  simp only [V, pos]
  omega

/-- Every vertex has two neighbours that determine it; they are grid points if it is not. -/
theorem nb2 (a : ℤ × ℤ) (ha : V a) : ∃ n1 n2 : ℤ × ℤ, H a n1 ∧ H a n2 ∧
    (¬ OO a → OO n1 ∧ OO n2) ∧ ∀ b, H b n1 → H b n2 → b = a := by
  obtain ⟨a1, a2⟩ := a
  simp only [V] at ha
  by_cases h2 : a2 % 2 = 1
  · refine ⟨(a1 + 1, a2), (a1 - 1, a2), ?_, ?_, ?_, ?_⟩
    · exact H_mk _ _ _ _ (by omega)
    · exact H_mk _ _ _ _ (by omega)
    · simp only [OO]; omega
    · rintro ⟨b1, b2⟩ k1 k2
      simp only [H] at k1 k2
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · refine ⟨(a1, a2 + 1), (a1, a2 - 1), ?_, ?_, ?_, ?_⟩
    · exact H_mk _ _ _ _ (by omega)
    · exact H_mk _ _ _ _ (by omega)
    · simp only [OO]; omega
    · rintro ⟨b1, b2⟩ k1 k2
      simp only [H] at k1 k2
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem twinFree : TwinFree G0 p := by
  intro z z' v v' hyp
  rw [shift_p, shift_p] at *
  obtain ⟨n1, n2, h1, h2, -, huniq⟩ := nb2 _ (pos_V z v)
  have k1 := (G_adj_P _ _).1 ((hyp (P n1)).1 ((G_adj_P _ _).2 h1))
  have k2 := (G_adj_P _ _).1 ((hyp (P n2)).1 ((G_adj_P _ _).2 h2))
  rw [huniq _ k1 k2]

/-! ### No automorphism of finite support -/

theorem img_exists (ψ : G ≃g G) (a : ℤ × ℤ) (ha : V a) : ∃ b, ψ (P a) = P b := by
  obtain ⟨n1, -, h1, -, -, -⟩ := nb2 a ha
  have h := ψ.map_rel_iff.2 ((G_adj_P _ _).2 h1)
  rw [G_adj] at h
  obtain ⟨b, -, -, e, -⟩ := h
  exact ⟨b, e⟩

theorem edge_img (ψ : G ≃g G) {a n b c : ℤ × ℤ} (h : H a n) (hb : ψ (P a) = P b)
    (hc : ψ (P n) = P c) : H b c := by
  have h' := ψ.map_rel_iff.2 ((G_adj_P _ _).2 h)
  rw [hb, hc, G_adj_P] at h'
  exact h'

theorem img_ne (ψ : G ≃g G) {a n b c : ℤ × ℤ} (h : a ≠ n) (hb : ψ (P a) = P b)
    (hc : ψ (P n) = P c) : ¬ (b.1 = c.1 ∧ b.2 = c.2) := by
  rintro ⟨e1, e2⟩
  have e : b = c := Prod.ext e1 e2
  rw [e, ← hc] at hb
  exact h (P_inj (ψ.injective hb))

theorem OO_V {a : ℤ × ℤ} (h : OO a) : V a := by
  simp only [OO, V] at *
  omega

theorem OO_img (ψ : G ≃g G) (a : ℤ × ℤ) (ha : OO a) : ∃ b, ψ (P a) = P b ∧ OO b := by
  obtain ⟨b, hb⟩ := img_exists ψ a (OO_V ha)
  refine ⟨b, hb, ?_⟩
  obtain ⟨a1, a2⟩ := a
  simp only [OO] at ha
  have v1 : V (a1 + 1, a2) := by simp only [V]; omega
  have v2 : V (a1 - 1, a2) := by simp only [V]; omega
  have v3 : V (a1, a2 + 1) := by simp only [V]; omega
  obtain ⟨c1, hc1⟩ := img_exists ψ _ v1
  obtain ⟨c2, hc2⟩ := img_exists ψ _ v2
  obtain ⟨c3, hc3⟩ := img_exists ψ _ v3
  have k1 : H b c1 := edge_img ψ (H_mk _ _ _ _ (by omega)) hb hc1
  have k2 : H b c2 := edge_img ψ (H_mk _ _ _ _ (by omega)) hb hc2
  have k3 : H b c3 := edge_img ψ (H_mk _ _ _ _ (by omega)) hb hc3
  have d12 := img_ne ψ (a := (a1 + 1, a2)) (n := (a1 - 1, a2))
    (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) hc1 hc2
  have d13 := img_ne ψ (a := (a1 + 1, a2)) (n := (a1, a2 + 1))
    (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) hc1 hc3
  have d23 := img_ne ψ (a := (a1 - 1, a2)) (n := (a1, a2 + 1))
    (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) hc2 hc3
  simp only [H] at k1 k2 k3
  simp only [OO]
  omega

theorem fixed_of_OO (ψ : G ≃g G) (hfix : ∀ a, OO a → ψ (P a) = P a) (a : ℤ × ℤ) (ha : V a) :
    ψ (P a) = P a := by
  by_cases hoo : OO a
  · exact hfix a hoo
  obtain ⟨n1, n2, h1, h2, hn, huniq⟩ := nb2 a ha
  obtain ⟨o1, o2⟩ := hn hoo
  obtain ⟨b, hb⟩ := img_exists ψ a ha
  have k1 := edge_img ψ h1 hb (hfix n1 o1)
  have k2 := edge_img ψ h2 hb (hfix n2 o2)
  rw [hb, huniq b k1 k2]

theorem rigid : Rigid G0 p := by
  intro ψ hfin z v
  rw [shift_p]
  have hfix : ∀ a, OO a → ψ (P a) = P a := by
    by_contra hcon
    simp only [not_forall] at hcon
    obtain ⟨a0, ha0, hm0⟩ := hcon
    have hT : {a : ℤ × ℤ | OO a ∧ ψ (P a) ≠ P a}.Finite := by
      refine (hfin.preimage (f := P) P_inj.injOn).subset ?_
      rintro a ⟨hoo, hm⟩
      refine ⟨?_, hm⟩
      obtain ⟨n1, -, h1, -, -, -⟩ := nb2 a (OO_V hoo)
      obtain ⟨z, v, w, -, e, -⟩ := H_lift a n1 h1
      exact ⟨z, v, by rw [shift_p, e]⟩
    obtain ⟨a, haT, hmax⟩ := hT.toFinset.exists_max_image (fun a => a.1 + a.2)
      ⟨a0, hT.mem_toFinset.2 ⟨ha0, hm0⟩⟩
    obtain ⟨hoo, hmoved⟩ := hT.mem_toFinset.1 haT
    have hbig : ∀ g : ℤ × ℤ, OO g → a.1 + a.2 < g.1 + g.2 → ψ (P g) = P g := by
      intro g hg hlt
      by_contra hne
      have := hmax g (hT.mem_toFinset.2 ⟨hg, hne⟩)
      omega
    obtain ⟨b, hb, hbo⟩ := OO_img ψ a hoo
    obtain ⟨a1, a2⟩ := a
    simp only [OO] at hoo
    dsimp only at hbig
    have f1 := hbig (a1 + 2, a2) (by simp only [OO]; omega) (by dsimp only; omega)
    have f2 := hbig (a1, a2 + 2) (by simp only [OO]; omega) (by dsimp only; omega)
    have f3 := hbig (a1 + 2, a2 + 2) (by simp only [OO]; omega) (by dsimp only; omega)
    have v1 : V (a1 + 1, a2) := by simp only [V]; omega
    have v2 : V (a1, a2 + 1) := by simp only [V]; omega
    obtain ⟨c1, hc1⟩ := img_exists ψ _ v1
    obtain ⟨c2, hc2⟩ := img_exists ψ _ v2
    have k1 : H b c1 := edge_img ψ (H_mk _ _ _ _ (by omega)) hb hc1
    have k2 : H c1 (a1 + 2, a2) := edge_img ψ (H_mk _ _ _ _ (by omega)) hc1 f1
    have k3 : H b c2 := edge_img ψ (H_mk _ _ _ _ (by omega)) hb hc2
    have k4 : H c2 (a1, a2 + 2) := edge_img ψ (H_mk _ _ _ _ (by omega)) hc2 f2
    have d1 := img_ne ψ (a := (a1, a2)) (n := (a1 + 2, a2))
      (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) hb f1
    have d2 := img_ne ψ (a := (a1, a2)) (n := (a1, a2 + 2))
      (fun e => by have := congrArg Prod.snd e; dsimp only at this; omega) hb f2
    have d3 := img_ne ψ (a := (a1, a2)) (n := (a1 + 2, a2 + 2))
      (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) hb f3
    have d0 : ¬ (b.1 = a1 ∧ b.2 = a2) := by
      rintro ⟨e1, e2⟩
      have e : b = (a1, a2) := Prod.ext e1 e2
      rw [e] at hb
      exact hmoved hb
    simp only [H] at k1 k2 k3 k4
    simp only [OO] at hbo
    dsimp only at d1 d2 d3
    omega
  exact fixed_of_OO ψ hfix _ (pos_V z v)

/-! ### The colouring is not permuted -/

theorem no_rho : ¬ ∃ ρ : Equiv.Perm G0.edgeSet,
    ∀ (e e' : G0.edgeSet) (z z' : ℤ × ℤ),
      (copy p z (e : Sym2 (Fin 9))).map φ = copy p z' (e' : Sym2 (Fin 9)) → ρ e = e' := by
  rintro ⟨ρ, hρ⟩
  have m1 : s((0 : Fin 9), 2) ∈ G0.edgeSet := (adj0 0 2).2 (by decide)
  have m2 : s((1 : Fin 9), 8) ∈ G0.edgeSet := (adj0 1 8).2 (by decide)
  have m3 : s((0 : Fin 9), 6) ∈ G0.edgeSet := (adj0 0 6).2 (by decide)
  have a1 := hρ ⟨_, m1⟩ ⟨_, m2⟩ 0 (-1, 0) (by
    change s(φ (shift 0 (p 0)), φ (shift 0 (p 2))) =
      s(shift (-1, 0) (p 1), shift (-1, 0) (p 8))
    rw [shift_p, shift_p, shift_p, shift_p, φ_P, φ_P]
    have k1 : rot (pos 0 0) = pos (-1, 0) 1 := by decide
    have k2 : rot (pos 0 2) = pos (-1, 0) 8 := by decide
    rw [k1, k2])
  have a2 := hρ ⟨_, m1⟩ ⟨_, m3⟩ (0, 1) (-1, 0) (by
    change s(φ (shift (0, 1) (p 0)), φ (shift (0, 1) (p 2))) =
      s(shift (-1, 0) (p 0), shift (-1, 0) (p 6))
    rw [shift_p, shift_p, shift_p, shift_p, φ_P, φ_P]
    have k1 : rot (pos (0, 1) 0) = pos (-1, 0) 0 := by decide
    have k2 : rot (pos (0, 1) 2) = pos (-1, 0) 6 := by decide
    rw [k1, k2])
  have e := a1.symm.trans a2
  have e' : s((1 : Fin 9), 8) = s((0 : Fin 9), 6) := congrArg Subtype.val e
  revert e'
  decide

end OMA.P_mo_244692

theorem OMA.solution : type_of% @OMA.S_mo_244692.main :=
  ⟨9, OMA.P_mo_244692.G0, OMA.P_mo_244692.p, OMA.P_mo_244692.embedded,
    OMA.P_mo_244692.connected, OMA.P_mo_244692.twinFree, OMA.P_mo_244692.rigid,
    OMA.P_mo_244692.φ, OMA.P_mo_244692.no_rho⟩
