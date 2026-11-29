import OMAStatements.S_mo_244692
import Mathlib

namespace OMA.P_mo_244692
open OMA.S_mo_244692

/-- Four times the positions of the seven vertices of the motif: the centre of the square,
the four midpoints of its sides and two leaves inside. -/
def q : Fin 7 → ℤ × ℤ := ![(2,2),(0,2),(4,2),(2,0),(2,4),(1,1),(3,1)]

/-- The point with quarter-integer coordinates `a / 4`. -/
noncomputable def P (a : ℤ × ℤ) : Pt := ((a.1:ℝ)/4, (a.2:ℝ)/4)

noncomputable def p (v : Fin 7) : Pt := P (q v)

def pos (z : ℤ × ℤ) (v : Fin 7) : ℤ × ℤ := ((q v).1 + 4*z.1, (q v).2 + 4*z.2)

/-- The motif: a star with centre `0`. -/
def G0 : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a _ => a = 0

theorem P_inj : Function.Injective P := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [P, Prod.mk.injEq] at h
  obtain ⟨h1,h2⟩ := h
  have h1' : (a:ℝ) = c := by linarith
  have h2' : (b:ℝ) = d := by linarith
  exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')

theorem shift_p (z : ℤ × ℤ) (v : Fin 7) : shift z (p v) = P (pos z v) := by
  refine Prod.ext ?_ ?_ <;> simp [shift, p, P, pos] <;> ring

theorem adj0 (v w : Fin 7) : G0.Adj v w ↔ v ≠ w ∧ (v = 0 ∨ w = 0) := by
  simp [G0, SimpleGraph.fromRel_adj]

theorem pos_same (z : ℤ × ℤ) (v w : Fin 7) (h : pos z v = pos z w) : v = w := by
  obtain ⟨z1, z2⟩ := z
  simp only [pos, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (q v).1 = (q w).1 := by omega
  have h2' : (q v).2 = (q w).2 := by omega
  revert h1' h2'
  clear h1 h2
  revert v w
  decide

theorem pos_u1 (z : ℤ × ℤ) (v : Fin 7) (h : pos z v = (1,1)) : z = 0 ∧ v = 5 := by
  obtain ⟨z1, z2⟩ := z
  simp only [pos, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hq : ∀ v : Fin 7, ((q v).1 = 1 ∧ (q v).2 = 1 ∧ v = 5) ∨
      ((q v).1 % 4 ≠ 1 ∧ 0 ≤ (q v).1 ∧ (q v).1 ≤ 4) ∨ ((q v).2 % 4 ≠ 1 ∧ 0 ≤ (q v).2 ∧ (q v).2 ≤ 4) := by
    decide
  rcases hq v with ⟨a, b, c⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
  · refine ⟨?_, c⟩
    have e1 : z1 = 0 := by omega
    have e2 : z2 = 0 := by omega
    subst e1 e2
    rfl
  · omega
  · omega

theorem pos_u2 (z : ℤ × ℤ) (v : Fin 7) (h : pos z v = (3,1)) : z = 0 ∧ v = 6 := by
  obtain ⟨z1, z2⟩ := z
  simp only [pos, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hq : ∀ v : Fin 7, ((q v).1 = 3 ∧ (q v).2 = 1 ∧ v = 6) ∨
      ((q v).1 % 4 ≠ 3 ∧ 0 ≤ (q v).1 ∧ (q v).1 ≤ 4) ∨ ((q v).2 % 4 ≠ 1 ∧ 0 ≤ (q v).2 ∧ (q v).2 ≤ 4) := by
    decide
  rcases hq v with ⟨a, b, c⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
  · refine ⟨?_, c⟩
    have e1 : z1 = 0 := by omega
    have e2 : z2 = 0 := by omega
    subst e1 e2
    rfl
  · omega
  · omega

/-- The periodic graph of the example. -/
noncomputable abbrev G : SimpleGraph Pt := periodic G0 p

theorem G_adj (x y : Pt) : G.Adj x y ↔
    x ≠ y ∧ ∃ (z : ℤ × ℤ) (v w : Fin 7), G0.Adj v w ∧ x = P (pos z v) ∧ y = P (pos z w) := by
  simp only [periodic, SimpleGraph.fromRel_adj, shift_p]
  constructor
  · rintro ⟨hne, ⟨z, v, w, h, hx, hy⟩ | ⟨z, v, w, h, hx, hy⟩⟩
    · exact ⟨hne, z, v, w, h, hx, hy⟩
    · exact ⟨hne, z, w, v, h.symm, hy, hx⟩
  · rintro ⟨hne, z, v, w, h, hx, hy⟩
    exact ⟨hne, Or.inl ⟨z, v, w, h, hx, hy⟩⟩

theorem G_adj_mk (z : ℤ × ℤ) (v w : Fin 7) (h : G0.Adj v w) :
    G.Adj (P (pos z v)) (P (pos z w)) := by
  rw [G_adj]
  refine ⟨?_, z, v, w, h, rfl, rfl⟩
  intro e
  exact h.ne (pos_same z v w (P_inj e))

theorem nb_u1 (y : Pt) (h : G.Adj (P (1,1)) y) : y = P (2,2) := by
  rw [G_adj] at h
  obtain ⟨_, z, v, w, hadj, h1, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := pos_u1 z v (P_inj h1).symm
  rw [adj0] at hadj
  have hw : w = 0 := by
    rcases hadj.2 with h | h
    · exact absurd h (by decide)
    · exact h
  subst hw
  rfl

theorem nb_u2 (y : Pt) (h : G.Adj (P (3,1)) y) : y = P (2,2) := by
  rw [G_adj] at h
  obtain ⟨_, z, v, w, hadj, h1, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := pos_u2 z v (P_inj h1).symm
  rw [adj0] at hadj
  have hw : w = 0 := by
    rcases hadj.2 with h | h
    · exact absurd h (by decide)
    · exact h
  subst hw
  rfl

theorem adj_c_u1 : G.Adj (P (2,2)) (P (1,1)) :=
  G_adj_mk 0 0 5 ((adj0 0 5).2 (by decide))

theorem adj_c_u2 : G.Adj (P (2,2)) (P (3,1)) :=
  G_adj_mk 0 0 6 ((adj0 0 6).2 (by decide))

/-- The swap of the two leaves in the cell at the origin. -/
noncomputable def σ : Pt ≃ Pt := Equiv.swap (P (1,1)) (P (3,1))

theorem σ_c : σ (P (2,2)) = P (2,2) :=
  Equiv.swap_apply_of_ne_of_ne (P_inj.ne (by decide)) (P_inj.ne (by decide))

theorem σ_u1 : σ (P (1,1)) = P (3,1) := Equiv.swap_apply_left _ _

theorem σ_u2 : σ (P (3,1)) = P (1,1) := Equiv.swap_apply_right _ _

theorem σ_adj (x y : Pt) (h : G.Adj x y) : G.Adj (σ x) (σ y) := by
  by_cases hx1 : x = P (1,1)
  · subst hx1
    rw [nb_u1 y h, σ_c, σ_u1]
    exact adj_c_u2.symm
  by_cases hx2 : x = P (3,1)
  · subst hx2
    rw [nb_u2 y h, σ_c, σ_u2]
    exact adj_c_u1.symm
  by_cases hy1 : y = P (1,1)
  · subst hy1
    rw [nb_u1 x h.symm, σ_c, σ_u1]
    exact adj_c_u2
  by_cases hy2 : y = P (3,1)
  · subst hy2
    rw [nb_u2 x h.symm, σ_c, σ_u2]
    exact adj_c_u1
  have ex : σ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
  have ey : σ y = y := Equiv.swap_apply_of_ne_of_ne hy1 hy2
  rw [ex, ey]
  exact h

theorem σ_σ (x : Pt) : σ (σ x) = x := Equiv.swap_apply_self _ _ x

/-- The automorphism of the example. -/
noncomputable def φ : G ≃g G where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have h2 := σ_adj _ _ h
      rwa [σ_σ, σ_σ] at h2
    · exact σ_adj x y

theorem reach_centre (z : ℤ × ℤ) (v : Fin 7) : G.Reachable (P (pos z v)) (P (pos z 0)) := by
  by_cases hv : v = 0
  · subst hv
    exact SimpleGraph.Reachable.refl _
  · exact (G_adj_mk z v 0 ((adj0 v 0).2 ⟨hv, Or.inr rfl⟩)).reachable

theorem step1 (a b : ℤ) : G.Reachable (P (pos (a, b) 0)) (P (pos (a + 1, b) 0)) := by
  have h1 := reach_centre (a, b) 2
  have h2 := reach_centre (a + 1, b) 1
  have e : pos (a + 1, b) 1 = pos (a, b) 2 := by
    refine Prod.ext ?_ ?_ <;> simp [pos, q] <;> try ring
  rw [e] at h2
  exact h1.symm.trans h2

theorem step2 (a b : ℤ) : G.Reachable (P (pos (a, b) 0)) (P (pos (a, b + 1) 0)) := by
  have h1 := reach_centre (a, b) 4
  have h2 := reach_centre (a, b + 1) 3
  have e : pos (a, b + 1) 3 = pos (a, b) 4 := by
    refine Prod.ext ?_ ?_ <;> simp [pos, q] <;> try ring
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

theorem reach_origin (z : ℤ × ℤ) (v : Fin 7) :
    G.Reachable (P (pos (0, 0) 0)) (P (pos z v)) := by
  obtain ⟨a, b⟩ := z
  exact ((reach_col b).trans (reach_row b a)).trans (reach_centre (a, b) v).symm

theorem connected : ConnectedOnVertices G0 p := by
  intro z z' v v'
  rw [shift_p, shift_p]
  exact (reach_origin z v).symm.trans (reach_origin z' v')

theorem q_bounds : ∀ i : Fin 7, 0 ≤ (q i).1 ∧ (q i).1 ≤ 4 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 4 := by
  decide

/-- Points of the open segment from the centre to the vertex `i`. -/
theorem seg (i : Fin 7) {x : Pt} (hx : x ∈ openSegment ℝ (p 0) (p i)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.1 = 1/2 + t * (((q i).1:ℝ)/4 - 1/2) ∧
      x.2 = 1/2 + t * (((q i).2:ℝ)/4 - 1/2) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have ha' : a = 1 - b := by linarith
  subst ha'
  refine ⟨b, hb, by linarith, ?_, ?_⟩ <;> simp [p, P, q] <;> ring

theorem seg_interior (i : Fin 7) : openSegment ℝ (p 0) (p i) ⊆ openSquare := by
  intro x hx
  obtain ⟨t, h0, h1, e1, e2⟩ := seg i hx
  obtain ⟨b1, b2, b3, b4⟩ := q_bounds i
  have c1 : (0:ℝ) ≤ ((q i).1:ℝ) := by exact_mod_cast b1
  have c2 : ((q i).1:ℝ) ≤ 4 := by exact_mod_cast b2
  have c3 : (0:ℝ) ≤ ((q i).2:ℝ) := by exact_mod_cast b3
  have c4 : ((q i).2:ℝ) ≤ 4 := by exact_mod_cast b4
  change 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h0.le c1]
  · nlinarith [mul_nonneg h0.le (sub_nonneg.2 c2)]
  · nlinarith [mul_nonneg h0.le c3]
  · nlinarith [mul_nonneg h0.le (sub_nonneg.2 c4)]

theorem seg_vertex (u i : Fin 7) (hi : i ≠ 0) : p u ∉ openSegment ℝ (p 0) (p i) := by
  intro hx
  obtain ⟨t, h0, h1, e1, e2⟩ := seg i hx
  simp only [p, P] at e1 e2
  fin_cases u <;> fin_cases i <;> first | exact hi rfl | (norm_num [q] at e1 e2; done) | (norm_num [q] at e1 e2 <;> linarith) |
      (norm_num [q] at e1 <;> linarith) | (norm_num [q] at e2 <;> linarith)

theorem seg_disjoint (i j : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    Disjoint (openSegment ℝ (p 0) (p i)) (openSegment ℝ (p 0) (p j)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨t, h0, h1, e1, e2⟩ := seg i hx
  obtain ⟨s, k0, k1, f1, f2⟩ := seg j hy
  rw [e1] at f1
  rw [e2] at f2
  fin_cases i <;> fin_cases j <;>
    first | exact hi rfl | exact hj rfl | exact hij rfl | (norm_num [q] at f1 f2; done) |
      (norm_num [q] at f1 f2 <;> linarith) | (norm_num [q] at f1 <;> linarith) |
      (norm_num [q] at f2 <;> linarith)

theorem adj_cases {v w : Fin 7} (h : G0.Adj v w) : (v = 0 ∧ w ≠ 0) ∨ (w = 0 ∧ v ≠ 0) := by
  rw [adj0] at h
  rcases h.2 with h' | h'
  · exact Or.inl ⟨h', fun e => h.1 (h'.trans e.symm)⟩
  · exact Or.inr ⟨h', fun e => h.1 (e.trans h'.symm)⟩

theorem embedded : Embedded G0 p where
  inj := fun a b h => by
    have h' := P_inj h
    clear h
    revert a b
    decide
  mem := fun v => by
    obtain ⟨b1, b2, b3, b4⟩ := q_bounds v
    have c1 : (0:ℝ) ≤ ((q v).1:ℝ) := by exact_mod_cast b1
    have c2 : ((q v).1:ℝ) ≤ 4 := by exact_mod_cast b2
    have c3 : (0:ℝ) ≤ ((q v).2:ℝ) := by exact_mod_cast b3
    have c4 : ((q v).2:ℝ) ≤ 4 := by exact_mod_cast b4
    change 0 ≤ ((q v).1:ℝ)/4 ∧ ((q v).1:ℝ)/4 ≤ 1 ∧ 0 ≤ ((q v).2:ℝ)/4 ∧ ((q v).2:ℝ)/4 ≤ 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  edge_interior := fun v w h => by
    rcases adj_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact seg_interior w
    · rw [openSegment_symm]
      exact seg_interior v
  vertex_off_edge := fun u v w h => by
    rcases adj_cases h with ⟨rfl, hw⟩ | ⟨rfl, hv⟩
    · exact seg_vertex u w hw
    · rw [openSegment_symm]
      exact seg_vertex u v hv
  edges_disjoint := fun v w v' w' h h' hne => by
    rcases adj_cases h with ⟨rfl, hw⟩ | ⟨rfl, hv⟩ <;>
      rcases adj_cases h' with ⟨rfl, hw'⟩ | ⟨rfl, hv'⟩
    · exact seg_disjoint w w' hw hw' (fun e => hne (by rw [e]))
    · rw [openSegment_symm ℝ (p v')]
      exact seg_disjoint w v' hw hv' (fun e => hne (by rw [e]; exact Sym2.eq_swap))
    · rw [openSegment_symm ℝ (p v)]
      exact seg_disjoint v w' hv hw' (fun e => hne (by rw [e]; exact Sym2.eq_swap))
    · rw [openSegment_symm ℝ (p v), openSegment_symm ℝ (p v')]
      exact seg_disjoint v v' hv hv' (fun e => hne (by rw [e]))

theorem no_rho : ¬ ∃ ρ : Equiv.Perm G0.edgeSet,
    ∀ (e e' : G0.edgeSet) (z z' : ℤ × ℤ),
      (copy p z (e : Sym2 (Fin 7))).map φ = copy p z' (e' : Sym2 (Fin 7)) → ρ e = e' := by
  rintro ⟨ρ, hρ⟩
  have m1 : s((0 : Fin 7), 5) ∈ G0.edgeSet := (adj0 0 5).2 (by decide)
  have m2 : s((0 : Fin 7), 6) ∈ G0.edgeSet := (adj0 0 6).2 (by decide)
  have a1 := hρ ⟨_, m1⟩ ⟨_, m2⟩ 0 0 (by
    change s(σ (shift 0 (p 0)), σ (shift 0 (p 5))) = s(shift 0 (p 0), shift 0 (p 6))
    rw [shift_p, shift_p, shift_p]
    have k0 : pos 0 0 = (2,2) := by decide
    have k5 : pos 0 5 = (1,1) := by decide
    have k6 : pos 0 6 = (3,1) := by decide
    rw [k0, k5, k6]
    rw [σ_c, σ_u1])
  have a2 := hρ ⟨_, m1⟩ ⟨_, m1⟩ (1, 0) (1, 0) (by
    change s(σ (shift (1, 0) (p 0)), σ (shift (1, 0) (p 5))) =
      s(shift (1, 0) (p 0), shift (1, 0) (p 5))
    rw [shift_p, shift_p]
    have k0 : pos (1, 0) 0 = (6,2) := by decide
    have k5 : pos (1, 0) 5 = (5,1) := by decide
    rw [k0, k5]
    have e1 : σ (P (6,2)) = P (6,2) :=
      Equiv.swap_apply_of_ne_of_ne (P_inj.ne (by decide)) (P_inj.ne (by decide))
    have e2 : σ (P (5,1)) = P (5,1) :=
      Equiv.swap_apply_of_ne_of_ne (P_inj.ne (by decide)) (P_inj.ne (by decide))
    rw [e1, e2])
  have e := a1.symm.trans a2
  have e' : s((0 : Fin 7), 6) = s((0 : Fin 7), 5) := congrArg Subtype.val e
  revert e'
  decide

end OMA.P_mo_244692

theorem OMA.solution : type_of% @OMA.S_mo_244692.main :=
  ⟨7, OMA.P_mo_244692.G0, OMA.P_mo_244692.p, OMA.P_mo_244692.embedded,
    OMA.P_mo_244692.connected, OMA.P_mo_244692.φ, OMA.P_mo_244692.no_rho⟩
