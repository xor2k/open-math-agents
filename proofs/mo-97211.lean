import OMAStatements.S_mo_97211

open OMA.S_mo_97211

namespace OMA.P97211

theorem proj (K : Type) [Field K] (n : ℕ) (a : Fin (n + 1) → K) (ha : Function.Injective a)
    (f : Polynomial K) (hf : f.natDegree ≤ n) :
    ∑ i, f.eval (a i) / ∏ j ∈ Finset.univ.erase i, (a i - a j) = f.coeff n := by
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := a) ha.injOn (P := f) (by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hf))
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  exact h.symm

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ} {K : Type} [Field K]

/-- Families of markings at the vertices are the same as markings of all edge ends. -/
def glue (D : LocData V E N K) : (End E → Part N) ≃ (∀ v, {h : End E // D.at_ h = v} → Part N) where
  toFun m := fun _ h => m h.1
  invFun L := fun h => L (D.at_ h) ⟨h, rfl⟩
  left_inv m := rfl
  right_inv L := by
    funext v h
    obtain ⟨h, rfl⟩ := h
    rfl

open Classical in
theorem prod_vertex (D : LocData V E N K) (m : End E → Part N) :
    ∏ v, D.cappedVertex v (fun h => m h.1) =
      ∑ l : End E → Part N, (∏ v, D.bareVertex v fun h => l h.1) * ∏ h, D.rub h (l h) (m h) := by
  simp only [LocData.cappedVertex]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (glue D).sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_fiberwise D.at_ fun h : End E => D.rub h (l h) (m h)

open Classical in
theorem prod_edge (D : LocData V E N K) (m : End E → Part N) :
    ∏ e, D.cappedEdge e (m (e, false)) (m (e, true)) =
      ∑ k : E → Part N, (∏ e, D.edge e (k e)) * ∏ h : End E, (D.rub h)⁻¹ (m h) (k h.1) := by
  simp only [LocData.cappedEdge]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [Fintype.prod_bool]
  ring

open Classical in
theorem cancel (D : LocData V E N K) (l : End E → Part N) (k : E → Part N) :
    ∑ m : End E → Part N, (∏ h, D.rub h (l h) (m h)) * ∏ h : End E, (D.rub h)⁻¹ (m h) (k h.1) =
      if l = fun h => k h.1 then 1 else 0 := by
  have h1 : ∀ h : End E, ∑ p : Part N, D.rub h (l h) p * (D.rub h)⁻¹ p (k h.1) = if l h = k h.1 then 1 else 0 := by
    intro h
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (D.rub_unit h)),
      Matrix.one_apply]
  have h2 : ∏ h : End E, ∑ p : Part N, D.rub h (l h) p * (D.rub h)⁻¹ p (k h.1) =
      ∑ m : End E → Part N, ∏ h, (D.rub h (l h) (m h) * (D.rub h)⁻¹ (m h) (k h.1)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib] at h2
  rw [← h2]
  simp only [h1]
  by_cases h : l = fun h => k h.1
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

open Classical in
theorem Z_eq (D : LocData V E N K) :
    D.Z = ∑ k : E → Part N, (∏ e, D.edge e (k e)) * ∏ v, D.bareVertex v fun h => k h.1.1 := by
  have h1 : ∀ k : E → Part N, ∏ v, D.bareVertex v (fun h => k h.1.1) =
      ∑ c : ∀ v, D.Conf v, if ∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (c v) h = k h.1.1 then
        ∏ v, D.vert v (c v) else 0 := by
    intro k
    simp only [LocData.bareVertex]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : ∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (c v) h = k h.1.1
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro v _
      rw [if_pos (funext (h v))]
    · rw [if_neg h]
      push Not at h
      obtain ⟨v, a, ha⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [if_neg]
      intro h'
      exact ha (congrFun h' a)
  simp only [h1, Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (k : E → Part N) (c : ∀ v, D.Conf v) => (∏ e, D.edge e (k e)) *
    if ∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (c v) h = k h.1.1 then ∏ v, D.vert v (c v) else 0)]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, LocData.Z]
  symm
  refine Finset.sum_bij' (fun x hx => (⟨x, (Finset.mem_filter.1 hx).2⟩ : D.Fixed)) (fun x _ => x.1) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; exact mul_comm _ _

open Classical in
theorem capped (D : LocData V E N K) : D.Z = D.cappedZ := by
  rw [Z_eq, LocData.cappedZ]
  simp only [prod_vertex, prod_edge, Finset.sum_mul_sum]
  symm
  rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h : ∀ l : End E → Part N, ∑ m : End E → Part N,
      ((∏ v, D.bareVertex v fun h => l h.1) * ∏ h, D.rub h (l h) (m h)) *
        ((∏ e, D.edge e (k e)) * ∏ h : End E, (D.rub h)⁻¹ (m h) (k h.1)) =
      ((∏ v, D.bareVertex v fun h => l h.1) * ∏ e, D.edge e (k e)) * if l = fun h => k h.1 then 1 else 0 := by
    intro l
    rw [← cancel D l k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [h]
  rw [Finset.sum_eq_single (fun h : End E => k h.1)]
  · rw [if_pos rfl, mul_one, mul_comm]
  · intro l _ hl
    rw [if_neg hl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mtch [DecidableEq E] {K' : Type} [Field K'] (D : LocData V E N K) (D' : LocData V E N K') (φ : K →+* K')
    (hat : ∀ h, D.at_ h = D'.at_ h)
    (hv : ∀ v m, φ (D.cappedVertex v m) = D'.cappedVertex v fun h => m ⟨h.1, (hat h.1).trans h.2⟩)
    (he : ∀ e m m', φ (D.cappedEdge e m m') = D'.cappedEdge e m m') : φ D.cappedZ = D'.cappedZ := by
  simp only [LocData.cappedZ, map_sum, map_mul, map_prod, hv, he]

end OMA.P97211

open OMA.P97211

theorem OMA.solution : type_of% @OMA.S_mo_97211.main := by
  have key : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (N : ℕ) (K : Type) [Field K]
      (D : LocData V E N K), D.Z = D.cappedZ := by
    intro V E _ _ _ N K _ D
    convert capped D
  refine ⟨fun K _ n a ha f hf => proj K n a ha f hf, key, ?_⟩
  intro V E _ _ _ N K K' _ _ D D' φ hat hv he
  rw [key, key]
  exact mtch D D' φ hat hv he
