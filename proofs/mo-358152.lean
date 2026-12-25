import OMAStatements.S_mo_358152

open OMA.S_mo_358152
open Matrix

noncomputable section

abbrev OMA.V : Type := Fin 2 ⊕ Fin 2 → ZMod 2

abbrev OMA.G : Type := ↥(Matrix.symplecticGroup (Fin 2) (ZMod 2))

def OMA.EV : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ OMA.V where
  toFun t := Sum.elim ![t.1, t.2.1] ![t.2.2.1, t.2.2.2]
  invFun v := (v (Sum.inl 0), v (Sum.inl 1), v (Sum.inr 0), v (Sum.inr 1))
  left_inv := by
    rintro ⟨a, b, c, d⟩
    rfl
  right_inv := by
    intro v
    funext i
    rcases i with i | i
    · have hi : i = 0 ∨ i = 1 := by revert i; decide
      rcases hi with rfl | rfl <;> rfl
    · have hi : i = 0 ∨ i = 1 := by revert i; decide
      rcases hi with rfl | rfl <;> rfl

def OMA.Qc (c1 c2 c3 c4 : ZMod 2) (v : OMA.V) : ZMod 2 :=
  c1 * v (Sum.inl 0) + c2 * v (Sum.inl 1) + c3 * v (Sum.inr 0) + c4 * v (Sum.inr 1) +
    v (Sum.inl 0) * v (Sum.inr 0) + v (Sum.inl 1) * v (Sum.inr 1)

def OMA.zeros (Q : OMA.V → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 => Q (OMA.EV t) = 0)).card

theorem OMA.F1 : ∀ c2 c3 c4 : ZMod 2, OMA.zeros (OMA.Qc 0 c2 c3 c4) = 6 → c2 = 1 ∧ c4 = 1 := by
  decide

theorem OMA.F2 : OMA.zeros (OMA.Qc 0 1 0 1) = 6 ∧ OMA.zeros (OMA.Qc 0 1 1 1) = 6 := by
  decide

theorem OMA.bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

def OMA.B (u v : OMA.V) : ZMod 2 := dotProduct u ((J (Fin 2) (ZMod 2)).mulVec v)

theorem OMA.B_explicit (u v : OMA.V) : OMA.B u v =
    u (Sum.inl 0) * v (Sum.inr 0) + u (Sum.inr 0) * v (Sum.inl 0) +
      u (Sum.inl 1) * v (Sum.inr 1) + u (Sum.inr 1) * v (Sum.inl 1) := by
  simp [OMA.B, dotProduct, mulVec, J, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
    CharTwo.neg_eq]
  ring

theorem OMA.B_inv (h : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (hh : hᵀ * J (Fin 2) (ZMod 2) * h = J (Fin 2) (ZMod 2)) (u v : OMA.V) :
    OMA.B (h.mulVec u) (h.mulVec v) = OMA.B u v := by
  unfold OMA.B
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, hh,
    ← dotProduct_mulVec]

def OMA.Polar (Q : OMA.V → ZMod 2) : Prop := ∀ u v, Q (u + v) = Q u + Q v + OMA.B u v

theorem OMA.polar_Qc (c1 c2 c3 c4 : ZMod 2) : OMA.Polar (OMA.Qc c1 c2 c3 c4) := by
  intro u v
  rw [OMA.B_explicit]
  simp only [OMA.Qc, Pi.add_apply]
  ring

theorem OMA.Qc_single (c1 c2 c3 c4 : ZMod 2) :
    OMA.Qc c1 c2 c3 c4 (Pi.single (Sum.inl 0) 1) = c1 ∧
    OMA.Qc c1 c2 c3 c4 (Pi.single (Sum.inl 1) 1) = c2 ∧
    OMA.Qc c1 c2 c3 c4 (Pi.single (Sum.inr 0) 1) = c3 ∧
    OMA.Qc c1 c2 c3 c4 (Pi.single (Sum.inr 1) 1) = c4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [OMA.Qc, Pi.single_apply]

theorem OMA.polar_ext (Q Q2 : OMA.V → ZMod 2) (h1 : OMA.Polar Q) (h2 : OMA.Polar Q2)
    (hb1 : Q (Pi.single (Sum.inl 0) 1) = Q2 (Pi.single (Sum.inl 0) 1))
    (hb2 : Q (Pi.single (Sum.inl 1) 1) = Q2 (Pi.single (Sum.inl 1) 1))
    (hb3 : Q (Pi.single (Sum.inr 0) 1) = Q2 (Pi.single (Sum.inr 0) 1))
    (hb4 : Q (Pi.single (Sum.inr 1) 1) = Q2 (Pi.single (Sum.inr 1) 1)) : Q = Q2 := by
  have hadd : ∀ u v : OMA.V, Q (u + v) - Q2 (u + v) = (Q u - Q2 u) + (Q v - Q2 v) := by
    intro u v
    rw [h1 u v, h2 u v]
    ring
  have h0 : Q 0 - Q2 0 = 0 := by
    have h3 := hadd 0 0
    rw [add_zero] at h3
    linear_combination (-1 : ZMod 2) * h3
  let φ : OMA.V →+ ZMod 2 :=
    { toFun := fun v => Q v - Q2 v
      map_zero' := h0
      map_add' := hadd }
  have hφ : φ = 0 :=
    AddMonoidHom.functions_ext (M := fun _ : Fin 2 ⊕ Fin 2 => ZMod 2) (ZMod 2) φ 0 (fun i x => by
      rcases OMA.bit x with rfl | rfl
      · rw [Pi.single_zero, map_zero, map_zero]
      · show Q (Pi.single i 1) - Q2 (Pi.single i 1) = 0
        rcases i with i | i
        · have hi : i = 0 ∨ i = 1 := by revert i; decide
          rcases hi with rfl | rfl
          · rw [hb1, sub_self]
          · rw [hb2, sub_self]
        · have hi : i = 0 ∨ i = 1 := by revert i; decide
          rcases hi with rfl | rfl
          · rw [hb3, sub_self]
          · rw [hb4, sub_self])
  funext v
  have h4 : φ v = 0 := by rw [hφ]; rfl
  exact sub_eq_zero.mp h4

theorem OMA.polar_eq (Q : OMA.V → ZMod 2) (hQ : OMA.Polar Q) :
    Q = OMA.Qc (Q (Pi.single (Sum.inl 0) 1)) (Q (Pi.single (Sum.inl 1) 1))
      (Q (Pi.single (Sum.inr 0) 1)) (Q (Pi.single (Sum.inr 1) 1)) :=
  OMA.polar_ext Q _ hQ (OMA.polar_Qc _ _ _ _) (OMA.Qc_single _ _ _ _).1.symm
    (OMA.Qc_single _ _ _ _).2.1.symm (OMA.Qc_single _ _ _ _).2.2.1.symm
    (OMA.Qc_single _ _ _ _).2.2.2.symm

theorem OMA.zeros_comp (Q : OMA.V → ZMod 2)
    (h g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) (hgh : g * h = 1) (hhg : h * g = 1) :
    OMA.zeros (fun v => Q (h.mulVec v)) = OMA.zeros Q := by
  let e : OMA.V ≃ OMA.V :=
    ⟨h.mulVec, g.mulVec, fun v => by rw [mulVec_mulVec, hgh, one_mulVec],
      fun v => by rw [mulVec_mulVec, hhg, one_mulVec]⟩
  unfold OMA.zeros
  apply Finset.card_equiv ((OMA.EV.trans e).trans OMA.EV.symm)
  intro t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact Iff.rfl

theorem OMA.polar_comp (Q : OMA.V → ZMod 2) (hQ : OMA.Polar Q)
    (k : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (hk : kᵀ * J (Fin 2) (ZMod 2) * k = J (Fin 2) (ZMod 2)) :
    OMA.Polar (fun v => Q (k.mulVec v)) := by
  intro u v
  show Q (k.mulVec (u + v)) = Q (k.mulVec u) + Q (k.mulVec v) + OMA.B u v
  rw [mulVec_add, hQ, OMA.B_inv k hk]

theorem OMA.G_tJ (k : OMA.G) : (k.1)ᵀ * J (Fin 2) (ZMod 2) * k.1 = J (Fin 2) (ZMod 2) :=
  SymplecticGroup.mem_iff'.mp k.2

theorem OMA.G_inv_mul (g : OMA.G) : (g⁻¹).1 * g.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

theorem OMA.G_mul_inv (g : OMA.G) : g.1 * (g⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

abbrev OMA.M : Type := {Q : OMA.V → ZMod 2 // OMA.Polar Q ∧ OMA.zeros Q = 6}

instance OMA.instSMul : SMul OMA.G OMA.M :=
  ⟨fun g Q => ⟨fun v => Q.1 ((g⁻¹).1.mulVec v),
    OMA.polar_comp Q.1 Q.2.1 _ (OMA.G_tJ g⁻¹), by
      rw [OMA.zeros_comp Q.1 (g⁻¹).1 g.1 (OMA.G_mul_inv g) (OMA.G_inv_mul g)]
      exact Q.2.2⟩⟩

theorem OMA.smul_apply (g : OMA.G) (Q : OMA.M) (v : OMA.V) :
    (g • Q).1 v = Q.1 ((g⁻¹).1.mulVec v) := rfl

instance OMA.instMulAction : MulAction OMA.G OMA.M where
  one_smul Q := by
    apply Subtype.ext
    funext v
    rw [OMA.smul_apply, inv_one]
    show Q.1 ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)).mulVec v) = Q.1 v
    rw [one_mulVec]
  mul_smul g h Q := by
    apply Subtype.ext
    funext v
    rw [OMA.smul_apply, OMA.smul_apply, OMA.smul_apply, _root_.mul_inv_rev]
    show Q.1 (((h⁻¹).1 * (g⁻¹).1).mulVec v) = Q.1 ((h⁻¹).1.mulVec ((g⁻¹).1.mulVec v))
    rw [mulVec_mulVec]

def OMA.u0m : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  fromBlocks 1 !![1, 0; 0, 0] 0 1

theorem OMA.u0m_mem : OMA.u0m ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [OMA.u0m, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by decide, by simp⟩

def OMA.u0 : OMA.G := ⟨OMA.u0m, OMA.u0m_mem⟩

theorem OMA.u0m_sq : OMA.u0m * OMA.u0m = 1 := by
  have hS : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) + !![1, 0; 0, 0] = 0 := by decide
  rw [OMA.u0m, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hS]
  exact fromBlocks_one

theorem OMA.u0_sq : OMA.u0 * OMA.u0 = 1 := Subtype.ext OMA.u0m_sq

theorem OMA.u0_inv : OMA.u0⁻¹ = OMA.u0 := inv_eq_of_mul_eq_one_right OMA.u0_sq

theorem OMA.u0m_mulVec (v : OMA.V) :
    OMA.u0m.mulVec v = v + Pi.single (Sum.inl 0) (v (Sum.inr 0)) := by
  funext i
  rcases i with i | i
  · have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;>
      simp [OMA.u0m, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  · have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;>
      simp [OMA.u0m, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

theorem OMA.u0_act (Q : OMA.V → ZMod 2) (hQ : OMA.Polar Q) (v : OMA.V) :
    Q (OMA.u0m.mulVec v) = Q v + v (Sum.inr 0) * (Q (Pi.single (Sum.inl 0) 1) + 1) := by
  have hB : OMA.B v (Pi.single (Sum.inl 0) 1) = v (Sum.inr 0) := by
    rw [OMA.B_explicit]
    simp [Pi.single_apply]
  rw [OMA.u0m_mulVec]
  rcases OMA.bit (v (Sum.inr 0)) with h | h
  · rw [h, Pi.single_zero, add_zero, zero_mul, add_zero]
  · rw [h, hQ, hB, h]
    ring

theorem OMA.u0_smul (Q : OMA.M) (v : OMA.V) :
    (OMA.u0 • Q).1 v = Q.1 v + v (Sum.inr 0) * (Q.1 (Pi.single (Sum.inl 0) 1) + 1) := by
  rw [OMA.smul_apply, OMA.u0_inv]
  exact OMA.u0_act Q.1 Q.2.1 v

def OMA.Q1 : OMA.M := ⟨OMA.Qc 0 1 0 1, OMA.polar_Qc _ _ _ _, OMA.F2.1⟩

def OMA.Q2 : OMA.M := ⟨OMA.Qc 0 1 1 1, OMA.polar_Qc _ _ _ _, OMA.F2.2⟩

theorem OMA.h12 : OMA.u0 • OMA.Q1 = OMA.Q2 := by
  apply Subtype.ext
  funext v
  rw [OMA.u0_smul]
  show OMA.Qc 0 1 0 1 v + v (Sum.inr 0) * (OMA.Qc 0 1 0 1 (Pi.single (Sum.inl 0) 1) + 1) =
    OMA.Qc 0 1 1 1 v
  rw [(OMA.Qc_single 0 1 0 1).1]
  simp only [OMA.Qc]
  ring

theorem OMA.h21 : OMA.u0 • OMA.Q2 = OMA.Q1 := by
  rw [← OMA.h12, ← mul_smul, OMA.u0_sq, one_smul]

theorem OMA.fixed (Q : OMA.M) (h : Q.1 (Pi.single (Sum.inl 0) 1) = 1) : OMA.u0 • Q = Q := by
  apply Subtype.ext
  funext v
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [OMA.u0_smul, h, h2, mul_zero, add_zero]

theorem OMA.classify (Q : OMA.M) (h : Q.1 (Pi.single (Sum.inl 0) 1) = 0) :
    Q = OMA.Q1 ∨ Q = OMA.Q2 := by
  have hq := OMA.polar_eq Q.1 Q.2.1
  rw [h] at hq
  have hz : OMA.zeros (OMA.Qc 0 (Q.1 (Pi.single (Sum.inl 1) 1)) (Q.1 (Pi.single (Sum.inr 0) 1))
      (Q.1 (Pi.single (Sum.inr 1) 1))) = 6 := by
    rw [← hq]
    exact Q.2.2
  obtain ⟨h2, h4⟩ := OMA.F1 _ _ _ hz
  rcases OMA.bit (Q.1 (Pi.single (Sum.inr 0) 1)) with h3 | h3
  · left
    apply Subtype.ext
    exact hq.trans (by rw [h2, h3, h4]; rfl)
  · right
    apply Subtype.ext
    exact hq.trans (by rw [h2, h3, h4]; rfl)

theorem OMA.Q1_ne : OMA.Q1 ≠ OMA.Q2 := by
  intro h
  have h2 := congrFun (congrArg Subtype.val h) (Pi.single (Sum.inr 0) 1)
  change OMA.Qc 0 1 0 1 (Pi.single (Sum.inr 0) 1) = OMA.Qc 0 1 1 1 (Pi.single (Sum.inr 0) 1) at h2
  rw [(OMA.Qc_single 0 1 0 1).2.2.1, (OMA.Qc_single 0 1 1 1).2.2.1] at h2
  exact absurd h2 (by decide)

open scoped Classical in
theorem OMA.toPerm_u0 :
    (MulAction.toPerm OMA.u0 : Equiv.Perm OMA.M) = Equiv.swap OMA.Q1 OMA.Q2 := by
  apply Equiv.ext
  intro Q
  rw [MulAction.toPerm_apply]
  by_cases h1 : Q = OMA.Q1
  · rw [h1, Equiv.swap_apply_left]
    exact OMA.h12
  by_cases h2 : Q = OMA.Q2
  · rw [h2, Equiv.swap_apply_right]
    exact OMA.h21
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  apply OMA.fixed
  rcases OMA.bit (Q.1 (Pi.single (Sum.inl 0) 1)) with h | h
  · rcases OMA.classify Q h with h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 h2
  · exact h

open scoped Classical in
def OMA.chi : OMA.G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom OMA.G OMA.M)

open scoped Classical in
theorem OMA.chi_u0 : OMA.chi OMA.u0 = -1 := by
  show Equiv.Perm.sign (MulAction.toPerm OMA.u0 : Equiv.Perm OMA.M) = -1
  rw [OMA.toPerm_u0]
  exact Equiv.Perm.sign_swap OMA.Q1_ne

theorem OMA.neg_fix (z : ℂ) (h : (((( -1 : ℤˣ) : ℤˣ) : ℤ) : ℂ) * z = z) : z = 0 := by
  have h2 : -z = z := by simpa using h
  have h3 : (2 : ℂ) * z = 0 := by linear_combination -h2
  simpa using h3

theorem OMA.solution : type_of% @OMA.S_mo_358152.main := by
  refine ⟨?_, ?_, OMA.chi, ?_, ?_⟩
  · rintro A ⟨S, hS, rfl⟩
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simpa using hS, by simp⟩
  · rintro A ⟨a, b, c, rfl⟩
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, ?_, ?_⟩
    · revert a b c
      decide
    · revert a b c
      decide
  · intro z hz
    have h := hz OMA.u0 ⟨!![1, 0; 0, 0], by decide, rfl⟩
    rw [OMA.chi_u0] at h
    exact OMA.neg_fix z h
  · intro z hz
    have h := hz OMA.u0 ⟨0, 0, 1, by decide⟩
    rw [OMA.chi_u0] at h
    exact OMA.neg_fix z h
