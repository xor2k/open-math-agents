import OMAStatements.S_mo_118437

open scoped TensorProduct

namespace OMA.Proof_mo_118437

private noncomputable def splitEquiv : (TensorProduct ℝ ℂ ℂ) ≃ₐ[ℂ] (ℂ × ℂ) := by
  let g : TensorProduct ℝ ℂ ℂ →ₗ[ℝ] (ℂ × ℂ) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun w => (z * w, z * starRingEnd ℂ w)
            map_add' := fun w1 w2 => by ext <;> simp [mul_add]
            map_smul' := fun r w => by
              ext <;> simp [Complex.real_smul] <;> ring }
        map_add' := fun z1 z2 => by
          ext w <;> simp [add_mul]
        map_smul' := fun r z => by
          ext w <;> simp [Complex.real_smul] <;> ring }
  let fwd : TensorProduct ℝ ℂ ℂ →ₐ[ℂ] (ℂ × ℂ) :=
    { toFun := g
      map_one' := by
        change g ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) = (1, 1)
        simp [g]
      map_mul' := fun x y => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x1 x2 hx1 hx2 => simp [add_mul, map_add, hx1, hx2]
        | tmul z1 w1 =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y1 y2 hy1 hy2 => simp [mul_add, map_add, hy1, hy2]
          | tmul z2 w2 =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change g ((z1 * z2) ⊗ₜ[ℝ] (w1 * w2)) =
              g (z1 ⊗ₜ[ℝ] w1) * g (z2 ⊗ₜ[ℝ] w2)
            ext <;> simp [g] <;> ring
      map_zero' := map_zero g
      map_add' := map_add g
      commutes' := fun c => by
        change g (c ⊗ₜ[ℝ] (1 : ℂ)) = (c, c)
        simp [g] }
  refine AlgEquiv.ofBijective fwd ?_
  constructor
  · intro x y hxy
    have hsub : fwd (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hx_eq : ∀ t : TensorProduct ℝ ℂ ℂ,
        ∃ a b : ℂ, t = a ⊗ₜ[ℝ] (1 : ℂ) + b ⊗ₜ[ℝ] Complex.I := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | add t1 t2 h1 h2 =>
        obtain ⟨a1, b1, rfl⟩ := h1
        obtain ⟨a2, b2, rfl⟩ := h2
        exact ⟨a1 + a2, b1 + b2, by simp [TensorProduct.add_tmul]; abel⟩
      | tmul z w =>
        refine ⟨(w.re : ℝ) • z, (w.im : ℝ) • z, ?_⟩
        have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
          apply Complex.ext <;> simp [Complex.real_smul]
        conv_lhs => rw [hw]
        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    obtain ⟨a, b, hab⟩ := hx_eq (x - y)
    rw [hab] at hsub
    have hpair : (a + b * Complex.I, a - b * Complex.I) = (0, 0) := by
      have h0 : fwd (a ⊗ₜ[ℝ] (1 : ℂ) + b ⊗ₜ[ℝ] Complex.I) = (0, 0) := hsub
      rw [← h0]
      change (a + b * Complex.I, a - b * Complex.I) =
        (a * 1 + b * Complex.I, a * starRingEnd ℂ 1 + b * starRingEnd ℂ Complex.I)
      ext <;> simp [sub_eq_add_neg]
    have h1 : a + b * Complex.I = 0 := congrArg Prod.fst hpair
    have h2 : a - b * Complex.I = 0 := congrArg Prod.snd hpair
    have ha : a = 0 := by linear_combination (h1 + h2) / 2
    have hb : b = 0 := by
      have hbi : b * Complex.I = 0 := by linear_combination (h1 - h2) / 2
      exact (mul_eq_zero.mp hbi).resolve_right Complex.I_ne_zero
    have hz : x - y = 0 := by rw [hab, ha, hb]; simp
    exact sub_eq_zero.mp hz
  · rintro ⟨u, v⟩
    refine ⟨((u + v) / 2) ⊗ₜ[ℝ] (1 : ℂ) + (-(u - v) * Complex.I / 2) ⊗ₜ[ℝ] Complex.I, ?_⟩
    change ((u + v) / 2 * 1 + (-(u - v) * Complex.I / 2) * Complex.I,
            (u + v) / 2 * starRingEnd ℂ 1 + (-(u - v) * Complex.I / 2) * starRingEnd ℂ Complex.I) = (u, v)
    apply Prod.ext
    · simp only [mul_one]
      linear_combination -((u - v) / 2) * Complex.I_mul_I
    · simp only [map_one, mul_one, Complex.conj_I]
      linear_combination ((u - v) / 2) * Complex.I_mul_I

end OMA.Proof_mo_118437

theorem OMA.solution : type_of% @OMA.S_mo_118437.main := by
  let e := OMA.Proof_mo_118437.splitEquiv
  refine ⟨⟨e⟩, ?_, ?_⟩
  · refine ⟨e.symm (1, 0), e.symm (0, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg e h
      simp at this
    · intro h
      have := congrArg e h
      simp at this
    · rw [← map_mul]; simp
    · rw [← map_mul]; simp
    · rw [← map_mul]; simp
    · rw [← map_add]; simp
  · intro A _
    have hinj : Function.Injective (OMA.S_mo_118437.diagMap A) := by
      intro x y h
      exact congrArg Prod.fst h
    have hnsurj : ¬ Function.Surjective (OMA.S_mo_118437.diagMap A) := by
      intro hsurj
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      obtain ⟨c, hc⟩ := hsurj (a, b)
      have ha : c = a := congrArg Prod.fst hc
      have hb : c = b := congrArg Prod.snd hc
      exact hab (ha.symm.trans hb)
    exact ⟨hinj, hnsurj, fun hbij => hnsurj hbij.2⟩
