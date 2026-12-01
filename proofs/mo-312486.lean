import OMAStatements.S_mo_312486

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let P : Submodule k A := k ∙ (1 : A)
  let m := LinearMap.mul' k A
  let q := P.mkQ.lTensor A
  let s : A →ₗ[k] A ⊗[k] A := (TensorProduct.mk k A A).flip 1
  have hs (a : A) : m (s a) = a := by
    change LinearMap.mul' k A (a ⊗ₜ[k] (1 : A)) = a
    rw [LinearMap.mul'_apply, mul_one]
  have hqs (a : A) : q (s a) = 0 := by
    have h1 : P.mkQ (1 : A) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).2 (Submodule.mem_span_singleton_self (1 : A))
    change a ⊗ₜ[k] P.mkQ (1 : A) = 0
    rw [h1, TensorProduct.tmul_zero]
  -- The section inverts multiplication on tensors with second factor in the span of one.
  have hsection : s.comp (m.comp (P.subtype.lTensor A)) = P.subtype.lTensor A := by
    apply TensorProduct.ext'
    intro a b
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp b.property
    change (LinearMap.mul' k A (a ⊗ₜ[k] (b : A))) ⊗ₜ[k] (1 : A) = a ⊗ₜ[k] (b : A)
    rw [LinearMap.mul'_apply, ← hc, Algebra.mul_smul_comm, mul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  let f := q.comp (LinearMap.ker m).subtype
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).2
      intro x hx
      have hz : x.val ∈ LinearMap.ker (P.mkQ.lTensor A) := hx
      rw [lTensor_mkQ] at hz
      obtain ⟨y, hy⟩ := hz
      apply Subtype.ext
      change x.val = 0
      have hm : m x.val = 0 := x.property
      calc
        x.val = s (m x.val) := by
          rw [← hy]
          exact (LinearMap.congr_fun hsection y).symm
        _ = 0 := by rw [hm, map_zero]
    · intro z
      obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective A (Submodule.mkQ_surjective P) z
      refine ⟨⟨y - s (m y), ?_⟩, ?_⟩
      · change m (y - s (m y)) = 0
        rw [map_sub, hs, sub_self]
      · change q (y - s (m y)) = z
        rw [map_sub, hqs, sub_zero, hy]
  exact ⟨LinearEquiv.ofBijective f hf, fun _ => rfl⟩
