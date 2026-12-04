import OMAStatements.S_mo_379487

open OMA.S_mo_379487

theorem OMA.solution : type_of% @OMA.S_mo_379487.main := by
  intro K G V W U _ _ _ _ _ _ _ _ ρV ρW ρU χV χW χU hV hW hU hχ f hf
  obtain ⟨z, hz⟩ := hχ
  have ht (x : TensorProduct K V W) :
      (ρV.tprod ρW) z.val x = ((χV z : K) * (χW z : K)) • x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      change TensorProduct.map (ρV z.val) (ρW z.val) (v ⊗ₜ[K] w) = _
      rw [TensorProduct.map_tmul, hV, hW, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm (χW z : K) (χV z : K)]
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
  have hne : (χU z : K) - (χV z : K) * (χW z : K) ≠ 0 := by
    intro h
    apply hz
    apply Units.ext
    exact sub_eq_zero.mp h
  ext u
  have h := hf z.val u
  rw [hU, map_smul, ht] at h
  have hzero : ((χU z : K) - (χV z : K) * (χW z : K)) • f u = 0 := by
    rw [sub_smul, h, sub_self]
  simpa only [LinearMap.zero_apply] using (smul_eq_zero.mp hzero).resolve_left hne
