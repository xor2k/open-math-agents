import OMAStatements.S_mo_307559

open Filter
open scoped Topology

-- The odd return times in the MathOverflow answer generalize to residue one modulo p.
-- As in proofs/mo-182389.lean, density for a prescribed modulus comes from scaling α.
theorem OMA.solution : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ hX hreturn Y _ _ _ hfree
  rintro ⟨f, hf, hequiv⟩
  obtain ⟨x⟩ := hX
  let θ : AddCircle (1 : ℝ) := α
  have hd : DenseRange (fun k : ℤ => k • ((p : ℤ) • θ)) := by
    have hmul : Irrational ((p : ℝ) * α) := hα.natCast_mul (by omega)
    simpa [θ] using
      (AddCircle.denseRange_zsmul_coe_iff (a := (p : ℝ) * α) (p := (1 : ℝ))).mpr
        (by simpa only [div_one] using hmul)
  obtain ⟨u, hu, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hd (-θ))
  choose k hk using hu
  let a (n : ℕ) : ℤ := k n * (p : ℤ) + 1
  have ha : Tendsto (fun n => a n • θ) atTop (𝓝 0) := by
    simpa only [a, add_zsmul, one_zsmul, mul_smul, hk, neg_add_cancel] using
      hu_lim.add (tendsto_const_nhds (x := θ))
  have htarget : Tendsto (fun n => f (a n +ᵥ x)) atTop (𝓝 (f x)) :=
    (hf.tendsto x).comp ((hreturn x a).mpr ha)
  have heq (n : ℕ) : f (a n +ᵥ x) = (1 : ZMod p) +ᵥ f x := by
    rw [hequiv]
    simp [a]
  exact hfree (f x) (tendsto_const_nhds_iff.mp (by simpa only [heq] using htarget))
