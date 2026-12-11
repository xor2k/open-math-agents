import OMAStatements.S_mo_270208

namespace OMA.Mo270208Helpers

open Set Topology Cardinal
open scoped Cardinal

private theorem finiteCW_cardinal (X : Type) [TopologicalSpace X]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] : #X ≤ 𝔠 := by
  let C : Set X := univ
  let I := Σ n, RelCWComplex.cell C n
  let : Finite I := RelCWComplex.finite_cells_of_finite (C := C)
  let f : (Σ i : I, Fin i.1 → ℝ) → X := fun p ↦ RelCWComplex.map (C := C) p.1.1 p.1.2 p.2
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell C n), RelCWComplex.closedCell n j := by
      rw [CWComplex.union]
      exact mem_univ x
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨y, _, hxy⟩ := hx
    exact ⟨⟨⟨n, j⟩, y⟩, hxy⟩
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  have hi : #I ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum
  have hj : (⨆ i : I, #(Fin i.1 → ℝ)) ≤ 𝔠 := by
    apply ciSup_le'
    intro i
    rw [← power_def, mk_real, mk_fin, power_natCast]
    exact power_nat_le aleph0_le_continuum
  exact (mul_le_mul' hi hj).trans_eq (mul_eq_self aleph0_le_continuum)

private theorem fiber_large : 𝔠 < #OMA.S_mo_270208.Fiber := by
  change 𝔠 < #(ℝ → unitInterval)
  rw [← power_def, ← mk_real]
  exact cantor' _ (one_lt_iff_nontrivial.mpr inferInstance)

end OMA.Mo270208Helpers

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_270208.main := by
  refine ⟨?_, inferInstance, ?_⟩
  · let h : unitInterval × OMA.S_mo_270208.Fiber → OMA.S_mo_270208.Fiber :=
      fun p r ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 r : ℝ), by
        have ht : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        refine ⟨mul_nonneg ht (p.2 r).2.1, ?_⟩
        calc
          _ ≤ 1 * 1 := mul_le_mul (by linarith [p.1.2.1]) (p.2 r).2.2 (p.2 r).2.1 zero_le_one
          _ = 1 := one_mul 1⟩
    have hc : Continuous h := by
      apply continuous_pi
      intro r
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd))).subtype_mk _
    refine ⟨⟨h, hc⟩, ?_, ?_⟩
    · intro x
      funext r
      apply Subtype.ext
      change (1 - 0) * (x r : ℝ) = (x r : ℝ)
      simp
    · intro x
      funext r
      apply Subtype.ext
      change (1 - 1) * (x r : ℝ) = 0
      simp
  · intro B _ _ _ hB _ _ ⟨c, hc⟩
    let := c
    let : CWComplex.Finite (univ : Set (B × OMA.S_mo_270208.Fiber)) := hc
    obtain ⟨b⟩ := hB
    have h := Cardinal.mk_le_of_injective
      (f := fun x : OMA.S_mo_270208.Fiber ↦ (b, x)) (fun _ _ hxy ↦ congrArg Prod.snd hxy)
    exact (not_le_of_gt OMA.Mo270208Helpers.fiber_large)
      (h.trans (OMA.Mo270208Helpers.finiteCW_cardinal _))
