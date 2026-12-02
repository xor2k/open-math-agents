import OMAStatements.S_mo_215792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hfr x hx t ht
  have key : Set.Icc (0:ℝ) t ⊆ {u : ℝ | φ u x ∈ N} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · exact (hN.preimage (hcont x)).inter isClosed_Icc
    · show φ 0 x ∈ N
      rw [h0]; exact hInit hx
    · rintro u ⟨hu, hu0, -⟩
      have hu' : φ u x ∈ N := hu
      by_cases hf : φ u x ∈ frontier N
      · obtain ⟨δ, hδ, h⟩ := hfr x hx u hu0 hf
        apply Filter.mem_of_superset (Ioo_mem_nhdsGT (show u < u + δ by linarith))
        intro v hv
        have := h (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [← hadd] at this
        simpa using this
      · have hi : φ u x ∈ interior N := by
          rw [frontier, hN.closure_eq] at hf
          by_contra hc
          exact hf ⟨hu', hc⟩
        have : (fun t => φ t x) ⁻¹' interior N ∈ nhds u :=
          (hcont x).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)
        exact nhdsWithin_le_nhds (Filter.mem_of_superset this fun v hv => (interior_subset (s := N) hv : φ v x ∈ N))
  exact key ⟨ht, le_rfl⟩
