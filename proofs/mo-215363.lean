import OMAStatements.S_mo_215363

open Cardinal Filter
open scoped Topology

-- The count of sequential limits is used in Nate Eldredge's answer to
-- https://mathoverflow.net/questions/299438/point-wise-limit-of-finite-valued-functions.
theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ h
  obtain ⟨D, hDense, hCard⟩ := h
  have existsSequence (x : V) :
      ∃ s : ℕ → D, Tendsto (fun n => (s n : V)) atTop (𝓝 x) := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hDense x)
    exact ⟨fun n => ⟨s n, hs n⟩, hlim⟩
  choose sequence hSequence using existsSequence
  have hInjective : Function.Injective sequence := by
    intro x y hxy
    exact tendsto_nhds_unique (hSequence x) (hxy ▸ hSequence y)
  calc
    Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hInjective
    _ = Cardinal.mk D ^ ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ ≤ κ ^ ℵ₀ := Cardinal.power_le_power_right hCard
