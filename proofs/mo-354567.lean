import OMAStatements.S_mo_354567

open Filter OMA.S_mo_354567

/- Wojowu's argument compares the two domination relations using the cofinite sets
in a free ultrafilter. See https://mathoverflow.net/questions/230942. -/
theorem OMA.solution : type_of% @OMA.S_mo_354567.main := by
  intro U hFree
  have hFilter : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop, le_cofinite_iff_compl_singleton_mem]
    intro n
    exact Ultrafilter.compl_mem_iff_notMem.2 (by simpa using hFree ({n} : Finset ℕ))
  have hDom {F : Set (ℕ → ℕ)} (hF : Dominating F) : UDominating U F := by
    intro g
    obtain ⟨f, hf, hgf⟩ := hF g
    exact ⟨f, hf, hFilter hgf⟩
  have hUnbounded {F : Set (ℕ → ℕ)} (hF : UDominating U F) : Unbounded F := by
    intro g
    obtain ⟨f, hf, hgf⟩ := hF (fun n => g n + 1)
    refine ⟨f, hf, fun hfg => ?_⟩
    have hfgU : f ≤ᶠ[(U : Filter ℕ)] g := hFilter hfg
    obtain ⟨n, h₁, h₂⟩ := (hgf.and hfgU).exists
    exact Nat.not_succ_le_self (g n) (h₁.trans h₂)
  have hDomUniv : Dominating Set.univ := by
    intro g
    exact ⟨g, Set.mem_univ _, EventuallyLE.rfl⟩
  unfold b cofGerm d
  constructor
  · refine csInf_le_csInf' ⟨_, Set.univ, hDom hDomUniv, rfl⟩ ?_
    rintro c ⟨F, hF, rfl⟩
    exact ⟨F, hUnbounded hF, rfl⟩
  · refine csInf_le_csInf' ⟨_, Set.univ, hDomUniv, rfl⟩ ?_
    rintro c ⟨F, hF, rfl⟩
    exact ⟨F, hDom hF, rfl⟩
