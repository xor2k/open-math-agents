import OMAStatements.S_mo_209391
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  constructor
  · intro X _ _ ⟨f, hf, hd, hs⟩ hT2
    apply hs
    have hc : IsCompact (Set.range f) := isCompact_range hf.continuous
    have hcl : IsClosed (Set.range f) := hc.isClosed
    have : Set.range f = Set.univ := by
      rw [← hcl.closure_eq]; exact hd.closure_range
    intro y
    have : y ∈ Set.range f := by rw [this]; trivial
    exact this
  · let f : CofiniteTopology ℕ → CofiniteTopology ℕ := fun n => CofiniteTopology.of (CofiniteTopology.of.symm n + 1)
    have hinj : Function.Injective f := by
      intro a b h
      have := congrArg CofiniteTopology.of.symm h
      simp only [f, Equiv.symm_apply_apply] at this
      exact CofiniteTopology.of.symm.injective (by omega)
    have hcont : Continuous f := by
      rw [continuous_def]
      intro s hs
      rw [CofiniteTopology.isOpen_iff] at hs ⊢
      intro hne
      obtain ⟨a, ha⟩ := hne
      have hn : s.Nonempty := ⟨_, ha⟩
      have := hs hn
      have h2 : (f ⁻¹' s)ᶜ = f ⁻¹' sᶜ := rfl
      rw [h2]
      exact Set.Finite.preimage hinj.injOn this
    have hrange : Set.range f = {CofiniteTopology.of 0}ᶜ := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩ h
        have := congrArg CofiniteTopology.of.symm h
        simp [f] at this
      · intro hy
        have : CofiniteTopology.of.symm y ≠ 0 := fun h => hy (by simp [← h])
        refine ⟨CofiniteTopology.of (CofiniteTopology.of.symm y - 1), ?_⟩
        simp only [f, Equiv.symm_apply_apply]
        have : CofiniteTopology.of.symm y - 1 + 1 = CofiniteTopology.of.symm y := by omega
        rw [this]; simp
    refine ⟨f, ⟨?_, hinj⟩, ?_, ?_⟩
    · refine ⟨(le_antisymm ?_ hcont.le_induced).symm⟩
      intro s hs
      rw [isOpen_induced_iff]
      by_cases he : s = ∅
      · exact ⟨∅, isOpen_empty, by simp [he]⟩
      · have hs' := (CofiniteTopology.isOpen_iff'.1 hs).resolve_left he
        refine ⟨(f '' sᶜ)ᶜ, ?_, ?_⟩
        · rw [CofiniteTopology.isOpen_iff]
          intro _
          simpa using hs'.image f
        · rw [Set.preimage_compl, Set.preimage_image_eq _ hinj, compl_compl]
    · rw [DenseRange, hrange]
      rw [dense_iff_closure_eq]
      have hcl : IsClosed (closure ({CofiniteTopology.of 0}ᶜ : Set (CofiniteTopology ℕ))) := isClosed_closure
      rcases CofiniteTopology.isClosed_iff.1 hcl with h | h
      · exact h
      · exfalso
        have hinf : ({CofiniteTopology.of 0}ᶜ : Set (CofiniteTopology ℕ)).Infinite :=
          (Set.finite_singleton _).infinite_compl
        exact hinf (h.subset subset_closure)
    · intro h
      have := h (CofiniteTopology.of 0)
      rw [← Set.mem_range, hrange] at this
      exact this rfl
