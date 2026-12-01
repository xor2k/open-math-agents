import OMAStatements.S_mo_302055

open Set

theorem OMA.solution : type_of% @OMA.S_mo_302055.main := by
  constructor
  · intro h
    have hNat : IsCompact (univ : Set ℕ) := by
      have hsurj : Function.Surjective (Prod.fst : ℕ × Circle → ℕ) :=
        fun n => ⟨(n, 1), rfl⟩
      simpa only [image_univ, hsurj.range_eq] using h.image continuous_fst
    exact infinite_univ (isCompact_iff_finite.mp hNat)
  · let f : ℕ → ℂ := fun n => if n = 0 then 1 else 0
    let p : C(ℕ × Circle, ℂ) :=
      ⟨f ∘ Prod.fst, continuous_of_discreteTopology.comp continuous_fst⟩
    have hp (x : ℕ × Circle) : p x = if x.1 = 0 then 1 else 0 := rfl
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · have hs : Function.support (p : ℕ × Circle → ℂ) = {0} ×ˢ (univ : Set Circle) := by
        ext x
        by_cases hx : x.1 = 0 <;> simp [Function.mem_support, hp, hx]
      change IsCompact (closure (Function.support (p : ℕ × Circle → ℂ)))
      rw [hs, (isClosed_singleton.prod isClosed_univ).closure_eq]
      exact isCompact_singleton.prod isCompact_univ
    · intro h
      have he := DFunLike.congr_fun h (0, (1 : Circle))
      simp [hp] at he
    · ext x
      by_cases hx : x.1 = 0 <;> simp [hp, hx]
    · ext x
      by_cases hx : x.1 = 0 <;> simp [hp, hx]
