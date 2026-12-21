import OMAStatements.S_mo_376700

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  have nontrivial_pi_iff : ∀ α : Type, Nontrivial (α → ℂ) ↔ Nonempty α := fun α =>
    ⟨fun ⟨_, _, hfg⟩ => Classical.byContradiction fun h =>
      hfg (funext fun x => (h ⟨x⟩).elim),
     fun ⟨x⟩ => ⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h x)⟩⟩
  have nontrivial_dual_pi_iff : ∀ α : Type, Nontrivial (Module.Dual ℂ (α → ℂ)) ↔ Nonempty α :=
    fun α =>
      ⟨fun ⟨_, _, hφψ⟩ => Classical.byContradiction fun h =>
        hφψ (LinearMap.ext fun f => by
          have hf : f = 0 := funext fun x => (h ⟨x⟩).elim
          rw [hf, map_zero, map_zero]),
       fun ⟨x⟩ => ⟨0,
        { toFun := fun f => f x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl },
        fun h => zero_ne_one (LinearMap.congr_fun h (fun _ => 1))⟩⟩
  have fibre_eq_span : ∀ {r s : ℕ} {A : Fin (s + 1) → OMA.S_mo_376700.V r} {i₀ : Fin (s + 1)},
      A i₀ ≠ 0 → ∀ {L : Submodule ℂ (OMA.S_mo_376700.V r)},
      L ∈ OMA.S_mo_376700.fibre A → L = Submodule.span ℂ {A i₀} := by
    intro r s A i₀ hi₀ L hL
    rcases hL with ⟨⟨v, _, rfl⟩, hmem⟩
    rcases Submodule.mem_span_singleton.mp (hmem i₀) with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h => hi₀ (by rw [← hc, h, zero_smul])
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hmem i₀
  intro r s hr hrs
  have hstalk : ∀ j : ℤ, Nontrivial (OMA.S_mo_376700.stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2 * (i : ℤ) - ((r : ℤ) + s + 1) := by
    intro j
    rw [nontrivial_pi_iff]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hj⟩⟩
      dsimp at hj
      exact ⟨i, by omega, by omega⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨⟨⟨i, by omega⟩, by dsimp; omega⟩⟩
  have hcostalk : ∀ j : ℤ, Nontrivial (OMA.S_mo_376700.costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ) + s + 1 - 2 * (i : ℤ) := by
    intro j
    rw [nontrivial_dual_pi_iff]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hj⟩⟩
      dsimp at hj
      exact ⟨i, by omega, by omega⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨⟨⟨i, by omega⟩, by dsimp; omega⟩⟩
  refine ⟨?_, ?_, by omega, hstalk, hcostalk, ?_⟩
  · ext L
    simp [OMA.S_mo_376700.fibre]
  · intro A hA ⟨L₀, hL₀⟩
    have ⟨i₀, hi₀⟩ : ∃ i, A i ≠ 0 :=
      Classical.not_forall.mp fun h => hA (funext h)
    refine ⟨L₀, hL₀, fun L hL => ?_⟩
    rw [fibre_eq_span hi₀ hL, fibre_eq_span hi₀ hL₀]
  · intro k
    constructor
    · by_cases hk : -((r : ℤ) + s + 1) = k
      · exact ⟨2 - ((r : ℤ) + s + 1), by omega, (hstalk _).mpr ⟨1, hr, by omega⟩⟩
      · exact ⟨-((r : ℤ) + s + 1), hk, (hstalk _).mpr ⟨0, by omega, by omega⟩⟩
    · by_cases hk : (r : ℤ) + s + 1 = k
      · exact ⟨(r : ℤ) + s + 1 - 2, by omega, (hcostalk _).mpr ⟨1, hr, by omega⟩⟩
      · exact ⟨(r : ℤ) + s + 1, hk, (hcostalk _).mpr ⟨0, by omega, by omega⟩⟩
