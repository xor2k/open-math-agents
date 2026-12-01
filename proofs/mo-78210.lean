import OMAStatements.S_mo_78210

open ValuativeRel OMA.S_mo_78210

theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  intro K _ _ _ _ χ hχ
  classical
  -- The square character evaluates the original character on squares of units.
  have hsign (u : (𝒪[K])ˣ) :
      value (χ ^ 2) u = 1 ↔ value χ u = 1 ∨ value χ u = -1 := by
    have hpull : value (χ ^ 2) u = value χ (u ^ 2) := by
      simp only [value, MonoidHom.pow_apply, map_pow]
    rw [hpull]
    simpa only [value, map_pow, Units.val_pow_eq_pow_val] using
      (sq_eq_one_iff (a := value χ u))
  have htrivial : ∀ u, AtLevel (Nat.find hχ) u → value (χ ^ 2) u = 1 :=
    fun u hu => (hsign u).mpr (Or.inl (Nat.find_spec hχ u hu))
  have hsq : ∃ n, ∀ (u : (𝒪[K])ˣ), AtLevel n u → value (χ ^ 2) u = 1 :=
    ⟨Nat.find hχ, htrivial⟩
  have hlevel (n : ℕ) : Nat.find hsq ≤ n ↔
      ∀ u, AtLevel n u → value χ u = 1 ∨ value χ u = -1 := by
    constructor
    · intro hn u hu
      -- The powers of the maximal ideal decrease as the level increases.
      have hu' : AtLevel (Nat.find hsq) u := Ideal.pow_le_pow_right hn hu
      exact (hsign u).mp (Nat.find_spec hsq u hu')
    · intro hn
      exact Nat.find_min' hsq (fun u hu => (hsign u).mpr (hn u hu))
  refine ⟨hsq, Nat.find_min' hsq htrivial, hlevel, ?_⟩
  rw [← hlevel (Nat.find hχ - 1)]
  omega
