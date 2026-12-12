import OMAStatements.S_mo_368381

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  let embed : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ :=
    (Filter.Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ)
  have h_atTop : (U : Filter ℕ) ≤ Filter.atTop := hU.trans_eq Nat.cofinite_eq_atTop
  have h_embed : ∀ r : ℝ, embed r = Filter.Germ.ofFun (fun _ : ℕ => r) := fun _ => rfl
  let ω : Filter.Germ (U : Filter ℕ) ℝ := Filter.Germ.ofFun (fun n : ℕ => (n : ℝ))
  let ε : Filter.Germ (U : Filter ℕ) ℝ := Filter.Germ.ofFun (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
  have hω : ∀ r : ℝ, embed r < ω := by
    intro r
    rw [h_embed]
    refine Filter.Germ.coe_lt.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_gt r
    exact h_atTop (Filter.eventually_atTop.mpr ⟨N, fun n hn => hN.trans_le (Nat.cast_le.mpr hn)⟩)
  have hε_pos : 0 < ε := by
    change Filter.Germ.ofFun (fun _ : ℕ => (0 : ℝ)) < ε
    refine Filter.Germ.coe_lt.mpr ?_
    exact Filter.Eventually.of_forall fun n => inv_pos.mpr (by positivity)
  have hε_lt : ∀ r : ℝ, 0 < r → ε < embed r := by
    intro r hr
    rw [h_embed]
    refine Filter.Germ.coe_lt.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine h_atTop (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    rw [one_div] at hN
    calc
      ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
        gcongr
      _ < r := hN
  refine ⟨embed, ?_, ?_, ⟨ε, hε_pos, hε_lt⟩, ⟨ω, hω⟩⟩
  · intro a b hab
    rw [h_embed, h_embed]
    exact Filter.Germ.coe_lt.mpr (Filter.Eventually.of_forall fun _ => hab)
  · intro hsurj
    obtain ⟨r, hr⟩ := hsurj ω
    exact (hω r).ne hr
