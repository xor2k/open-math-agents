import OMAStatements.S_mo_177534

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hN _ _ _ ρ hirr hfixed
  obtain ⟨v, hv, hfix⟩ := hfixed
  let W : Submodule k V :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      zero_mem' := fun n _ => map_zero (ρ n)
      add_mem' := by
        intro x y hx hy n hn
        rw [map_add, hx n hn, hy n hn]
      smul_mem' := by
        intro a x hx n hn
        rw [map_smul, hx n hn] }
  have stable : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have e : n * g = g * (g⁻¹ * n * g) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    calc
      ρ n (ρ g w) = ρ (n * g) w := by rw [map_mul]; rfl
      _ = ρ g (ρ (g⁻¹ * n * g) w) := by rw [e, map_mul]; rfl
      _ = ρ g w := congrArg (ρ g) (hw _ (hN.conj_mem' n hn g))
  have top : W = ⊤ := by
    rcases hirr W stable with h | h
    · have hvW : v ∈ W := hfix
      rw [h, Submodule.mem_bot] at hvW
      exact (hv hvW).elim
    · exact h
  have trivialAction : ∀ n ∈ N, ∀ w : V, ρ n w = w := by
    intro n hn w
    have hw : w ∈ W := by rw [top]; exact Submodule.mem_top
    exact hw n hn
  have ker : N ≤ ρ.ker := by
    intro n hn
    change ρ n = 1
    exact LinearMap.ext (trivialAction n hn)
  exact ⟨trivialAction, QuotientGroup.lift N ρ ker, QuotientGroup.lift_mk N ker⟩
