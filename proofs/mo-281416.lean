import OMAStatements.S_mo_281416

open OMA.S_mo_281416

theorem OMA.solution : type_of% @OMA.S_mo_281416.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ x y z t
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hneg : ∀ a : R, -a = a := fun a => by
      have : a + a = 0 := by linear_combination h2 * a
      exact eq_neg_of_add_eq_zero_left this |>.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [dFdx, hneg]
    · simp [dFdy, hneg]
    · simp [dFdz, h2]
    · simp [dFdt, h2, hneg]
  · intro R _ _ x y t c hS hc
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    constructor
    · unfold onSurface at hS ⊢
      calc
        (t + c) ^ 2 - (t + c) = (t ^ 2 - t) + (c ^ 2 - c) + 2 * (t * c) := by ring
        _ = x * y + 0 + 0 := by rw [hS, hc, sub_self, h2, zero_mul]
        _ = x * y := by ring
    · intro h
      have := congrArg (fun a => a - t) h
      simpa using this
  · intro R _ _ _ x y z t
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hneg : ∀ a : R, -a = a := fun a => by
      have : a + a = 0 := by linear_combination h2 * a
      exact (eq_neg_of_add_eq_zero_left this).symm
    constructor
    · rintro ⟨hF, hx, hy, hz, ht⟩
      have hx0 : x = 0 := by simpa [dFdy, hneg] using hy
      have hy0 : y = 0 := by simpa [dFdx, hneg] using hx
      have hz2 : z ^ 2 = 0 := by simpa [dFdt, h2, hneg] using ht
      have hz0 : z = 0 := IsReduced.eq_zero z ⟨2, hz2⟩
      have ht2 : t ^ 2 = 0 := by
        simpa [homF, hx0, hy0, hz0] using hF
      have ht0 : t = 0 := IsReduced.eq_zero t ⟨2, ht2⟩
      exact ⟨hx0, hy0, hz0, ht0⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp [homF, dFdx, dFdy, dFdz, dFdt]
  · intro K _ _
    let e0 : Fin 4 → K := ![1, 0, 0, 0]
    let e2 : Fin 4 → K := ![0, 0, 1, 0]
    let L : Submodule K (Fin 4 → K) := Submodule.span K {e0, e2}
    have hli : LinearIndependent K ![e0, e2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h2 := congrFun hg 2
      simp [Fin.sum_univ_two, e0, e2] at h0 h2
      intro i
      fin_cases i <;> assumption
    have hrange : Set.range ![e0, e2] = {e0, e2} := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (rfl | rfl) <;> [left; right] <;> rfl
    have hdim : Module.finrank K L = 2 := by
      change Module.finrank K (Submodule.span K {e0, e2}) = 2
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    refine ⟨hdim, e0, Submodule.subset_span (Or.inl rfl), e2, Submodule.subset_span (Or.inr rfl), ?_⟩
    simp [symplForm, e0, e2]
