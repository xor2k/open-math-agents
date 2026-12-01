import OMAStatements.S_mo_375627

namespace OMA.S_mo_375627

private def tailIdeal (n : ℕ) : Ideal SequenceRing where
  carrier := {f | ∀ k < n, f k = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro k hk
    change f k + g k = 0
    rw [hf k hk, hg k hk, add_zero]
  smul_mem' r f hf := by
    intro k hk
    change r k * f k = 0
    rw [hf k hk, mul_zero]

private theorem not_artinian : ¬ IsArtinianRing SequenceRing := by
  intro h
  exact not_strictAnti_of_wellFoundedLT tailIdeal <| strictAnti_nat_of_succ_lt fun n ↦ by
    refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.lt_succ_of_lt hk)) ?_
    intro hEq
    let f : SequenceRing := fun k ↦ if k = n then 1 else 0
    have hf : f ∈ tailIdeal n := fun k hk ↦ if_neg hk.ne
    have hf' : f ∈ tailIdeal (n + 1) := hEq.symm ▸ hf
    have hz : f n = 0 := hf' n (Nat.lt_succ_self n)
    simp [f] at hz

private theorem fg_span_idempotent (I : Ideal SequenceRing) (hI : I.FG) :
    ∃ e : SequenceRing, IsIdempotentElem e ∧ I = Ideal.span {e} := by
  classical
  obtain ⟨s, rfl⟩ := hI
  -- The sum of squares is nonzero at exactly the coordinates supporting a generator.
  let a : SequenceRing := ∑ f ∈ s, f ^ 2
  let e : SequenceRing := fun k ↦ if a k = 0 then 0 else 1
  have ha : a ∈ Ideal.span (s : Set SequenceRing) :=
    Submodule.sum_mem _ fun f hf ↦
      sq f ▸ Ideal.mul_mem_left _ f (Ideal.subset_span hf)
  have he : e ∈ Ideal.span (s : Set SequenceRing) := by
    have h : (fun k ↦ (a k)⁻¹ : SequenceRing) * a = e := by
      funext k
      change (a k)⁻¹ * a k = if a k = 0 then 0 else 1
      by_cases hk : a k = 0 <;> simp [hk]
    rw [← h]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨e, ?_, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · show e * e = e
    funext k
    change e k * e k = e k
    by_cases hk : a k = 0 <;> simp [e, hk]
  · intro f hf
    apply Ideal.mem_span_singleton.mpr
    refine ⟨f, ?_⟩
    funext k
    change f k = e k * f k
    by_cases hk : a k = 0
    · have hsum : ∑ g ∈ s, (g k) ^ 2 = 0 := by
        simpa [a, Finset.sum_apply] using hk
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ sq_nonneg (g k))).mp hsum f hf
      have hz : f k = 0 := by simpa using hsq
      simp [e, hk, hz]
    · simp [e, hk]
  · intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact he

private theorem projective_completion_of_idempotent {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Projective R M]
    (I : Ideal R) (e : R) (he : IsIdempotentElem e) (hI : I = Ideal.span {e}) :
    Module.Projective R (AdicCompletion I M) := by
  have hpow (n : ℕ) (hn : n ≠ 0) : I ^ n = I := by
    rw [hI, Ideal.span_singleton_pow, he.pow_eq hn]
  -- A Cauchy sequence is constant modulo the positive powers of the ideal.
  have hsurj : Function.Surjective (AdicCompletion.of I M) :=
    AdicCompletion.of_surjective_iff.mpr ⟨fun f hf ↦ ⟨f 1, fun n ↦ by
      cases n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact SModEq.top
      | succ n =>
        rw [hpow _ (Nat.succ_ne_zero n)]
        simpa only [pow_one] using (hf (Nat.succ_le_succ (Nat.zero_le n))).symm⟩⟩
  -- Multiplication by the complementary idempotent factors through the first quotient.
  let P : Submodule R M := I ^ (1 : ℕ) • ⊤
  let f : M →ₗ[R] M := LinearMap.lsmul R M (1 - e)
  have hkill : P ≤ f.ker := by
    change (I ^ (1 : ℕ) • ⊤ : Submodule R M) ≤ _
    rw [pow_one]
    refine Submodule.smul_le.mpr ?_
    intro r hr x _
    rw [hI, Ideal.mem_span_singleton] at hr
    obtain ⟨a, rfl⟩ := hr
    change (1 - e) • ((e * a) • x) = 0
    have hz : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    rw [smul_smul, ← mul_assoc, hz, zero_mul, zero_smul]
  let sectionMap := (P.liftQ f hkill).comp (AdicCompletion.eval I M 1)
  apply Module.Projective.of_split sectionMap (AdicCompletion.of I M)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have he_mem : e ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self e
  have hz : AdicCompletion.of I M (e • x) = 0 := by
    apply AdicCompletion.ext
    intro n
    change Submodule.mkQ (I ^ n • ⊤ : Submodule R M) (e • x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [hpow _ (Nat.succ_ne_zero n)]
      exact Submodule.smul_mem_smul he_mem Submodule.mem_top
  change AdicCompletion.of I M ((1 - e) • x) = AdicCompletion.of I M x
  rw [sub_smul, one_smul, map_sub, hz, sub_zero]

end OMA.S_mo_375627

theorem OMA.solution : type_of% @OMA.S_mo_375627.main := by
  refine ⟨S_mo_375627.not_artinian, ?_⟩
  intro I hI M _ _ _
  obtain ⟨e, he, hspan⟩ := S_mo_375627.fg_span_idempotent I hI
  exact S_mo_375627.projective_completion_of_idempotent I e he hspan
