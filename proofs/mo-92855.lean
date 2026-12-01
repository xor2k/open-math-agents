import OMAStatements.S_mo_92855

open scoped BigOperators
open Equiv

/-- A coprime power preserves the length of each cycle. -/
private lemma isConj_pow_of_coprime {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (k : ℕ) (hk : k.Coprime (orderOf σ)) : IsConj σ (σ ^ k) := by
  apply Perm.isConj_iff_cycleType_eq.mpr
  induction σ using Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ =>
      rw [hσ.cycleType, (hσ.pow_iff.mpr hk).cycleType, Perm.support_pow_coprime hk]
  | induction_disjoint σ τ hd _ hσ hτ =>
      rw [hd.orderOf] at hk
      rw [hd.cycleType_mul, hd.commute.mul_pow, (hd.pow_disjoint_pow k k).cycleType_mul,
        ← hσ (hk.of_dvd_right (Nat.dvd_lcm_left _ _)),
        ← hτ (hk.of_dvd_right (Nat.dvd_lcm_right _ _))]

/-- A finite-order complex endomorphism has an eigenbasis with roots of unity as eigenvalues. -/
private lemma trace_pow_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) {m : ℕ} (hm : 0 < m)
    (hf : f ^ m = 1) :
    ∃ (d : ℕ) (a : Fin d → ℂ), (∀ i, a i ^ m = 1) ∧
      ∀ k : ℕ, LinearMap.trace ℂ V (f ^ k) = ∑ i, a i ^ k := by
  classical
  have hss : f.IsSemisimple := by
    have hsep := Polynomial.separable_X_pow_sub_C (1 : ℂ)
      (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
    simp [hf]
  let S : Set V := {v | ∃ a : ℂ, v ∈ f.eigenspace a}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hss.iSup_eigenspace_eq_top]
    exact iSup_le fun a v hv => Submodule.subset_span ⟨a, hv⟩
  let b₀ := Module.Basis.ofSpan hS
  let := FiniteDimensional.fintypeBasisIndex b₀
  let b := b₀.reindex (Fintype.equivFin _)
  have hb (i : Fin _) : ∃ a : ℂ, b i ∈ f.eigenspace a :=
    Module.Basis.ofSpan_subset hS ⟨_, (Module.Basis.reindex_apply b₀ _ i).symm⟩
  choose a ha using hb
  have hp (i) (k : ℕ) : (f ^ k) (b i) = a i ^ k • b i :=
    Module.End.HasEigenvector.pow_apply ⟨ha i, b.ne_zero i⟩ k
  refine ⟨_, a, fun i => ?_, fun k => ?_⟩
  · have h := hp i m
    rw [hf, Module.End.one_apply] at h
    apply smul_left_injective ℂ (b.ne_zero i)
    simpa only [one_smul] using h.symm
  · rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp [LinearMap.toMatrix_apply, hp]

/-- A sum of roots of unity fixed by all coprime powers is a rational algebraic integer. -/
private lemma sum_roots_of_unity_integer {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (a : ι → ℂ) (ha : ∀ i, a i ^ m = 1)
    (hs : ∀ k : ℕ, k.Coprime m → (∑ i, a i ^ k) = ∑ i, a i) :
    ∃ c : ℤ, (c : ℂ) = ∑ i, a i := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := ℂ) (n := m)
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let : IsCyclotomicExtension {m} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (n := m) (K := ℚ) (L := ℂ) K hζ).mpr rfl
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton m ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let z : K := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f := K.val) hζ K.val.injective
  have he (i : ι) : ∃ e : ℕ, ζ ^ e = a i := by
    obtain ⟨e, _, he⟩ := hζ.eq_pow_of_pow_eq_one (ha i)
    exact ⟨e, he⟩
  choose e he using he
  let x : K := ∑ i, z ^ e i
  have hx : K.val x = ∑ i, a i := by
    simp [x, z, he]
  have hfixed (f : K ≃ₐ[ℚ] K) : f x = x := by
    let u := hz.autToPow ℚ f
    let k := (u : ZMod m).val
    have hk : k.Coprime m := ZMod.val_coe_unit_coprime u
    have hfz : f z = z ^ k := (hz.autToPow_spec ℚ f).symm
    apply K.val.injective
    simp only [x, map_sum, map_pow, hfz]
    change (∑ i, (ζ ^ k) ^ e i) = ∑ i, ζ ^ e i
    calc
      _ = ∑ i, a i ^ k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← pow_mul, Nat.mul_comm k, pow_mul, he]
      _ = ∑ i, a i := hs k hk
      _ = _ := by simp only [he]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hfixed
  have hq' : (q : ℂ) = ∑ i, a i := by
    simpa [hx] using congrArg K.val hq
  have hint : IsIntegral ℤ (∑ i, a i) := by
    apply IsIntegral.sum
    intro i _
    exact IsIntegral.of_pow hm (by rw [ha i]; exact isIntegral_one)
  obtain ⟨c, hc⟩ := hint.exists_int_iff_exists_rat.mp ⟨q, hq'.symm⟩
  exact ⟨c, hc.symm⟩

private lemma character_integer {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Perm (Fin n)) V) (σ : Perm (Fin n)) :
    ∃ c : ℤ, (c : ℂ) = ρ.character σ := by
  have hm : 0 < orderOf σ := orderOf_pos σ
  have hf : ρ σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨_, a, ha, htrace⟩ := trace_pow_sum (ρ σ) hm hf
  have hchar (k : ℕ) : ρ.character (σ ^ k) = ∑ i, a i ^ k := by
    rw [Representation.character, map_pow, htrace]
  have hσ : ρ.character σ = ∑ i, a i := by simpa using hchar 1
  rw [hσ]
  apply sum_roots_of_unity_integer hm a ha
  intro k hk
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_pow_of_coprime σ k hk)
  rw [← hchar, ← hσ, ← hτ, ρ.char_conj]

theorem OMA.solution : type_of% @OMA.S_mo_92855.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n V _ _ _ ρ _
    choose c hc using character_integer ρ
    refine ⟨c, hc, fun c' hc' => ?_⟩
    funext σ
    exact Int.cast_injective (α := ℂ) ((hc' σ).trans (hc σ).symm)
  · intro R _ n c A
    change (∑ σ : Perm (Fin n), Int.castRingHom R (c σ) *
      ∏ i, Int.castRingHom R (A i (σ i))) =
      Int.castRingHom R (∑ σ : Perm (Fin n), c σ * ∏ i, A i (σ i))
    simp only [map_sum, map_mul, map_prod]
  · intro R _ n A
    constructor
    · rw [← Matrix.det_transpose A, Matrix.det_apply']
      rfl
    · rw [← Matrix.permanent_transpose A]
      simp [OMA.S_mo_92855.immanant, Matrix.permanent]
