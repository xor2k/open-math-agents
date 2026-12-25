import OMAStatements.S_mo_378153

open OMA.S_mo_378153

namespace O269B

theorem powmod {K : Type} [Field K] {z : K} {n : ℕ+} (h : IsPrimitiveRoot z n) (a b : ℕ) :
    z ^ a = z ^ b ↔ a ≡ b [MOD n] := by
  rw [(h.isOfFinOrder n.ne_zero).pow_eq_pow_iff_modEq, ← h.eq_orderOf]

theorem act_mem {K : Type} [Field K] (u : ℕ+ → ℕ) (hu : u ∈ ProfUnit) (ζ : ℕ+ → K)
    (hζ : ζ ∈ RootSystem K) : act u ζ ∈ RootSystem K := by
  refine ⟨fun n => (hζ.1 n).pow_of_coprime _ (hu.1 n), fun m n => ?_⟩
  simp only [act]
  rw [pow_right_comm, hζ.2 m n]
  exact (powmod (hζ.1 n) _ _).2 (hu.2 m n)

theorem torsor {K : Type} [Field K] (ζ : ℕ+ → K) (hζ : ζ ∈ RootSystem K) (ξ : ℕ+ → K)
    (hξ : ξ ∈ RootSystem K) : ∃ u ∈ ProfUnit, ξ = act u ζ := by
  have ex : ∀ n : ℕ+, ∃ i : ℕ, ζ n ^ i = ξ n := by
    intro n
    have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    obtain ⟨i, -, hi⟩ := (hζ.1 n).eq_pow_of_pow_eq_one (hξ.1 n).pow_eq_one
    exact ⟨i, hi⟩
  choose u hu using ex
  refine ⟨u, ⟨fun n => ?_, fun m n => ?_⟩, funext fun n => (hu n).symm⟩
  · have h := hξ.1 n
    rw [← hu n] at h
    exact ((hζ.1 n).pow_iff_coprime n.pos _).1 h
  · have h := hξ.2 m n
    rw [← hu, ← hu, pow_right_comm, hζ.2 m n] at h
    exact (powmod (hζ.1 n) _ _).1 h

theorem map_mem {K : Type} [Field K] (σ : K ≃+* K) (ζ : ℕ+ → K) (hζ : ζ ∈ RootSystem K) :
    (fun n => σ (ζ n)) ∈ RootSystem K := by
  refine ⟨fun n => (hζ.1 n).map_of_injective σ.injective, fun m n => ?_⟩
  simp only
  rw [← map_pow, hζ.2 m n]

/-- the standard root system in C -/
noncomputable def cz (n : ℕ+) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℕ))

theorem cz_prim (n : ℕ+) : IsPrimitiveRoot (cz n) n := Complex.isPrimitiveRoot_exp n n.ne_zero

theorem cz_compat (m n : ℕ+) : cz (m * n) ^ (m : ℕ) = cz n := by
  simp only [cz]
  rw [← Complex.exp_nat_mul]
  congr 1
  have hm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [PNat.mul_coe, Nat.cast_mul]
  field_simp

theorem cz_mem (n : ℕ+) : cz n ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff']
  exact ((cz_prim n).isIntegral n.pos).tower_top

end O269B

open O269B in
theorem OMA.solution : type_of% @OMA.S_mo_378153.main := by
  have eA : (DivisionRing.toRatAlgebra : Algebra ℚ (AlgebraicClosure ℚ)) =
      @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ) := Subsingleton.elim _ _
  have iA : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    rw [eA]; infer_instance
  have iN : Normal ℚ (AlgebraicClosure ℚ) := by
    rw [eA]; infer_instance
  have iC : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := by
    rw [show (DivisionRing.toRatAlgebra : Algebra ℚ (algebraicClosure ℚ ℂ)) =
      (algebraicClosure ℚ ℂ).algebra' from Subsingleton.elim _ _]
    exact algebraicClosure.isAlgClosure ℚ ℂ
  refine ⟨fun K _ u hu ζ hζ => act_mem u hu ζ hζ, fun K _ ζ hζ ξ hξ => torsor ζ hζ ξ hξ,
    ?_, ?_, ?_, ?_⟩
  · intro K _ ζ hζ u _ v _
    constructor
    · intro h n
      exact (powmod (hζ.1 n) _ _).1 (congrFun h n)
    · intro h
      funext n
      exact (powmod (hζ.1 n) _ _).2 (h n)
  · intro K _ σ
    by_cases hne : (RootSystem K).Nonempty
    · obtain ⟨ζ0, h0⟩ := hne
      obtain ⟨u, hu, hσ⟩ := torsor ζ0 h0 _ (map_mem σ ζ0 h0)
      refine ⟨u, hu, fun ζ hζ => ?_⟩
      obtain ⟨a, -, rfl⟩ := torsor ζ0 h0 ζ hζ
      funext n
      have h1 := congrFun hσ n
      simp only [act] at h1 ⊢
      rw [map_pow, h1, ← pow_mul, ← pow_mul, mul_comm]
    · refine ⟨fun _ => 1, ⟨fun n => Nat.coprime_one_left _, fun m n => rfl⟩, fun ζ hζ => ?_⟩
      exact absurd ⟨ζ, hζ⟩ hne
  · let e := IsAlgClosure.equiv ℚ (algebraicClosure ℚ ℂ) (AlgebraicClosure ℚ)
    refine ⟨fun n => e ⟨cz n, cz_mem n⟩, fun n => ?_, fun m n => ?_⟩
    · refine IsPrimitiveRoot.map_of_injective ?_ e.injective
      rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
      exact cz_prim n
    · simp only
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      exact cz_compat m n
  · intro ζ hζ u hu N
    have hN := hζ.1 N
    have h1 : minpoly ℚ (ζ N ^ u N) = minpoly ℚ (ζ N) := by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat hN N.pos,
        ← Polynomial.cyclotomic_eq_minpoly_rat (hN.pow_of_coprime _ (hu.1 N)) N.pos]
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (AlgebraicClosure ℚ)).1 h1
    beta_reduce at hσ
    rw [AlgEquiv.smul_def] at hσ
    refine ⟨σ.toRingEquiv, fun m n hmn => ?_⟩
    simp only [AlgEquiv.coe_ringEquiv]
    have hz : ζ n = ζ N ^ (m : ℕ) := by rw [← hmn, hζ.2 m n]
    rw [hz, map_pow, hσ, pow_right_comm, ← hz]
    rw [← hmn]
    exact (powmod (hζ.1 n) _ _).2 (hu.2 m n)
