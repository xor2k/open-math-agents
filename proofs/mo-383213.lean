import OMAStatements.S_mo_383213

open Matrix

namespace OMA.S_mo_383213

private lemma commensurable_inf_right {G : Type*} [Group G]
    {A B N : Subgroup G} (h : A.Commensurable B) :
    (A ⊓ N).Commensurable (B ⊓ N) := by
  have aux : ∀ {X Y : Subgroup G}, X.relIndex Y ≠ 0 → (X ⊓ N).relIndex (Y ⊓ N) ≠ 0 := by
    intro X Y hXY
    have : (X.subgroupOf Y).FiniteIndex := ⟨hXY⟩
    have : Finite (↥Y ⧸ X.subgroupOf Y) := Subgroup.finite_quotient_of_finiteIndex
    let f : ↥(Y ⊓ N) ⧸ (X ⊓ N).subgroupOf (Y ⊓ N) → ↥Y ⧸ X.subgroupOf Y :=
      Quotient.lift
        (fun y : ↥(Y ⊓ N) => (QuotientGroup.mk ⟨y.1, y.2.1⟩ : ↥Y ⧸ X.subgroupOf Y))
        (fun y₁ y₂ hy => by
          change QuotientGroup.leftRel ((X ⊓ N).subgroupOf (Y ⊓ N)) y₁ y₂ at hy
          rw [QuotientGroup.leftRel_apply] at hy
          rw [QuotientGroup.eq]
          exact hy.1)
    have hf : Function.Injective f := by
      intro x y hxy
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      change (QuotientGroup.mk ⟨x.1, x.2.1⟩ : ↥Y ⧸ X.subgroupOf Y) =
        QuotientGroup.mk ⟨y.1, y.2.1⟩ at hxy
      rw [QuotientGroup.eq] at hxy ⊢
      exact ⟨hxy, N.mul_mem (N.inv_mem x.2.2) y.2.2⟩
    have : Finite (↥(Y ⊓ N) ⧸ (X ⊓ N).subgroupOf (Y ⊓ N)) := Finite.of_injective f hf
    exact Subgroup.index_ne_zero_of_finite
  exact ⟨aux h.1, aux h.2⟩

private def unionPolySet {σ : Type*} (S₁ S₂ : Set (MvPolynomial σ ℚ)) :
    Set (MvPolynomial σ ℚ) :=
  { r | ∃ p ∈ S₁, ∃ q ∈ S₂, r = p * q }

private lemma eval_unionPolySet_iff {σ : Type*} (S₁ S₂ : Set (MvPolynomial σ ℚ))
    (x : σ → ℚ) :
    (∀ r ∈ unionPolySet S₁ S₂, MvPolynomial.eval x r = 0) ↔
      (∀ p ∈ S₁, MvPolynomial.eval x p = 0) ∨ (∀ q ∈ S₂, MvPolynomial.eval x q = 0) := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩
    have hmul := h (p * q) ⟨p, hp, q, hq, rfl⟩
    rw [map_mul] at hmul
    exact mul_ne_zero hp0 hq0 hmul
  · rintro (h₁ | h₂) r ⟨p, hp, q, hq, rfl⟩
    · rw [map_mul, h₁ p hp, zero_mul]
    · rw [map_mul, h₂ q hq, mul_zero]

private lemma exists_finset_union_poly {α σ : Type*} [DecidableEq α]
    (s : Finset α) (F : α → Set (MvPolynomial σ ℚ)) :
    ∃ S : Set (MvPolynomial σ ℚ), ∀ x : σ → ℚ,
      (∀ p ∈ S, MvPolynomial.eval x p = 0) ↔
        ∃ a ∈ s, ∀ p ∈ F a, MvPolynomial.eval x p = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, fun x => ?_⟩
    simp
  | @insert a s ha ih =>
    rcases ih with ⟨S_s, hS_s⟩
    refine ⟨unionPolySet (F a) S_s, fun x => ?_⟩
    rw [eval_unionPolySet_iff, hS_s]
    simp [Finset.mem_insert]

private noncomputable def eqPoly {n : ℕ}
    (h h' : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ k : Fin n, MvPolynomial.X (i, k) * MvPolynomial.C ((h : Matrix (Fin n) (Fin n) ℚ) k j) -
  ∑ k : Fin n, MvPolynomial.C ((h' : Matrix (Fin n) (Fin n) ℚ) i k) * MvPolynomial.X (k, j)

private lemma eval_eqPoly_iff {n : ℕ}
    (g h h' : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    (∀ ij : Fin n × Fin n,
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) p.1 p.2)
        (eqPoly h h' ij.1 ij.2) = 0) ↔
      g * h = h' * g := by
  have heval : ∀ i j : Fin n,
      MvPolynomial.eval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) p.1 p.2)
        (eqPoly h h' i j) =
      ((g : Matrix (Fin n) (Fin n) ℚ) * (h : Matrix (Fin n) (Fin n) ℚ)) i j -
      ((h' : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ)) i j := by
    intro i j
    simp [eqPoly, Matrix.mul_apply]
  constructor
  · intro H
    ext i j
    have h0 := H (i, j)
    rw [heval i j, sub_eq_zero] at h0
    exact h0
  · intro H ⟨i, j⟩
    rw [heval i j, sub_eq_zero]
    have H' := congr_arg (fun m : Matrix.GeneralLinearGroup (Fin n) ℚ => (m : Matrix (Fin n) (Fin n) ℚ) i j) H
    simpa using H'

private lemma isAlgebraicOverQ_normalizer_finite {n : ℕ}
    (K : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)) [Finite K] :
    IsAlgebraicOverQ (Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))) := by
  classical
  let s : Finset (Matrix.GeneralLinearGroup (Fin n) ℚ) := Set.Finite.toFinset (Set.toFinite (K : Set _))
  have hs : ∀ x, x ∈ s ↔ x ∈ K := fun x => Set.Finite.mem_toFinset _
  let F : Matrix.GeneralLinearGroup (Fin n) ℚ →
      Matrix.GeneralLinearGroup (Fin n) ℚ → Set (MvPolynomial (Fin n × Fin n) ℚ) :=
    fun h h' => { p | ∃ ij : Fin n × Fin n, p = eqPoly h h' ij.1 ij.2 }
  have hF : ∀ h h' (g : Matrix.GeneralLinearGroup (Fin n) ℚ),
      (∀ p ∈ F h h', MvPolynomial.eval
        (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2) p = 0) ↔
      g * h = h' * g := by
    intro h h' g
    rw [← eval_eqPoly_iff]
    constructor
    · intro H ij
      exact H _ ⟨ij, rfl⟩
    · rintro H _ ⟨ij, rfl⟩
      exact H ij
  choose S_h hS_h using fun h : Matrix.GeneralLinearGroup (Fin n) ℚ =>
    exists_finset_union_poly s (F h)
  refine ⟨⋃ h ∈ K, S_h h, fun g => ?_⟩
  have hnorm : g ∈ Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) ↔
      ∀ h ∈ K, g * h * g⁻¹ ∈ K := by
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro H h hh
      exact (H h).mp hh
    · intro H h
      refine ⟨H h, fun hgh => ?_⟩
      let f : K → K := fun x => ⟨g * x.1 * g⁻¹, H x.1 x.2⟩
      have hf : Function.Injective f := by
        intro x y hxy
        ext1
        have hxy' : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congr_arg Subtype.val hxy
        simpa [mul_assoc] using hxy'
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨g * h * g⁻¹, hgh⟩
      have hx' : g * x.1 * g⁻¹ = g * h * g⁻¹ := congr_arg Subtype.val hx
      have hxh : x.1 = h := by simpa [mul_assoc] using hx'
      rw [← hxh]
      exact x.2
  rw [hnorm]
  simp only [Set.mem_iUnion, exists_prop, forall_exists_index, and_imp]
  constructor
  · intro H p h hh hpS
    have hmem : g * h * g⁻¹ ∈ K := H h hh
    have hex : ∃ h' ∈ s, ∀ q ∈ F h h',
        MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2) q = 0 := by
      refine ⟨g * h * g⁻¹, (hs _).mpr hmem, ?_⟩
      rw [hF]
      simp [mul_assoc]
    exact (hS_h h _).mpr hex p hpS
  · intro H h hh
    have hex := (hS_h h _).mp (fun p hpS => H p h hh hpS)
    rcases hex with ⟨h', hh', hgh⟩
    rw [hF] at hgh
    have : g * h * g⁻¹ = h' := by
      calc g * h * g⁻¹ = (h' * g) * g⁻¹ := by rw [hgh]
        _ = h' := by simp [mul_assoc]
    rw [this]
    exact (hs h').mp hh'

end OMA.S_mo_383213

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ ⟨n, G, ⟨S_G, hS_G⟩, ι, hι_inj, hι_le, hι_comm⟩ H hH_fin
  let H_GL : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) := H.map ι
  have : Finite H_GL := by
    have : Function.Surjective (fun x : H => (⟨ι x.1, x.1, x.2, rfl⟩ : H_GL)) := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact Finite.of_surjective _ this
  obtain ⟨S_N, hS_N⟩ := OMA.S_mo_383213.isAlgebraicOverQ_normalizer_finite H_GL
  let N_G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) :=
    G ⊓ Subgroup.normalizer (H_GL : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
  refine ⟨n, N_G, ⟨S_G ∪ S_N, fun g => ?_⟩, ?_⟩
  · simp only [N_G, Subgroup.mem_inf, hS_G, hS_N, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ p (hp | hp)
      · exact h1 p hp
      · exact h2 p hp
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · let ι' : Subgroup.normalizer (H : Set Γ) →* Matrix.GeneralLinearGroup (Fin n) ℚ :=
      ι.comp (Subgroup.normalizer (H : Set Γ)).subtype
    refine ⟨ι', ?_, ?_, ?_⟩
    · exact hι_inj.comp Subtype.coe_injective
    · rintro _ ⟨x, rfl⟩
      refine ⟨hι_le ⟨x.1, rfl⟩, ?_⟩
      change ι' x ∈ Subgroup.normalizer (H_GL : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
      rw [Subgroup.mem_normalizer_iff]
      intro y
      have hx := (Subgroup.mem_normalizer_iff.mp x.2)
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨x.1 * h * x.1⁻¹, (hx h).mp hh, ?_⟩
        simp [map_mul, map_inv, ι']
      · rintro ⟨h, hh, hy⟩
        have h_eq : ι x.1 * y * (ι x.1)⁻¹ = ι h := hy.symm
        have hy_eq : y = ι (x.1⁻¹ * h * x.1) := by
          calc y = (ι x.1)⁻¹ * (ι x.1 * y * (ι x.1)⁻¹) * ι x.1 := by simp [mul_assoc]
            _ = (ι x.1)⁻¹ * ι h * ι x.1 := by rw [h_eq]
            _ = ι (x.1⁻¹ * h * x.1) := by simp [map_mul, map_inv]
        rw [hy_eq]
        refine ⟨x.1⁻¹ * h * x.1, ?_, rfl⟩
        have hxinv := (Subgroup.mem_normalizer_iff.mp (inv_mem x.2)) h
        simpa using hxinv.mp hh
    · have h_range : ι'.range = ι.range ⊓ Subgroup.normalizer (H_GL : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) := by
        ext y
        simp only [MonoidHom.mem_range, Subgroup.mem_inf, ι', MonoidHom.comp_apply,
          Subgroup.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨x, rfl⟩, ?_⟩
          rw [Subgroup.mem_normalizer_iff]
          intro z
          have hxm := Subgroup.mem_normalizer_iff.mp hx
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨x * h * x⁻¹, (hxm h).mp hh, by simp [map_mul, map_inv]⟩
          · rintro ⟨h, hh, hz⟩
            have hz_eq : z = ι (x⁻¹ * h * x) := by
              calc z = (ι x)⁻¹ * (ι x * z * (ι x)⁻¹) * ι x := by simp [mul_assoc]
                _ = (ι x)⁻¹ * ι h * ι x := by rw [← hz]
                _ = ι (x⁻¹ * h * x) := by simp [map_mul, map_inv]
            rw [hz_eq]
            refine ⟨x⁻¹ * h * x, ?_, rfl⟩
            simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hx) h).mp hh
        · rintro ⟨⟨x, rfl⟩, hx_norm⟩
          refine ⟨x, ?_, rfl⟩
          rw [Subgroup.mem_normalizer_iff]
          intro h
          have hxm := Subgroup.mem_normalizer_iff.mp hx_norm (ι h)
          constructor
          · intro hh
            have h1 : ι h ∈ H_GL := ⟨h, hh, rfl⟩
            obtain ⟨h', hh', hh'_eq⟩ := hxm.mp h1
            have : ι (x * h * x⁻¹) = ι h' := by simpa [map_mul, map_inv] using hh'_eq.symm
            rw [hι_inj this]
            exact hh'
          · intro hh
            have h1 : ι x * ι h * (ι x)⁻¹ ∈ H_GL := ⟨x * h * x⁻¹, hh, by simp [map_mul, map_inv]⟩
            obtain ⟨h', hh', hh'_eq⟩ := hxm.mpr h1
            rw [hι_inj hh'_eq.symm]
            exact hh'
      rw [h_range]
      have h_inf : N_G ⊓ OMA.S_mo_383213.intPoints n =
          (G ⊓ OMA.S_mo_383213.intPoints n) ⊓
            Subgroup.normalizer (H_GL : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) := by
        simp only [N_G, inf_assoc, inf_left_comm, inf_comm]
      rw [h_inf]
      exact OMA.S_mo_383213.commensurable_inf_right hι_comm
