import OMAStatements.S_mo_445218

open OMA.S_mo_445218

open Cardinal

namespace OMA.P_mo_445218

/-- In an algebraically closed field of characteristic zero any two elements transcendental over ℚ
are exchanged by a field automorphism. -/
theorem exists_aut {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (j₁ j₂ : K)
    (h₁ : Transcendental ℚ j₁) (h₂ : Transcendental ℚ j₂) :
    ∃ σ : K ≃+* K, σ j₁ = j₂ := by
  classical
  have a₁ : AlgebraicIndepOn ℚ (id : K → K) ({j₁} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨j₁, rfl⟩ : ({j₁} : Set K))).mpr h₁
  have a₂ : AlgebraicIndepOn ℚ (id : K → K) ({j₂} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨j₂, rfl⟩ : ({j₂} : Set K))).mpr h₂
  obtain ⟨s, hs₁, hs⟩ := exists_isTranscendenceBasis_superset a₁
  obtain ⟨t, ht₁, ht⟩ := exists_isTranscendenceBasis_superset a₂
  have m₁ : j₁ ∈ s := hs₁ (Set.mem_singleton j₁)
  have m₂ : j₂ ∈ t := ht₁ (Set.mem_singleton j₂)
  obtain ⟨e₀⟩ := Cardinal.eq.1 (hs.cardinalMk_eq ht)
  let e : s ≃ t := e₀.trans (Equiv.swap (e₀ ⟨j₁, m₁⟩) ⟨j₂, m₂⟩)
  have he : e ⟨j₁, m₁⟩ = ⟨j₂, m₂⟩ := by
    show Equiv.swap (e₀ ⟨j₁, m₁⟩) ⟨j₂, m₂⟩ (e₀ ⟨j₁, m₁⟩) = _
    exact Equiv.swap_apply_left _ _
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) ≃+*
      Algebra.adjoin ℚ (Set.range ((↑) : t → K)) :=
    (hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv ℚ e).trans ht.1.aevalEquiv)).toRingEquiv
  have k₁ : algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) K
      (hs.1.aevalEquiv (MvPolynomial.X ⟨j₁, m₁⟩)) = j₁ := by
    rw [AlgebraicIndependent.algebraMap_aevalEquiv]
    simp
  have k₂ : algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : t → K))) K
      (ht.1.aevalEquiv (MvPolynomial.X ⟨j₂, m₂⟩)) = j₂ := by
    rw [AlgebraicIndependent.algebraMap_aevalEquiv]
    simp
  have k₃ : E (hs.1.aevalEquiv (MvPolynomial.X ⟨j₁, m₁⟩)) =
      ht.1.aevalEquiv (MvPolynomial.X ⟨j₂, m₂⟩) := by
    show ht.1.aevalEquiv (MvPolynomial.renameEquiv ℚ e
      (hs.1.aevalEquiv.symm (hs.1.aevalEquiv (MvPolynomial.X ⟨j₁, m₁⟩)))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, he]
  refine ⟨IsAlgClosure.equivOfEquiv K K E, ?_⟩
  calc IsAlgClosure.equivOfEquiv K K E j₁
      = IsAlgClosure.equivOfEquiv K K E (algebraMap _ K
          (hs.1.aevalEquiv (MvPolynomial.X ⟨j₁, m₁⟩))) := by rw [k₁]
    _ = algebraMap _ K (E (hs.1.aevalEquiv (MvPolynomial.X ⟨j₁, m₁⟩))) :=
        IsAlgClosure.equivOfEquiv_algebraMap K K E _
    _ = j₂ := by rw [k₃, k₂]

/-- A Hausdorff first countable space with a dense image of X has at most as many points as there are
sequences in X. -/
theorem card_le_seq {X Y : Type} [TopologicalSpace Y] [T2Space Y] [FrechetUrysohnSpace Y]
    (f : X → Y) (hf : DenseRange f) : #Y ≤ #X ^ ℵ₀ := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · rw [Cardinal.mk_eq_zero Y]
    exact zero_le
  let g : (ℕ → X) → Y := fun u =>
    if h : ∃ y, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds y) then h.choose else y₀
  have hg : Function.Surjective g := by
    intro y
    have hy : y ∈ closure (Set.range f) := hf y
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose u hu using hx
    refine ⟨u, ?_⟩
    have hlim' : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds y) := by
      have hfu : (fun n => f (u n)) = x := funext hu
      rw [hfu]
      exact hlim
    have h : ∃ y, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds y) := ⟨y, hlim'⟩
    show (if h : ∃ y, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds y)
      then h.choose else y₀) = y
    rw [dif_pos h]
    exact tendsto_nhds_unique h.choose_spec hlim'
  calc #Y ≤ #(ℕ → X) := Cardinal.mk_le_of_surjective hg
    _ = #X ^ ℵ₀ := by rw [← Cardinal.power_def X ℕ, Cardinal.mk_nat]

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have hd : DenseRange (fun r : ℚ => (r : ℚ_[p])) := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨q, hq⟩ := Padic.rat_dense p x hr
    exact ⟨q, by rw [dist_eq_norm]; exact hq⟩
  have hQ : #ℚ = ℵ₀ := Cardinal.mk_eq_aleph0 ℚ
  calc #ℚ_[p] ≤ #ℚ ^ ℵ₀ := card_le_seq _ hd
    _ = 𝔠 := by rw [hQ, Cardinal.aleph0_power_aleph0]

theorem mk_padicAlgCl_le (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) ≤ 𝔠 := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)
  exact h.trans (max_le (mk_padic_le p) Cardinal.aleph0_le_continuum)

theorem mk_padicComplex (p : ℕ) [Fact p.Prime] : #(PadicComplex p) = 𝔠 := by
  apply le_antisymm
  · calc #(PadicComplex p) ≤ #(PadicAlgCl p) ^ ℵ₀ :=
        card_le_seq _ UniformSpace.Completion.denseRange_coe
      _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right (mk_padicAlgCl_le p)
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  · exact continuum_le_cardinal_of_nontriviallyNormedField (PadicComplex p)

theorem exists_transcendental (p : ℕ) [Fact p.Prime] :
    ∃ t : PadicComplex p, Transcendental ℚ t := by
  by_contra h
  have hc : (Set.univ : Set (PadicComplex p)).Countable := by
    refine (Algebraic.countable ℚ (PadicComplex p)).mono ?_
    intro x _
    by_contra hx
    exact h ⟨x, hx⟩
  have : Countable (PadicComplex p) := Set.countable_univ_iff.mp hc
  have h1 : #(PadicComplex p) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [mk_padicComplex] at h1
  exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem norm_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicComplex p)‖ < 1 := by
  have h1 : ‖(p : PadicComplex p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicComplex p)) p, norm_algebraMap']
  rw [h1]
  exact Padic.norm_p_lt_one

end OMA.P_mo_445218

open OMA.P_mo_445218

theorem OMA.solution : type_of% @OMA.S_mo_445218.main := by
  intro p _
  have hp : p.Prime := Fact.out
  have hA : ∀ j₁ j₂ : PadicComplex p, Transcendental ℚ j₁ → Transcendental ℚ j₂ →
      ∃ σ : PadicComplex p ≃+* PadicComplex p, σ j₁ = j₂ :=
    fun j₁ j₂ h₁ h₂ => exists_aut j₁ j₂ h₁ h₂
  obtain ⟨t, ht⟩ := exists_transcendental p
  have hp1 : ‖(p : PadicComplex p)‖ < 1 := norm_p_lt_one p
  have hp0 : (p : PadicComplex p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨j₁, hj₁, hn₁⟩ : ∃ j : PadicComplex p, Transcendental ℚ j ∧ ‖j‖ ≤ 1 := by
    rcases le_total ‖t‖ 1 with h | h
    · exact ⟨t, ht, h⟩
    · refine ⟨t⁻¹, ?_, ?_⟩
      · intro ha
        exact ht (IsAlgebraic.inv_iff.mp ha)
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ h
  have hj0 : j₁ ≠ 0 := by
    rintro rfl
    exact hj₁ isAlgebraic_zero
  obtain ⟨j₂, hj₂, hn₂⟩ : ∃ j : PadicComplex p, Transcendental ℚ j ∧ 1 < ‖j‖ := by
    have hu : Transcendental ℚ j₁⁻¹ := fun ha => hj₁ (IsAlgebraic.inv_iff.mp ha)
    have hq : ((p : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hdeg : (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hq
    have hne : Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X ≠ 0 := by
      intro h0
      rw [h0] at hdeg
      simp at hdeg
    have hf := hu.aeval (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X)
      (by rw [hdeg]; exact one_ne_zero)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne))
    have e1 : Polynomial.aeval j₁⁻¹ (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X)
        = (p : PadicComplex p)⁻¹ * j₁⁻¹ := by
      simp
    rw [e1] at hf
    refine ⟨_, hf, ?_⟩
    rw [norm_mul, norm_inv, norm_inv]
    have a1 : 1 < ‖(p : PadicComplex p)‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hp0)).mpr hp1
    have a2 : 1 ≤ ‖j₁‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hj0)).mpr hn₁
    nlinarith [mul_nonneg (sub_nonneg.mpr a1.le) (sub_nonneg.mpr a2)]
  refine ⟨hA, ⟨j₁, j₂, hj₁, hj₂, hn₁, hn₂⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨σ₁, hσ₁⟩ := hA j j₁ hj hj₁
    obtain ⟨σ₂, hσ₂⟩ := hA j j₂ hj hj₂
    exact ⟨⟨σ₁, by rw [hσ₁]; exact hn₁⟩, ⟨σ₂, by rw [hσ₂]; exact hn₂⟩⟩
  · have hc : #(PadicComplex p) = #ℂ := by rw [mk_padicComplex, Cardinal.mk_complex]
    exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
      (by rw [mk_padicComplex]; exact Cardinal.aleph0_lt_continuum) (Cardinal.eq.1 hc)
