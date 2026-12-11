import OMAStatements.S_mo_187943

namespace OMA.Mo187943Aux

open OMA.S_mo_187943

private def normSet (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) : Set ℝ :=
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  {r : ℝ | ∃ z : LinearMap.ker (C.d i),
    Submodule.Quotient.mk z = α ∧ r = C.norm (i + 1) z.1}

private lemma normSet_nonempty (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    (normSet C i α).Nonempty := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  exact ⟨C.norm (i + 1) z.1, z, rfl, rfl⟩

private lemma normSet_bddBelow (C : SeminormedChainComplex) (i : ℕ) (α : Homology C (i + 1)) :
    BddBelow (normSet C i α) := by
  refine ⟨0, ?_⟩
  rintro r ⟨z, -, rfl⟩
  exact C.norm_nonneg (i + 1) z.1

private lemma simplicialNorm_eq_sInf (C : SeminormedChainComplex) (i : ℕ)
    (α : Homology C (i + 1)) :
    simplicialNorm C (i + 1) α = sInf (normSet C i α) := rfl

private lemma simplicialNorm_nonneg (C : SeminormedChainComplex) (i : ℕ)
    (α : Homology C (i + 1)) :
    0 ≤ simplicialNorm C (i + 1) α := by
  rw [simplicialNorm_eq_sInf]
  refine le_csInf (normSet_nonempty C i α) ?_
  rintro r ⟨z, -, rfl⟩
  exact C.norm_nonneg (i + 1) z.1

private lemma simplicialNorm_le_of_mk (C : SeminormedChainComplex) (i : ℕ)
    (z : letI := C.addCommGroup i; letI := C.module i
         letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
         LinearMap.ker (C.d i)) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    simplicialNorm C (i + 1) (Submodule.Quotient.mk z) ≤ C.norm (i + 1) z.1 := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  rw [simplicialNorm_eq_sInf]
  exact csInf_le (normSet_bddBelow C i _) ⟨z, rfl, rfl⟩

private lemma simplicialNorm_add_le (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ α β : Homology C (i + 1),
      simplicialNorm C (i + 1) (α + β) ≤
        simplicialNorm C (i + 1) α + simplicialNorm C (i + 1) β := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  intro α β
  have h_sub_β : simplicialNorm C (i + 1) (α + β) - simplicialNorm C (i + 1) α ≤
      simplicialNorm C (i + 1) β := by
    rw [simplicialNorm_eq_sInf C i β]
    refine le_csInf (normSet_nonempty C i β) ?_
    rintro r₂ ⟨z₂, hz₂, rfl⟩
    have h_sub_α : simplicialNorm C (i + 1) (α + β) - C.norm (i + 1) z₂.1 ≤
        simplicialNorm C (i + 1) α := by
      rw [simplicialNorm_eq_sInf C i α]
      refine le_csInf (normSet_nonempty C i α) ?_
      rintro r₁ ⟨z₁, hz₁, rfl⟩
      have hmk : Submodule.Quotient.mk (z₁ + z₂) = α + β := by
        rw [Submodule.Quotient.mk_add, hz₁, hz₂]
      have hle := simplicialNorm_le_of_mk C i (z₁ + z₂)
      rw [hmk] at hle
      have hnorm : C.norm (i + 1) (z₁ + z₂).1 ≤ C.norm (i + 1) z₁.1 + C.norm (i + 1) z₂.1 :=
        C.norm_add_le (i + 1) z₁.1 z₂.1
      linarith
    linarith
  linarith

private lemma simplicialNorm_smul_le (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (r : ℝ) (α : Homology C (i + 1)),
      simplicialNorm C (i + 1) (r • α) ≤ |r| * simplicialNorm C (i + 1) α := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  intro r α
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, abs_zero, zero_mul]
    have hle : simplicialNorm C (i + 1) (0 : Homology C (i + 1)) ≤ C.norm (i + 1) 0 := by
      simpa using simplicialNorm_le_of_mk C i 0
    rw [C.norm_zero (i + 1)] at hle
    exact hle
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have hdiv : simplicialNorm C (i + 1) (r • α) / |r| ≤ simplicialNorm C (i + 1) α := by
      rw [simplicialNorm_eq_sInf C i α]
      refine le_csInf (normSet_nonempty C i α) ?_
      rintro x ⟨z, hz, rfl⟩
      have hmk : Submodule.Quotient.mk (r • z) = r • α := by
        rw [Submodule.Quotient.mk_smul, hz]
      have hle := simplicialNorm_le_of_mk C i (r • z)
      rw [hmk] at hle
      change simplicialNorm C (i + 1) (r • α) ≤ C.norm (i + 1) (r • z.1) at hle
      rw [C.norm_smul (i + 1) r z.1] at hle
      exact (div_le_iff₀' hr_pos).mpr hle
    exact (div_le_iff₀' hr_pos).mp hdiv

private lemma simplicialNorm_smul (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (r : ℝ) (α : Homology C (i + 1)),
      simplicialNorm C (i + 1) (r • α) = |r| * simplicialNorm C (i + 1) α := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  intro r α
  apply le_antisymm (simplicialNorm_smul_le C i r α)
  rcases eq_or_ne r 0 with rfl | hr
  · simp [simplicialNorm_nonneg C i]
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have h := simplicialNorm_smul_le C i r⁻¹ (r • α)
    rw [inv_smul_smul₀ hr, abs_inv] at h
    calc |r| * simplicialNorm C (i + 1) α
        ≤ |r| * (|r|⁻¹ * simplicialNorm C (i + 1) (r • α)) :=
          mul_le_mul_of_nonneg_left h hr_pos.le
      _ = simplicialNorm C (i + 1) (r • α) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]

private lemma simplicialNorm_inducedHomology_le (C D : SeminormedChainComplex)
    (f : NormOneChainMap C D) (i : ℕ) (α : Homology C (i + 1)) :
    simplicialNorm D (i + 1) (inducedHomology f (i + 1) α) ≤ simplicialNorm C (i + 1) α := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  letI := D.addCommGroup i; letI := D.module i
  letI := D.addCommGroup (i + 1); letI := D.module (i + 1)
  letI := D.addCommGroup (i + 2); letI := D.module (i + 2)
  rw [simplicialNorm_eq_sInf C i α]
  refine le_csInf (normSet_nonempty C i α) ?_
  rintro r ⟨z, hz, rfl⟩
  have hker : D.d i (f.map (i + 1) z.1) = 0 := by
    rw [f.comm i z.1, LinearMap.mem_ker.mp z.2, map_zero]
  let z' : LinearMap.ker (D.d i) := ⟨f.map (i + 1) z.1, hker⟩
  have hmk : Submodule.Quotient.mk z' = inducedHomology f (i + 1) α := by
    rw [← hz]
    rfl
  calc simplicialNorm D (i + 1) (inducedHomology f (i + 1) α)
      = simplicialNorm D (i + 1) (Submodule.Quotient.mk z') := by rw [hmk]
    _ ≤ D.norm (i + 1) z'.1 := simplicialNorm_le_of_mk D i z'
    _ ≤ C.norm (i + 1) z.1 := f.norm_le (i + 1) z.1

private lemma torus_vanishing (C : SeminormedChainComplex) (f : NormOneChainMap C C) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (d : ℝ) (α : Homology C (i + 1)),
      1 < |d| → inducedHomology f (i + 1) α = d • α →
      simplicialNorm C (i + 1) α = 0 := by
  letI := C.addCommGroup i; letI := C.module i
  letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
  letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
  intro d α hd hmap
  have h1 := simplicialNorm_inducedHomology_le C C f i α
  rw [hmap, simplicialNorm_smul C i d α] at h1
  have h0 := simplicialNorm_nonneg C i α
  nlinarith

private lemma gromov_duality (C : SeminormedChainComplex) (n : ℕ) (K : ℝ)
    (φ : BoundedCocycle C n K) :
    letI := C.addCommGroup n; letI := C.module n
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    0 ≤ K → ∀ z : LinearMap.ker (C.d n),
      |φ.val z.1| ≤ K * simplicialNorm C (n + 1) (Submodule.Quotient.mk z) := by
  letI := C.addCommGroup n; letI := C.module n
  letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
  letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
  intro hK z
  have h_eq : ∀ z' : LinearMap.ker (C.d n),
      (Submodule.Quotient.mk z' : Homology C (n + 1)) = Submodule.Quotient.mk z →
      φ.val z.1 = φ.val z'.1 := by
    intro z' hmk
    rw [Submodule.Quotient.eq] at hmk
    obtain ⟨b, hb⟩ := hmk
    have hb' : C.d (n + 1) b = z'.1 - z.1 := hb
    have h0 := φ.cocycle b
    rw [hb', map_sub] at h0
    linarith
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hb := φ.bound z.1
    rw [zero_mul] at hb ⊢
    exact hb
  · rw [← div_le_iff₀' hK_pos, simplicialNorm_eq_sInf C n (Submodule.Quotient.mk z)]
    refine le_csInf (normSet_nonempty C n _) ?_
    rintro r ⟨z', hz', rfl⟩
    rw [div_le_iff₀' hK_pos, h_eq z' hz']
    exact φ.bound z'.1

private lemma exists_relSimplicialNorm_lt (C : SeminormedChainComplex) (n : ℕ)
    (S : letI := C.addCommGroup (n + 1); letI := C.module (n + 1); Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) {δ : ℝ} (hδ : 0 < δ) :
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
      c ∈ S ∧ C.norm (n + 1) (z + C.d (n + 1) b + c) < relSimplicialNorm C n S z + δ := by
  letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
  letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
  have hne : {r : ℝ | ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
      c ∈ S ∧ r = C.norm (n + 1) (z + C.d (n + 1) b + c)}.Nonempty :=
    ⟨C.norm (n + 1) (z + C.d (n + 1) 0 + 0), 0, 0, S.zero_mem, rfl⟩
  obtain ⟨r, ⟨b, c, hc, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
  exact ⟨b, c, hc, hr⟩

private lemma gluing_additivity
    (C₁ C₂ C : SeminormedChainComplex) (n : ℕ)
    (ι₁ : NormOneChainMap C₁ C) (ι₂ : NormOneChainMap C₂ C)
    (S₁ : letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1);
      Submodule ℝ (C₁.obj (n + 1)))
    (S₂ : letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1);
      Submodule ℝ (C₂.obj (n + 1)))
    (z₁ : C₁.obj (n + 1)) (z₂ : C₂.obj (n + 1)) :
    letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
    letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
    letI := C.addCommGroup n; letI := C.module n
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    ∀ (z : LinearMap.ker (C.d n)),
    (∀ (ε : ℝ), 0 < ε →
      ∀ (b₁ : C₁.obj (n + 2)) (c₁ : C₁.obj (n + 1)), c₁ ∈ S₁ →
      ∀ (b₂ : C₂.obj (n + 2)) (c₂ : C₂.obj (n + 1)), c₂ ∈ S₂ →
      ∃ (w : C.obj (n + 1)) (hw : C.d n (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
          ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w) = 0),
        C.norm (n + 1) w < ε ∧
        (Submodule.Quotient.mk
          (⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, hw⟩ : LinearMap.ker (C.d n)) :
            Homology C (n + 1)) = Submodule.Quotient.mk z) →
    (∀ (φ₁ : BoundedCocycle C₁ n 1) (φ₂ : BoundedCocycle C₂ n 1),
      (∀ c ∈ S₁, φ₁.val c = 0) → (∀ c ∈ S₂, φ₂.val c = 0) →
      ∃ φ : BoundedCocycle C n 1, φ.val z.1 = φ₁.val z₁ + φ₂.val z₂) →
    (∀ ε : ℝ, 0 < ε →
      (∃ φ₁ : BoundedCocycle C₁ n 1,
        (∀ c ∈ S₁, φ₁.val c = 0) ∧ relSimplicialNorm C₁ n S₁ z₁ - ε < φ₁.val z₁) ∧
      (∃ φ₂ : BoundedCocycle C₂ n 1,
        (∀ c ∈ S₂, φ₂.val c = 0) ∧ relSimplicialNorm C₂ n S₂ z₂ - ε < φ₂.val z₂)) →
    simplicialNorm C (n + 1) (Submodule.Quotient.mk z) =
      relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ := by
  letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
  letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
  letI := C.addCommGroup n; letI := C.module n
  letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
  letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
  intro z h1 h2 h3
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨b₁, c₁, hc₁, hb₁⟩ := exists_relSimplicialNorm_lt C₁ n S₁ z₁ hε3
    obtain ⟨b₂, c₂, hc₂, hb₂⟩ := exists_relSimplicialNorm_lt C₂ n S₂ z₂ hε3
    obtain ⟨w, hw, hwnorm, hmk⟩ := h1 (ε / 3) hε3 b₁ c₁ hc₁ b₂ c₂ hc₂
    let z' : LinearMap.ker (C.d n) :=
      ⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
        ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, hw⟩
    have hle := simplicialNorm_le_of_mk C n z'
    rw [hmk] at hle
    have hnorm1 : C.norm (n + 1) z'.1 ≤
        C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
          ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) + C.norm (n + 1) w :=
      C.norm_add_le (n + 1) _ w
    have hnorm2 : C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
          ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) ≤
        C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁)) +
        C.norm (n + 1) (ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) :=
      C.norm_add_le (n + 1) _ _
    have hn1 := ι₁.norm_le (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁)
    have hn2 := ι₂.norm_le (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨⟨φ₁, hφ₁_van, hφ₁_val⟩, ⟨φ₂, hφ₂_van, hφ₂_val⟩⟩ := h3 (ε / 2) hε2
    obtain ⟨φ, hφ⟩ := h2 φ₁ φ₂ hφ₁_van hφ₂_van
    have hd := gromov_duality C n 1 φ zero_le_one z
    rw [one_mul] at hd
    have habs : φ.val z.1 ≤ |φ.val z.1| := le_abs_self _
    linarith

private lemma directSum_additivity (C₁ C₂ : SeminormedChainComplex) (n : ℕ) :
    letI := C₁.addCommGroup n; letI := C₁.module n
    letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
    letI := C₁.addCommGroup (n + 2); letI := C₁.module (n + 2)
    letI := C₂.addCommGroup n; letI := C₂.module n
    letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
    letI := C₂.addCommGroup (n + 2); letI := C₂.module (n + 2)
    ∀ (z₁ : LinearMap.ker (C₁.d n)) (z₂ : LinearMap.ker (C₂.d n)),
      simplicialNorm (directSumL1 C₁ C₂) (n + 1)
        (Submodule.Quotient.mk (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ :
          LinearMap.ker ((directSumL1 C₁ C₂).d n))) =
      simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) +
        simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) := by
  letI := C₁.addCommGroup n; letI := C₁.module n
  letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
  letI := C₁.addCommGroup (n + 2); letI := C₁.module (n + 2)
  letI := C₂.addCommGroup n; letI := C₂.module n
  letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
  letI := C₂.addCommGroup (n + 2); letI := C₂.module (n + 2)
  intro z₁ z₂
  let C := directSumL1 C₁ C₂
  let z : LinearMap.ker (C.d n) := ⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩
  apply le_antisymm
  · have h_sub₂ : simplicialNorm C (n + 1) (Submodule.Quotient.mk z) -
        simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) ≤
        simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) := by
      rw [simplicialNorm_eq_sInf C₂ n (Submodule.Quotient.mk z₂)]
      refine le_csInf (normSet_nonempty C₂ n _) ?_
      rintro r₂ ⟨w₂, hw₂, rfl⟩
      have h_sub₁ : simplicialNorm C (n + 1) (Submodule.Quotient.mk z) -
          C₂.norm (n + 1) w₂.1 ≤
          simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) := by
        rw [simplicialNorm_eq_sInf C₁ n (Submodule.Quotient.mk z₁)]
        refine le_csInf (normSet_nonempty C₁ n _) ?_
        rintro r₁ ⟨w₁, hw₁, rfl⟩
        rw [Submodule.Quotient.eq] at hw₁ hw₂
        obtain ⟨b₁, hb₁⟩ := hw₁
        obtain ⟨b₂, hb₂⟩ := hw₂
        let w : LinearMap.ker (C.d n) := ⟨(w₁.1, w₂.1), Prod.ext w₁.2 w₂.2⟩
        have hw : (Submodule.Quotient.mk w : Homology C (n + 1)) = Submodule.Quotient.mk z := by
          rw [Submodule.Quotient.eq]
          exact ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩
        have hle := simplicialNorm_le_of_mk C n w
        rw [hw] at hle
        change simplicialNorm C (n + 1) (Submodule.Quotient.mk z) ≤
          C₁.norm (n + 1) w₁.1 + C₂.norm (n + 1) w₂.1 at hle
        linarith
      linarith
    linarith
  · rw [simplicialNorm_eq_sInf C n (Submodule.Quotient.mk z)]
    refine le_csInf (normSet_nonempty C n _) ?_
    rintro r ⟨w, hw, rfl⟩
    rw [Submodule.Quotient.eq] at hw
    obtain ⟨b, hb⟩ := hw
    have hb₁ : C₁.d (n + 1) b.1 = w.1.1 - z₁.1 := congrArg Prod.fst hb
    have hb₂ : C₂.d (n + 1) b.2 = w.1.2 - z₂.1 := congrArg Prod.snd hb
    let w₁ : LinearMap.ker (C₁.d n) := ⟨w.1.1, congrArg Prod.fst w.2⟩
    let w₂ : LinearMap.ker (C₂.d n) := ⟨w.1.2, congrArg Prod.snd w.2⟩
    have hw₁ : (Submodule.Quotient.mk w₁ : Homology C₁ (n + 1)) = Submodule.Quotient.mk z₁ := by
      rw [Submodule.Quotient.eq]
      exact ⟨b.1, hb₁⟩
    have hw₂ : (Submodule.Quotient.mk w₂ : Homology C₂ (n + 1)) = Submodule.Quotient.mk z₂ := by
      rw [Submodule.Quotient.eq]
      exact ⟨b.2, hb₂⟩
    have h1 := simplicialNorm_le_of_mk C₁ n w₁
    have h2 := simplicialNorm_le_of_mk C₂ n w₂
    rw [hw₁] at h1
    rw [hw₂] at h2
    change simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) +
        simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) ≤
      C₁.norm (n + 1) w.1.1 + C₂.norm (n + 1) w.1.2
    linarith

private def realAbsComplex : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ x := |x|
  norm_nonneg _ x := abs_nonneg x
  norm_zero _ := abs_zero
  norm_add_le _ x y := abs_add_le x y
  norm_smul _ r x := abs_mul r x

private def realZeroComplex : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ _ := 0
  norm_nonneg _ _ := le_refl 0
  norm_zero _ := rfl
  norm_add_le _ _ _ := by norm_num
  norm_smul _ _ _ := by norm_num

private lemma one_le_abs_of_eq (x : ℝ) (h : (0 : ℝ) = x - 1) : (1 : ℝ) ≤ |x| := by
  have : x = 1 := by linarith
  rw [this, abs_one]

private lemma witness_pos :
    ∃ (C : SeminormedChainComplex),
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      letI := C.addCommGroup 2; letI := C.module 2
      ∃ z : LinearMap.ker (C.d 0),
        simplicialNorm C 1 (Submodule.Quotient.mk z) = 1 := by
  refine ⟨realAbsComplex, ⟨(1 : ℝ), rfl⟩, ?_⟩
  apply le_antisymm
  · have hle := simplicialNorm_le_of_mk realAbsComplex 0 ⟨(1 : ℝ), rfl⟩
    simpa [realAbsComplex] using hle
  · rw [simplicialNorm_eq_sInf realAbsComplex 0 _]
    refine le_csInf (normSet_nonempty realAbsComplex 0 _) ?_
    rintro r ⟨z', hz', rfl⟩
    rw [Submodule.Quotient.eq] at hz'
    obtain ⟨b, hb⟩ := hz'
    exact one_le_abs_of_eq z'.1 hb

private def doubleMap : NormOneChainMap realZeroComplex realZeroComplex :=
  { map := fun _ => ((2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    comm := fun _ _ => (map_zero ((2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ)).symm
    norm_le := fun _ _ => le_refl 0 }

private lemma witness_zero :
    ∃ (C : SeminormedChainComplex) (f : NormOneChainMap C C),
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      letI := C.addCommGroup 2; letI := C.module 2
      ∃ z : LinearMap.ker (C.d 0),
        (Submodule.Quotient.mk z : Homology C 1) ≠ 0 ∧
        inducedHomology f 1 (Submodule.Quotient.mk z) =
          (2 : ℝ) • Submodule.Quotient.mk z ∧
        simplicialNorm C 1 (Submodule.Quotient.mk z) = 0 := by
  let C := realZeroComplex
  letI := C.addCommGroup 0; letI := C.module 0
  letI := C.addCommGroup 1; letI := C.module 1
  letI := C.addCommGroup 2; letI := C.module 2
  let z : LinearMap.ker (C.d 0) := ⟨(1 : ℝ), rfl⟩
  refine ⟨C, doubleMap, z, ?_, rfl, ?_⟩
  · intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨b, hb⟩ := h0
    have : (0 : ℝ) = 1 := hb
    norm_num at this
  · apply le_antisymm
    · have hle := simplicialNorm_le_of_mk C 0 z
      simpa [C, realZeroComplex] using hle
    · exact simplicialNorm_nonneg C 0 _

end OMA.Mo187943Aux

theorem OMA.solution : type_of% @OMA.S_mo_187943.main :=
  ⟨fun C i =>
    ⟨OMA.Mo187943Aux.simplicialNorm_nonneg C i,
     OMA.Mo187943Aux.simplicialNorm_add_le C i,
     OMA.Mo187943Aux.simplicialNorm_smul C i⟩,
   OMA.Mo187943Aux.simplicialNorm_inducedHomology_le,
   OMA.Mo187943Aux.torus_vanishing,
   OMA.Mo187943Aux.gromov_duality,
   OMA.Mo187943Aux.gluing_additivity,
   OMA.Mo187943Aux.directSum_additivity,
   OMA.Mo187943Aux.witness_pos,
   OMA.Mo187943Aux.witness_zero⟩
