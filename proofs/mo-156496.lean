import OMAStatements.S_mo_156496

open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_156496

namespace OMA.P_mo_156496

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev coordBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

private theorem sum_projection_sq {n : ℕ} (A : Submodule ℝ (Space n))
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    ∑ i, ‖A.starProjection (b i)‖ ^ 2 = (Module.finrank ℝ A : ℝ) := by
  let c := stdOrthonormalBasis ℝ A
  calc
    ∑ i, ‖A.starProjection (b i)‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin (Module.finrank ℝ A), ‖⟪(c j : Space n), b i⟫‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      change ‖A.orthogonalProjectionOnto (b i)‖ ^ 2 = _
      rw [← c.sum_sq_norm_inner_right (A.orthogonalProjectionOnto (b i))]
      simp only [A.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = ∑ j : Fin (Module.finrank ℝ A), ‖(c j : Space n)‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [b.sum_sq_norm_inner_left]
    _ = _ := by
      change ∑ j : Fin (Module.finrank ℝ A), ‖c j‖ ^ 2 = _
      simp only [c.orthonormal.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem projection_le_incoherence {n : ℕ} (A : Submodule ℝ (Space n)) (i : Fin n) :
    ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤ incoherence A := by
  unfold incoherence
  exact le_ciSup (f := fun j => ‖A.starProjection (EuclideanSpace.single j (1 : ℝ))‖)
    (Set.finite_range _).bddAbove i

private theorem incoherence_le_one {n : ℕ} [Nonempty (Fin n)] (A : Submodule ℝ (Space n)) :
    incoherence A ≤ 1 := by
  apply ciSup_le
  intro i
  simpa using A.norm_starProjection_apply_le (EuclideanSpace.single i (1 : ℝ))

private theorem sqrt_le_incoherence {n k : ℕ} (hn : 0 < n) (A : Submodule ℝ (Space n))
    (hsum : ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ)) :
    Real.sqrt ((k : ℝ) / n) ≤ incoherence A := by
  have hμ : 0 ≤ incoherence A :=
    (norm_nonneg _).trans (projection_le_incoherence A ⟨0, hn⟩)
  have hbound : (k : ℝ) ≤ (n : ℝ) * incoherence A ^ 2 := calc
    (k : ℝ) = ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := hsum.symm
    _ ≤ ∑ _ : Fin n, incoherence A ^ 2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (projection_le_incoherence A i) _
    _ = _ := by simp
  rw [← Real.sqrt_sq hμ]
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2 (by simpa [mul_comm] using hbound)

private noncomputable def coordSubspace {n k : ℕ} (hk : k ≤ n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (Set.range fun i : Fin k => coordBasis n (Fin.castLE hk i))

-- adapted from `finrank_specSubspace` in proofs/mo-123377.lean
private theorem finrank_coordSubspace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (coordSubspace hk) = k := by
  have h : LinearIndependent ℝ (fun i : Fin k => coordBasis n (Fin.castLE hk i)) :=
    (coordBasis n).orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)
  rw [coordSubspace, finrank_span_eq_card h, Fintype.card_fin]

private theorem upper_attained {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hk' : 1 ≤ k) :
    ∃ A : Submodule ℝ (Space n), Module.finrank ℝ A = k ∧ incoherence A = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i : Fin k := ⟨0, hk'⟩
  let j := Fin.castLE hk i
  let A := coordSubspace hk
  refine ⟨A, finrank_coordSubspace hk, le_antisymm (incoherence_le_one A) ?_⟩
  have hj : EuclideanSpace.single j (1 : ℝ) ∈ A := by
    rw [← EuclideanSpace.basisFun_apply]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h := projection_le_incoherence A j
  rw [Submodule.starProjection_eq_self_iff.mpr hj] at h
  simpa using h

/-- A continuous function takes each intermediate value along the unit arc between two
orthonormal vectors. The resulting unit vector can replace the first, with a change
of basis that fixes every vector outside their plane. -/
private theorem basis_intermediate_value {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hi : f (b i) ≤ c) (hj : c ≤ f (b j)) :
    ∃ b' : OrthonormalBasis (Fin n) ℝ (Space n),
      f (b' i) = c ∧ ∀ l, l ≠ i → l ≠ j → b' l = b l := by
  let x (t : ℝ) : Space n := Real.cos t • b i + Real.sin t • b j
  have hx : Continuous x := by
    dsimp [x]
    fun_prop
  have h0 : x 0 = b i := by simp [x]
  have hπ : x (Real.pi / 2) = b j := by simp [x, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hc : c ∈ Set.Icc ((f ∘ x) 0) ((f ∘ x) (Real.pi / 2)) := by
    simpa only [Set.mem_Icc, Function.comp_apply, h0, hπ] using And.intro hi hj
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi / 2)
    (hf.comp hx).continuousOn hc
  have hunit : ‖x t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [x]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      b.orthonormal.inner_eq_zero hij]
    simp only [mul_zero, add_zero, norm_smul, b.orthonormal.norm_eq_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    rw [add_comm, Real.sin_sq_add_cos_sq, one_pow]
  let R := (ℝ ∙ (b i - x t))ᗮ.reflection
  have hRi : R (b i) = x t :=
    Submodule.reflection_sub ((b.orthonormal.norm_eq_one i).trans hunit.symm)
  refine ⟨b.map R, ?_, ?_⟩
  · rwa [OrthonormalBasis.map_apply, hRi]
  · intro l hli hlj
    rw [OrthonormalBasis.map_apply]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [x, inner_sub_right, inner_add_right, real_inner_smul_right,
      b.orthonormal.inner_eq_zero hli, b.orthonormal.inner_eq_zero hlj]

/-- When the sum of the diagonal values is invariant under orthonormal changes of basis,
successive planar changes set each value equal to their mean. -/
private theorem basis_constant_value {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    {c : ℝ} (hsum : ∀ b : OrthonormalBasis (Fin n) ℝ (Space n), ∑ i, f (b i) = ∑ _ : Fin n, c)
    (s : Finset (Fin n)) (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (hout : ∀ i ∉ s, f (b i) = c) :
    ∃ b' : OrthonormalBasis (Fin n) ℝ (Space n), ∀ i, f (b' i) = c := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases hall : ∀ i, f (b i) = c
    · exact ⟨b, hall⟩
    obtain ⟨l, hl⟩ := not_forall.mp hall
    have hbelow : ∃ i, f (b i) < c := by
      by_contra! h
      exact (not_lt_of_ge (hsum b).le) (Finset.sum_lt_sum (fun i _ => h i)
        ⟨l, Finset.mem_univ _, lt_of_le_of_ne (h l) (Ne.symm hl)⟩)
    have habove : ∃ j, c < f (b j) := by
      by_contra! h
      exact (not_lt_of_ge (hsum b).symm.le) (Finset.sum_lt_sum (fun j _ => h j)
        ⟨l, Finset.mem_univ _, lt_of_le_of_ne (h l) hl⟩)
    obtain ⟨i, hi⟩ := hbelow
    obtain ⟨j, hj⟩ := habove
    have hij : i ≠ j := by
      rintro rfl
      exact (lt_asymm hi) hj
    have his : i ∈ s := by
      by_contra h
      exact hi.ne (hout i h)
    have hjs : j ∈ s := by
      by_contra h
      exact hj.ne (hout j h).symm
    obtain ⟨b', hi', hfixed⟩ := basis_intermediate_value hf b hij hi.le hj.le
    refine ih (s.erase i) (Finset.erase_ssubset his) b' ?_
    intro l hl'
    by_cases hli : l = i
    · simpa only [hli] using hi'
    have hls : l ∉ s := fun h => hl' (Finset.mem_erase.mpr ⟨hli, h⟩)
    have hlj : l ≠ j := by
      rintro rfl
      exact hls hjs
    rw [hfixed l hli hlj]
    exact hout l hls

private theorem lower_attained {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ∃ A : Submodule ℝ (Space n), Module.finrank ℝ A = k ∧
      incoherence A = Real.sqrt ((k : ℝ) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := coordSubspace hk
  have hA : Module.finrank ℝ A = k := finrank_coordSubspace hk
  let c : ℝ := (k : ℝ) / n
  have hsum (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
      ∑ i, ‖A.starProjection (b i)‖ ^ 2 = ∑ _ : Fin n, c := by
    rw [sum_projection_sq, hA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [c]
    field_simp
  obtain ⟨b, hb⟩ := basis_constant_value (f := fun x => ‖A.starProjection x‖ ^ 2)
    (A.starProjection.continuous.norm.pow 2) hsum Finset.univ (coordBasis n)
    (fun i hi => False.elim (hi (Finset.mem_univ i)))
  let A' := A.map b.repr.toLinearEquiv.toLinearMap
  refine ⟨A', (Submodule.equivMapOfInjective _ b.repr.injective A).finrank_eq.symm.trans hA, ?_⟩
  have hnorm (i : Fin n) :
      ‖A'.starProjection (EuclideanSpace.single i (1 : ℝ))‖ = Real.sqrt c := by
    have hmap : b.repr (A.starProjection (b i)) =
        A'.starProjection (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← b.repr_self i]
      exact b.repr.toLinearIsometry.map_starProjection A (b i)
    rw [← hmap, b.repr.norm_map, ← Real.sqrt_sq (norm_nonneg (A.starProjection (b i)))]
    exact congrArg Real.sqrt (hb i)
  unfold incoherence
  simp_rw [hnorm]
  exact ciSup_const

end OMA.P_mo_156496

open OMA.P_mo_156496 in
theorem OMA.solution : type_of% @OMA.S_mo_156496.main := by
  intro n k hn hk
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, lower_attained hn hk, upper_attained hn hk⟩
  intro A hA
  have hsum : ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) := by
    simpa only [EuclideanSpace.basisFun_apply, hA] using sum_projection_sq A (coordBasis n)
  exact ⟨hsum, sqrt_le_incoherence hn A hsum, incoherence_le_one A⟩
