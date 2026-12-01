import OMAStatements.S_arxiv_2610_25780

open scoped InnerProductSpace
open OMA.S_arxiv_2610_25780

-- adapted from `sum_antisymm_eq_zero` in EisenbudGreenHarris.eisenbud_green_harris.variants.caviglia_deStefani.lean
private theorem sum_pairs_eq_zero {ι E : Type*} [Fintype ι] [AddCommGroup E]
    (K : ι → ι → E) (diag : ∀ i, K i i = 0) (swap : ∀ i j, K j i = -K i j) :
    (∑ i, ∑ j, K i j) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ ?_ Prod.swap_swap
  · rintro ⟨i, j⟩
    exact (congrArg (K i j + ·) (swap i j)).trans (add_neg_cancel _)
  · rintro ⟨i, j⟩ hne heq
    have hij : j = i := congrArg Prod.fst heq
    subst j
    exact hne (diag i)
  · intro p
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩

private theorem force_cancellation {d N : ℕ} (A : Velocity d → Velocity d →L[ℝ] Velocity d)
    (even : ∀ x, A (-x) = A x)
    (symm : ∀ x u v, ⟪u, A x v⟫_ℝ = ⟪A x u, v⟫_ℝ)
    (radial : ∀ x, A x x = 0)
    (s : Velocity d → Velocity d) (z : Fin N → Velocity d) :
    (∑ i, force A s z i) = 0 ∧ (∑ i, ⟪z i, force A s z i⟫_ℝ) = 0 := by
  let K (i j : Fin N) := A (z i - z j) (s (z i) - s (z j))
  have hforce (i : Fin N) : force A s z i = (-(N : ℝ)⁻¹) • ∑ j, K i j := rfl
  have hdiag (i : Fin N) : K i i = 0 := by simp [K]
  have hswap (i j : Fin N) : K j i = -K i j := by
    dsimp only [K]
    rw [← neg_sub (z i) (z j), even, ← neg_sub (s (z i)) (s (z j)), map_neg]
  -- Orthogonality to the relative velocity makes the energy summand antisymmetric.
  have horth (i j : Fin N) : ⟪z i, K i j⟫_ℝ = ⟪z j, K i j⟫_ℝ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    dsimp only [K]
    rw [symm, radial, inner_zero_left]
  have hswapEnergy (i j : Fin N) : ⟪z j, K j i⟫_ℝ = -⟪z i, K i j⟫_ℝ := by
    rw [hswap i j, inner_neg_right, horth i j]
  have hdiagEnergy (i : Fin N) : ⟪z i, K i i⟫_ℝ = 0 := by rw [hdiag, inner_zero_right]
  constructor
  · simp only [hforce, ← Finset.smul_sum, sum_pairs_eq_zero K hdiag hswap, smul_zero]
  · simp only [hforce, real_inner_smul_right, inner_sum, ← Finset.mul_sum,
      sum_pairs_eq_zero (fun i j => ⟪z i, K i j⟫_ℝ) hdiagEnergy hswapEnergy, mul_zero]

private theorem eq_of_zero_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : Set ℝ} (convex : Convex ℝ S)
    (hf : ∀ x ∈ S, HasDerivWithinAt f 0 S x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f y = f x := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hf (fun _ _ => by simp) convex hx hy
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T hT A _ _ even symm radial s _ _ z ode t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have momentum (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun v => ∑ i, z v i) 0 (Set.Icc 0 T) u := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => ode u hu i)
    rw [(force_cancellation A even symm radial (s u) (z u)).1] at h
    exact h
  have energy (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun v => ∑ i, ‖z v i‖ ^ 2) 0 (Set.Icc 0 T) u := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (ode u hu i).norm_sq)
    rw [← Finset.mul_sum, (force_cancellation A even symm radial (s u) (z u)).2, mul_zero] at h
    exact h
  exact ⟨congrArg ((N : ℝ)⁻¹ • ·) (eq_of_zero_derivative (convex_Icc 0 T) momentum h0 ht),
    congrArg ((N : ℝ)⁻¹ * ·) (eq_of_zero_derivative (convex_Icc 0 T) energy h0 ht)⟩
