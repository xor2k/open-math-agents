import OMAStatements.S_mo_117540

/-- The cube map is a homeomorphism since it is strictly increasing and surjective. -/
private noncomputable def cubeHomeomorph : ℝ ≃ₜ ℝ := by
  have oddThree : Odd (3 : ℕ) := by decide
  refine (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    oddThree.strictMono_pow ?_).toHomeomorph
  intro y
  let a := max 1 |y|
  have ha : a ≤ a ^ 3 := le_self_pow₀ (le_max_left _ _) (by decide)
  have hy : |y| ≤ a ^ 3 := (le_max_right _ _).trans ha
  apply mem_range_of_exists_le_of_exists_ge (f := fun x : ℝ => x ^ 3) (continuous_id.pow 3)
  · exact ⟨-a, by rw [oddThree.neg_pow]; exact (abs_le.mp hy).1⟩
  · exact ⟨a, (abs_le.mp hy).2⟩

/-- The identity and the cube map illustrate Zhen Lin's observation that the ordinary sheaf
topos forgets the smooth structure (https://mathoverflow.net/questions/117540). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, invariant, agrees⟩
  have identity_mem : P (ContinuousMap.id ℝ) :=
    (agrees _ contDiff_id).2 fun x => by
      change deriv id x ≠ 0
      rw [deriv_id]
      exact one_ne_zero
  let cube : C(ℝ, ℝ) :=
    (⟨cubeHomeomorph, cubeHomeomorph.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)
  have cube_mem : P cube := (invariant (ContinuousMap.id ℝ) cubeHomeomorph).2 identity_mem
  have cube_smooth : ContDiff ℝ ⊤ cube := contDiff_id.pow 3
  have cube_deriv_zero : deriv cube 0 = 0 := by
    change deriv (fun x : ℝ => x ^ 3) 0 = 0
    rw [deriv_pow_field]
    norm_num
  exact ((agrees cube cube_smooth).1 cube_mem 0) cube_deriv_zero
