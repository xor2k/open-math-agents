import OMAStatements.S_mo_111079

open NormedSpace OMA.S_mo_111079

private abbrev Bidual (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  StrongDual 𝕜 (StrongDual 𝕜 X)

private theorem not_dense_range_of_separation
    {A B C : Type*} [TopologicalSpace B] [TopologicalSpace C] [T2Space C]
    {f : A → B} {test : B → C} (htest : Continuous test)
    {c : C} (hrange : ∀ a, test (f a) = c) {b : B} (hb : test b ≠ c) :
    ¬ Dense (Set.range f) := by
  intro hd
  have hclosed : IsClosed {y | test y = c} := isClosed_eq htest continuous_const
  have hsubset : Set.range f ⊆ {y | test y = c} := by
    rintro _ ⟨a, rfl⟩
    exact hrange a
  exact hb (closure_minimal hsubset hclosed (hd b))

private theorem separate_submodule
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hclosed : IsClosed (M : Set E)) {z : E} (hz : z ∉ M) :
    ∃ g : StrongDual 𝕜 E, (∀ y ∈ M, g y = 0) ∧ g z ≠ 0 := by
  have hq : M.mkQL z ≠ 0 := by
    rwa [Submodule.mkQL_apply, Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (M.mkQL z) (norm_ne_zero_iff.mpr hq)
  refine ⟨g.comp M.mkQL, fun y hy => ?_, ?_⟩
  · change g (M.mkQL y) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hy,
      map_zero]
  · change g (M.mkQL z) ≠ 0
    rw [hg]
    simpa using hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111079.main) := by
  classical
  rintro ⟨𝕜, X, h𝕜, hX, hnorm, hcomplete, hnonsurj, hdense⟩
  let J := inclusionInDoubleDual 𝕜 X
  let M : Submodule 𝕜 (Bidual 𝕜 X) := J.toLinearMap.range
  have hisometry : Isometry (J : X → Bidual 𝕜 X) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry
  have hclosed : IsClosed (M : Set (Bidual 𝕜 X)) := hisometry.isClosedEmbedding.isClosed_range
  obtain ⟨z, hz⟩ : ∃ z : Bidual 𝕜 X, z ∉ M := by
    by_contra! h
    exact hnonsurj h
  obtain ⟨separator, hsep, hsepz⟩ :=
    separate_submodule (𝕜 := 𝕜) (E := Bidual 𝕜 X) M hclosed hz
  have hz0 : z ≠ 0 := fun h => hz ⟨0, by simp [h, J]⟩
  obtain ⟨f, hf⟩ : ∃ f : StrongDual 𝕜 X, z f ≠ 0 := by
    by_contra! h
    exact hz0 (ContinuousLinearMap.ext fun f => by simpa using h f)
  obtain ⟨x, hx⟩ : ∃ x : X, f x ≠ 0 := by
    by_contra! h
    have hf0 : f = 0 := ContinuousLinearMap.ext fun x => by simpa using h x
    exact hf (by simp [hf0])
  let A : Bidual 𝕜 X →L[𝕜] Bidual 𝕜 X := (ContinuousLinearMap.apply 𝕜 𝕜 f).smulRight z
  have hA : separator (A (J x)) ≠ 0 := by
    change separator (f x • z) ≠ 0
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hx hsepz
  -- Every second adjoint sends the canonical image of `x` to that of `T x`.
  have hsecond (T : X →L[𝕜] X) : separator (Phi T (J x)) = 0 := by
    have h : Phi T (J x) = J (T x) := by
      ext f'
      rfl
    rw [h]
    exact hsep (J (T x)) ⟨T x, rfl⟩
  rcases hdense with hdense | hdense
  · have hcont : Continuous fun B : Bidual 𝕜 X →Lₚₜ[𝕜] Bidual 𝕜 X => separator (B (J x)) :=
      separator.continuous.comp (continuous_eval_const (J x))
    exact not_dense_range_of_separation hcont hsecond
      (b := ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) _ _ A) hA hdense
  · have hcont : Continuous fun B : Bidual 𝕜 X →WOT[𝕜] Bidual 𝕜 X => separator (B (J x)) :=
      ContinuousLinearMapWOT.continuous_dual_apply (J x) separator
    exact not_dense_range_of_separation hcont hsecond
      (b := ContinuousLinearMapWOT.ofCLM A) hA hdense
