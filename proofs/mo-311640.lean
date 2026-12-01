import OMAStatements.S_mo_311640

open LinearMap

private lemma quotient_section {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (P : Submodule ℝ V) [IsClosed (P : Set V)] [FiniteDimensional ℝ (V ⧸ P)] :
    ∃ s : (V ⧸ P) →L[ℝ] V, Function.RightInverse s P.mkQ := by
  obtain ⟨s, hs⟩ := P.mkQL.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  exact ⟨s, fun q => DFunLike.congr_fun hs q⟩

-- The kernel component of a split quotient.
-- adapted from `rightInverseSplit` in proofs/Erdos174.erdos_174.variants.leader_russell_walters.lean
private lemma sub_section_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Submodule ℝ V) (s : (V ⧸ P) → V) (hs : Function.RightInverse s P.mkQ) (x : V) :
    x - s (P.mkQ x) ∈ P := by
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQ (x - s (P.mkQ x)) = 0
  rw [map_sub, hs (P.mkQ x), sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_311640.main := by
  intro E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg hrf hrg hfg H₀ H₁ H₂ h₀ h₁ h₂
  let P := (range f).comap (ker g).subtype
  have : IsClosed (P : Set (ker g)) := hrf.preimage continuous_subtype_val
  have : IsClosed (range g : Set G) := hrg
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (ker f)
  obtain ⟨s₁, hs₁⟩ := quotient_section P
  obtain ⟨s₂, hs₂⟩ := quotient_section (range g)
  let fL : E →L[ℝ] F := ⟨f, hf⟩
  let gL : F →L[ℝ] G := ⟨g, hg⟩
  let d₁ : E × H₁ →L[ℝ] F × (H₀ × H₂) :=
    (fL.coprod ((ker g).subtypeL.comp s₁)).prod
      ((p.comp (ContinuousLinearMap.fst ℝ E H₁)).prod 0)
  let d₂ : F × (H₀ × H₂) →L[ℝ] G :=
    gL.coprod (s₂.comp (ContinuousLinearMap.snd ℝ H₀ H₂))
  have hd₁ (x : E) (a : H₁) : d₁ (x, a) = (f x + (s₁ a : F), (p x, 0)) := rfl
  have hd₂ (y : F) (b : H₀) (c : H₂) : d₂ (y, (b, c)) = g y + s₂ c := rfl
  refine ⟨d₁.toLinearMap, d₂.toLinearMap, ?_, ?_, ?_, ?_, ?_, d₁.continuous, d₂.continuous⟩
  · intro x
    change (d₁ (x, 0)).1 = f x
    rw [hd₁]
    simp
  · intro y
    change d₂ (y, (0, 0)) = g y
    rw [hd₂]
    simp
  · apply (injective_iff_map_eq_zero _).2
    rintro ⟨x, a⟩ h
    change d₁ (x, a) = 0 at h
    rw [hd₁] at h
    have hfirst : f x + (s₁ a : F) = 0 := congrArg Prod.fst h
    have hpzero : p x = 0 := congrArg (fun v => v.2.1) h
    let u : ker g := ⟨f x, hfg x⟩
    have hu : P.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ⟨x, rfl⟩
    have hsum : u + s₁ a = 0 := Subtype.ext hfirst
    have ha : a = 0 := by
      have hq := congrArg P.mkQ hsum
      rwa [map_add, hu, hs₁ a, zero_add, map_zero] at hq
    have hfx : f x = 0 := by simpa [ha] using hfirst
    let k : ker f := ⟨x, hfx⟩
    have hk : k = 0 := (hp k).symm.trans hpzero
    exact Prod.ext (congrArg Subtype.val hk) ha
  · rintro ⟨y, b, c⟩
    change d₂ (y, (b, c)) = 0 ↔ ∃ z, d₁ z = (y, (b, c))
    constructor
    · intro h
      rw [hd₂] at h
      have hgzero : (range g).mkQ (g y) = 0 :=
        (Submodule.Quotient.mk_eq_zero (range g)).mpr (mem_range_self g y)
      have hc : c = 0 := by
        have hq := congrArg (range g).mkQ h
        rwa [map_add, hgzero, hs₂ c, zero_add, map_zero] at hq
      subst c
      have hy : g y = 0 := by simpa using h
      let v : ker g := ⟨y, hy⟩
      let a : H₁ := P.mkQ v
      have hmem := sub_section_mem P s₁ hs₁ v
      obtain ⟨x, hx⟩ : y - (s₁ a : F) ∈ range f := hmem
      refine ⟨(x + ((b - p x : H₀) : E), a), ?_⟩
      rw [hd₁]
      apply Prod.ext
      · change f (x + ((b - p x : H₀) : E)) + (s₁ a : F) = y
        rw [map_add, show f ((b - p x : H₀) : E) = 0 from (b - p x).property,
          add_zero, hx, sub_add_cancel]
      · apply Prod.ext
        · change p (x + ((b - p x : H₀) : E)) = b
          rw [map_add, hp (b - p x), add_sub_cancel]
        · rfl
    · rintro ⟨⟨x, a⟩, h⟩
      rw [← h, hd₁, hd₂]
      rw [map_add, hfg x, show g (s₁ a : F) = 0 from (s₁ a).property, map_zero, add_zero,
        add_zero]
  · intro z
    have hmem := sub_section_mem (range g) s₂ hs₂ z
    obtain ⟨y, hy⟩ := hmem
    refine ⟨(y, (0, (range g).mkQ z)), ?_⟩
    change d₂ _ = z
    rw [hd₂, hy, sub_add_cancel]
