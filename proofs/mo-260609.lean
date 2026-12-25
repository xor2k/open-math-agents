import OMAStatements.S_mo_260609

open OMA.S_mo_260609

theorem OMA.solution : type_of% @OMA.S_mo_260609.main := by
  intro K Ω _ _ _ _ T
  constructor
  · intro hT
    have hint : ∀ x : Ω, IsIntegral K x := fun x =>
      Algebra.IsIntegral.isIntegral x
    have hfin : ∀ t : Set Ω, t.Finite → Module.Finite K (Algebra.adjoin K t) := fun t ht =>
      Module.Finite.iff_fg.mpr (fg_adjoin_of_finite ht fun x _ => hint x)
    have compat : ∀ (S S' : Subalgebra K Ω) [Module.Finite K S] [Module.Finite K S']
        (h : S ≤ S') (x : S), T S' S'.val (Subalgebra.inclusion h x) = T S S.val x := by
      intro S S' _ _ h x
      have e := hT S S' (Subalgebra.inclusion h) S'.val
      have hv : S'.val.comp (Subalgebra.inclusion h) = S.val := AlgHom.ext fun _ => rfl
      rw [hv] at e
      rw [e]
      rfl
    let s : Ω → Ω := fun x =>
      have := hfin {x} (Set.finite_singleton x)
      T (Algebra.adjoin K {x}) (Algebra.adjoin K {x}).val
        ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
    have key : ∀ (S : Subalgebra K Ω) [Module.Finite K S] (x : Ω) (hx : x ∈ S),
        s x = T S S.val ⟨x, hx⟩ := by
      intro S _ x hx
      have := hfin {x} (Set.finite_singleton x)
      have hle : Algebra.adjoin K {x} ≤ S :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
      exact (compat _ S hle ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩).symm
    have hmul : ∀ x y : Ω, s (x * y) = s x * s y := by
      intro x y
      have := hfin {x, y} ((Set.finite_singleton y).insert x)
      have hx : x ∈ Algebra.adjoin K ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
      have hy : y ∈ Algebra.adjoin K ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
      rw [key _ x hx, key _ y hy, key _ (x * y) (mul_mem hx hy), ← map_mul]
      rfl
    have hadd : ∀ x y : Ω, s (x + y) = s x + s y := by
      intro x y
      have := hfin {x, y} ((Set.finite_singleton y).insert x)
      have hx : x ∈ Algebra.adjoin K ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
      have hy : y ∈ Algebra.adjoin K ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
      rw [key _ x hx, key _ y hy, key _ (x + y) (add_mem hx hy), ← map_add]
      rfl
    have hcomm : ∀ r : K, s (algebraMap K Ω r) = algebraMap K Ω r := by
      intro r
      have := hfin {algebraMap K Ω r} (Set.finite_singleton _)
      rw [key (Algebra.adjoin K {algebraMap K Ω r}) _ (Subalgebra.algebraMap_mem _ r)]
      exact AlgHom.commutes _ r
    let σ0 : Ω →ₐ[K] Ω :=
      { toFun := s
        map_one' := by
          have h1 := hcomm 1
          rwa [map_one] at h1
        map_mul' := hmul
        map_zero' := by
          have h0 := hcomm 0
          rwa [map_zero] at h0
        map_add' := hadd
        commutes' := hcomm }
    have hbij : Function.Bijective σ0 :=
      Algebra.IsAlgebraic.algHom_bijective σ0
    let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective σ0 hbij
    have hprop : ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A]
        (φ : A →ₐ[K] Ω), T A φ = (σ : Ω →ₐ[K] Ω).comp φ := by
      intro A _ _ _ φ
      have hsurj : Function.Surjective φ.rangeRestrict := by
        rintro ⟨y, hy⟩
        obtain ⟨a, ha⟩ := hy
        exact ⟨a, Subtype.ext ha⟩
      have : Module.Finite K φ.range :=
        Module.Finite.of_surjective φ.rangeRestrict.toLinearMap hsurj
      have e := hT A φ.range φ.rangeRestrict φ.range.val
      have hv : φ.range.val.comp φ.rangeRestrict = φ := AlgHom.ext fun _ => rfl
      rw [hv] at e
      rw [e]
      ext a
      show T φ.range φ.range.val (φ.rangeRestrict a) = s (φ a)
      rw [key φ.range (φ a) (φ.mem_range_self a)]
      rfl
    refine ⟨σ, hprop, ?_⟩
    intro τ hτ
    apply AlgEquiv.ext
    intro x
    have := hfin {x} (Set.finite_singleton x)
    have hx : x ∈ Algebra.adjoin K ({x} : Set Ω) := Algebra.subset_adjoin (Set.mem_singleton x)
    have h1 : T (Algebra.adjoin K {x}) (Algebra.adjoin K {x}).val ⟨x, hx⟩ = τ x :=
      DFunLike.congr_fun (hτ _ (Algebra.adjoin K {x}).val) ⟨x, hx⟩
    have h2 : T (Algebra.adjoin K {x}) (Algebra.adjoin K {x}).val ⟨x, hx⟩ = σ x :=
      DFunLike.congr_fun (hprop _ (Algebra.adjoin K {x}).val) ⟨x, hx⟩
    exact h1.symm.trans h2
  · rintro ⟨σ, hσ, -⟩ A B _ _ _ _ _ _ f φ
    rw [hσ A (φ.comp f), hσ B φ]
    rfl
