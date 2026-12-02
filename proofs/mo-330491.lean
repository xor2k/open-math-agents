import OMAStatements.S_mo_330491

/-!
We take the test object `D` to be the discrete additive monoid `ℕ`.
A morphism `D ⟶ X` corresponds to an element of `X` via `n ↦ n • x`, so
bijectivity on `Hom(D, -)` forces surjectivity (hence epimorphism), while
the discrete topology on `D` allows factoring `discreteInclusion` through
`usualInclusion` via a non-isomorphism.
-/

namespace OMA.P_mo_330491

open CategoryTheory OMA.S_mo_330491

/-- Extensionality for morphisms in `TopAddMon`. -/
lemma hom_ext {X Y : TopAddMon} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  ContinuousAddMonoidHom.ext h

/-- The discrete additive monoid of natural numbers. -/
def discreteNat : TopAddMon := by
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := ⟨rfl⟩
  letI : ContinuousAdd ℕ := ⟨continuous_of_discreteTopology⟩
  exact ⟨ℕ⟩

/-- The canonical morphism `discreteNat ⟶ X` sending `1` to `x`. -/
def fromNat (X : TopAddMon) (x : X) : discreteNat ⟶ X := by
  letI : DiscreteTopology discreteNat := ⟨rfl⟩
  refine
    { toFun := fun (n : ℕ) => n • x
      map_zero' := zero_nsmul x
      map_add' := fun (m n : ℕ) => add_nsmul x m n
      continuous_toFun := continuous_of_discreteTopology }

lemma fromNat_one (X : TopAddMon) (x : X) : (fromNat X x).toFun (1 : ℕ) = x :=
  one_nsmul x

lemma epi_of_surjective_comp {X Z : TopAddMon} (e : X ⟶ Z)
    (hsurj : Function.Surjective (fun k : discreteNat ⟶ X => k ≫ e)) : Epi e := by
  have he_surj : Function.Surjective e.toFun := by
    intro z
    obtain ⟨k, hk⟩ := hsurj (fromNat Z z)
    refine ⟨k.toFun (1 : ℕ), ?_⟩
    have h1 := congr_arg (fun f : discreteNat ⟶ Z => f.toFun (1 : ℕ)) hk
    rw [fromNat_one] at h1
    exact h1
  constructor
  intro W f₁ f₂ hf
  apply hom_ext
  intro z
  obtain ⟨x, rfl⟩ := he_surj z
  exact congr_arg (fun f : X ⟶ W => f.toFun x) hf

lemma extremalFor_discreteNat_of_extremalMono {X Y : TopAddMon} (m : X ⟶ Y)
    (hm : IsExtremalMono m) : IsExtremalFor discreteNat m := by
  refine ⟨hm.1, fun Z e g heg hbij => ?_⟩
  exact hm.2 Z e g heg (epi_of_surjective_comp e hbij.2)

lemma extremalMono_of_strongMono {X Y : TopAddMon} (m : X ⟶ Y)
    [StrongMono m] : IsExtremalMono m := by
  refine ⟨inferInstance, fun Z e g heg hepi => ?_⟩
  have sq : CommSq (𝟙 X) e m g := ⟨by simpa using heg.symm⟩
  let h : Z ⟶ X := sq.lift
  have h1 : e ≫ h = 𝟙 X := sq.fac_left
  have h2 : h ≫ e = 𝟙 Z := by
    rw [← cancel_epi e]
    calc e ≫ (h ≫ e) = (e ≫ h) ≫ e := (Category.assoc _ _ _).symm
      _ = 𝟙 X ≫ e := by rw [h1]
      _ = e ≫ 𝟙 Z := by simp
  exact ⟨⟨h, h1, h2⟩⟩

lemma extremalFor_discreteNat_usualInclusion :
    IsExtremalFor discreteNat usualInclusion := by
  refine ⟨?_, fun Z e g heg hbij => ?_⟩
  · constructor
    intro W f₁ f₂ hf
    apply hom_ext
    intro w
    exact Subtype.ext (congr_arg (fun f : W ⟶ realMonoid => f.toFun w) hf)
  · have he_surj : Function.Surjective e.toFun := by
      intro z
      obtain ⟨k, hk⟩ := hbij.2 (fromNat Z z)
      refine ⟨k.toFun (1 : ℕ), ?_⟩
      have h1 := congr_arg (fun f : discreteNat ⟶ Z => f.toFun (1 : ℕ)) hk
      rw [fromNat_one] at h1
      exact h1
    have he_inj : Function.Injective e.toFun := by
      intro x₁ x₂ hx
      have h1 : (e ≫ g).toFun x₁ = (e ≫ g).toFun x₂ := congr_arg g.toFun hx
      rw [heg] at h1
      exact Subtype.ext h1
    let eAdd : usualNonnegative ≃+ Z :=
      AddEquiv.ofBijective e.toAddMonoidHom ⟨he_inj, he_surj⟩
    have hnonneg : ∀ z : Z, 0 ≤ g.toFun z := by
      intro z
      obtain ⟨x, rfl⟩ := he_surj z
      have hgx : (e ≫ g).toFun x = usualInclusion.toFun x := by rw [heg]
      change g.toFun (e.toFun x) = (x : ℝ) at hgx
      rw [hgx]
      exact x.2
    have hcont_inv : Continuous eAdd.symm := by
      have hfun : (fun z => (⟨g.toFun z, hnonneg z⟩ : NNReal)) = eAdd.symm := by
        funext z
        obtain ⟨x, rfl⟩ := he_surj z
        have hgx : (e ≫ g).toFun x = usualInclusion.toFun x := by rw [heg]
        change g.toFun (e.toFun x) = (x : ℝ) at hgx
        apply Subtype.ext
        calc g.toFun (e.toFun x) = (x : ℝ) := hgx
          _ = ((eAdd.symm (e.toFun x) : NNReal) : ℝ) := by
            congr 1
            exact (eAdd.symm_apply_apply x).symm
      rw [← hfun]
      exact g.continuous.subtype_mk hnonneg
    let eInv : Z ⟶ usualNonnegative :=
      ⟨eAdd.symm.toAddMonoidHom, hcont_inv⟩
    refine ⟨⟨eInv, ?_, ?_⟩⟩
    · apply hom_ext
      intro x
      exact eAdd.symm_apply_apply x
    · apply hom_ext
      intro z
      exact eAdd.apply_symm_apply z

lemma not_extremalFor_discreteNat_discreteInclusion :
    ¬ IsExtremalFor discreteNat discreteInclusion := by
  intro h
  let e : discreteNonnegative ⟶ usualNonnegative := by
    letI : DiscreteTopology discreteNonnegative := ⟨rfl⟩
    exact ⟨AddMonoidHom.id NNReal, continuous_of_discreteTopology⟩
  have heg : e ≫ usualInclusion = discreteInclusion := by
    apply hom_ext
    intro x
    rfl
  have hbij : Function.Bijective (fun k : discreteNat ⟶ discreteNonnegative => k ≫ e) := by
    refine ⟨fun k₁ k₂ hk => ?_, fun k' => ?_⟩
    · apply hom_ext
      intro n
      exact congr_arg (fun f : discreteNat ⟶ usualNonnegative => f.toFun n) hk
    · let _ : DiscreteTopology discreteNat := ⟨rfl⟩
      refine ⟨⟨k'.toAddMonoidHom, continuous_of_discreteTopology⟩, ?_⟩
      apply hom_ext
      intro n
      rfl
  have hiso : IsIso e := h.2 usualNonnegative e usualInclusion heg hbij
  let eInv := inv e
  have hcont : Continuous (fun x : NNReal => eInv.toFun x) := eInv.continuous
  have hid : (fun x : NNReal => eInv.toFun x) = id := by
    funext x
    exact congr_arg (fun f : discreteNonnegative ⟶ discreteNonnegative => f.toFun x)
      (IsIso.hom_inv_id e)
  rw [hid] at hcont
  have hopen : IsOpen ({0} : Set NNReal) := by
    let _ : DiscreteTopology discreteNonnegative := ⟨rfl⟩
    exact hcont.isOpen_preimage {0} (isOpen_discrete _)
  obtain ⟨u, hu, hu_eq⟩ := isOpen_induced_iff.mp hopen
  have hu0 : (0 : ℝ) ∈ u := by
    have : (0 : NNReal) ∈ (Subtype.val ⁻¹' u : Set NNReal) := by
      rw [hu_eq]
      rfl
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 hu0
  have hmem : (⟨ε / 2, by linarith⟩ : NNReal) ∈ ({0} : Set NNReal) := by
    rw [← hu_eq]
    apply hball
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε,
      abs_two]
    linarith
  have hne : (⟨ε / 2, by linarith⟩ : NNReal) ≠ 0 := by
    intro heq
    have : ε / 2 = 0 := congr_arg NNReal.toReal heq
    linarith
  exact hne hmem

end OMA.P_mo_330491

theorem OMA.solution : type_of% @OMA.S_mo_330491.main := by
  refine ⟨OMA.P_mo_330491.discreteNat, ?_,
    OMA.P_mo_330491.extremalFor_discreteNat_usualInclusion,
    OMA.P_mo_330491.not_extremalFor_discreteNat_discreteInclusion⟩
  intro X Y m hm
  rcases hm with hstrong | hext
  · exact OMA.P_mo_330491.extremalFor_discreteNat_of_extremalMono m
      (@OMA.P_mo_330491.extremalMono_of_strongMono X Y m hstrong)
  · exact OMA.P_mo_330491.extremalFor_discreteNat_of_extremalMono m hext
