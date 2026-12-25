import OMAStatements.S_mo_409522

open OMA.S_mo_409522

namespace W_mo_409522

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma proj (N : Submodule K V) : ∃ p : V →ₗ[K] N, ∀ n : N, p n = n := by
  obtain ⟨p, hp⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  exact ⟨p, fun n => LinearMap.congr_fun hp n⟩

lemma surj (B : LinearMap.BilinForm K V) : Function.Surjective (restrictKer B) := by
  intro s
  obtain ⟨p, hp⟩ := proj (LinearMap.ker B)
  refine ⟨⟨s.1.compl₁₂ p p, fun x y => s.2 _ _⟩, ?_⟩
  apply Subtype.ext
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change s.1 (p x) (p y) = s.1 x y
  rw [hp, hp]

lemma lift (B : LinearMap.BilinForm K V) (hB : ∀ x y, B x y = B y x)
    (β : V →ₗ[K] Module.Dual K V) (hβ : ∀ x, ∀ n ∈ LinearMap.ker B, β x n = 0) :
    ∃ X : V →ₗ[K] V, LinearMap.comp B X = β := by
  have hflip : B.flip = B := LinearMap.ext fun x => LinearMap.ext fun y => hB y x
  have hr : LinearMap.range B = (LinearMap.ker B).dualAnnihilator := by
    have h := LinearMap.range_dualMap_eq_dualAnnihilator_ker B
    have e : LinearMap.range B.dualMap = LinearMap.range B := by
      have : B.dualMap ∘ₗ (Module.evalEquiv K V).toLinearMap = B := by
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        change B y x = B x y
        exact hB y x
      conv_rhs => rw [← this]
      rw [LinearMap.range_comp_of_range_eq_top]
      exact LinearEquiv.range _
    rw [← e, h]
  have hm : ∀ x, β x ∈ LinearMap.range B := fun x => by
    rw [hr, Submodule.mem_dualAnnihilator]; exact hβ x
  obtain ⟨X, hX⟩ := Module.projective_lifting_property B.rangeRestrict
    (β.codRestrict (LinearMap.range B) hm) B.surjective_rangeRestrict
  refine ⟨X, LinearMap.ext fun x => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hX x)
  simpa using this

lemma tangent (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K V) (hB : ∀ x y, B x y = B y x)
    (P : SymForms K V) : P ∈ LinearMap.ker (restrictKer B) ↔
      ∃ X : V →ₗ[K] V, ∀ x y, P.1 x y = B (X x) y + B x (X y) := by
  have hker : ∀ n ∈ LinearMap.ker B, ∀ y, B n y = 0 := by
    intro n hn y
    rw [LinearMap.mem_ker] at hn
    simp [hn]
  constructor
  · intro hP
    have h0 : ∀ n ∈ LinearMap.ker B, ∀ m ∈ LinearMap.ker B, P.1 n m = 0 := by
      intro n hn m hm
      have := congrArg (fun s : SymForms K (LinearMap.ker B) => s.1 ⟨n, hn⟩ ⟨m, hm⟩)
        (LinearMap.mem_ker.1 hP)
      exact this
    obtain ⟨p, hp⟩ := proj (LinearMap.ker B)
    let c : V →ₗ[K] V := LinearMap.id - (LinearMap.ker B).subtype ∘ₗ p
    let β : V →ₗ[K] Module.Dual K V :=
      P.1.compl₁₂ LinearMap.id c - (2⁻¹ : K) • P.1.compl₁₂ c c
    have hc : ∀ n ∈ LinearMap.ker B, c n = 0 := by
      intro n hn
      have := hp ⟨n, hn⟩
      simp only at this
      simp [c, this]
    obtain ⟨X, hX⟩ := lift B hB β (fun x n hn => by simp [β, hc n hn])
    refine ⟨X, fun x y => ?_⟩
    have e1 : B (X x) y = β x y := LinearMap.congr_fun (LinearMap.congr_fun hX x) y
    have e2 : B x (X y) = β y x := by
      rw [hB]; exact LinearMap.congr_fun (LinearMap.congr_fun hX y) x
    have hn : ∀ z, z - c z ∈ LinearMap.ker B := by
      intro z
      have : z - c z = (p z : V) := by simp [c]
      rw [this]; exact (p z).2
    have h := h0 _ (hn x) _ (hn y)
    simp only [map_sub, LinearMap.sub_apply] at h
    rw [e1, e2]
    simp only [β, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, smul_eq_mul]
    rw [P.2 y (c x), P.2 (c y) (c x)]
    linear_combination h + (P.1 (c x) (c y)) * (mul_inv_cancel₀ h2)
  · rintro ⟨X, hX⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    refine LinearMap.ext fun n => LinearMap.ext fun m => ?_
    change P.1 n.1 m.1 = 0
    rw [hX, hB, hker _ m.2, hker _ n.2, add_zero]

end W_mo_409522

open W_mo_409522 in
theorem OMA.solution : type_of% @OMA.S_mo_409522.main := by
  intro K V _ _ _ _ h2 B hB
  exact ⟨surj B, tangent h2 B hB⟩
