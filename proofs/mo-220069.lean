import OMAStatements.S_mo_220069

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_220069.main := by
  intro G _ hsep H K L hK hL hnorm T hT
  ext x
  constructor
  · intro hx
    have hLK_fg : (L ⊔ K).FG := Subgroup.FG.sup hL hK
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and] at hnot
    have hwitness : ∀ t ∈ T, ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F),
        ∀ y ∈ L ⊔ K, f y ≠ f (t⁻¹ * x) := by
      intro t ht
      have hnt : t⁻¹ * x ∉ ((L ⊔ K : Subgroup G) : Set G) := hnot t ht
      rw [← hsep (L ⊔ K) hLK_fg] at hnt
      simp only [OMA.S_mo_220069.prof, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnt
      exact hnt
    choose Ft hGt hFt ft hft using hwitness
    let F := ∀ t : {t // t ∈ T}, Ft t.1 t.2
    let : Group F := inferInstance
    have : Finite F := inferInstance
    let f : G →* F := MonoidHom.pi fun t => ft t.1 t.2
    obtain ⟨y, hy, hfy⟩ := hx F f
    rw [Set.mem_mul] at hy
    obtain ⟨h, hh, k, hk, rfl⟩ := hy
    rw [SetLike.mem_coe, hT] at hh
    obtain ⟨t, ht, hth⟩ := hh
    have hcoord := congrFun hfy ⟨t, ht⟩
    change ft t ht (h * k) = ft t ht x at hcoord
    have hprod : ft t ht (t⁻¹ * h * k) = ft t ht (t⁻¹ * x) := by
      simp only [map_mul, map_inv, mul_assoc] at hcoord ⊢
      rw [hcoord]
    have hmem : t⁻¹ * h * k ∈ L ⊔ K := mul_mem ((le_sup_left : L ≤ L ⊔ K) hth) ((le_sup_right : K ≤ L ⊔ K) hk)
    exact hft t ht (t⁻¹ * h * k) hmem hprod
  · rintro ⟨t, ht, htx⟩
    intro F _ _ f
    have hnormF : (L.map f) ≤ Subgroup.normalizer ((K.map f) : Set F) := by
      rintro _ ⟨l, hl, rfl⟩
      rw [Subgroup.mem_normalizer_iff]
      intro z
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨l * k * l⁻¹, (Subgroup.mem_normalizer_iff.mp (hnorm hl) k).mp hk, by simp [map_mul, map_inv]⟩
      · intro hz
        obtain ⟨k, hk, hk'⟩ := hz
        have hlk : l⁻¹ * k * l ∈ K := by
          have := (Subgroup.mem_normalizer_iff.mp (hnorm (inv_mem hl)) k).mp hk
          simpa using this
        refine ⟨l⁻¹ * k * l, hlk, ?_⟩
        rw [map_mul, map_mul, map_inv, hk']
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    let S : Subgroup F :=
      { carrier := ((L.map f) : Set F) * ((K.map f) : Set F)
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          have hc : a₂⁻¹ * b₁ * a₂ ∈ K.map f := by
            have := (Subgroup.mem_normalizer_iff.mp (hnormF (inv_mem ha₂)) b₁).mp hb₁
            simpa using this
          refine ⟨a₁ * a₂, mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂, mul_mem hc hb₂, ?_⟩
          simp only [mul_assoc, mul_inv_cancel_left]
        one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have hc : a * b⁻¹ * a⁻¹ ∈ K.map f :=
            (Subgroup.mem_normalizer_iff.mp (hnormF ha) b⁻¹).mp (inv_mem hb)
          refine ⟨a⁻¹, inv_mem ha, a * b⁻¹ * a⁻¹, hc, ?_⟩
          simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] }
    have hsup_le : L.map f ⊔ K.map f ≤ S := sup_le
      (fun a ha => ⟨a, ha, 1, one_mem _, mul_one a⟩)
      (fun b hb => ⟨1, one_mem _, b, hb, one_mul b⟩)
    have hfx_sup : f (t⁻¹ * x) ∈ L.map f ⊔ K.map f := by
      rw [← Subgroup.map_sup]
      exact ⟨t⁻¹ * x, htx, rfl⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, _, ⟨k, hk, rfl⟩, heq⟩ := hsup_le hfx_sup
    refine ⟨t * l * k, Set.mul_mem_mul ((hT (t * l)).mpr ⟨t, ht, by simpa [mul_assoc] using hl⟩) hk, ?_⟩
    have := congrArg (fun z => f t * z) heq
    simpa [map_mul, map_inv, mul_assoc] using this
