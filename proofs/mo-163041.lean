import OMAStatements.S_mo_163041
import Mathlib

namespace MO163041

variable {A G E₁ E₂ : Type} [CommGroup A] [Group G] [Group E₁] [Group E₂]

noncomputable def cOf (S : GroupExtension A E₂ G) (ψ : G →* G)
    (h : Nonempty {c : G →* E₂ // S.rightHom.comp c = ψ}) :
    {c : G →* E₂ // S.rightHom.comp c = ψ} := Classical.choice h

lemma cOf_congr (S : GroupExtension A E₂ G) {ψ₁ ψ₂ : G →* G} (e : ψ₁ = ψ₂) (h₁ h₂) :
    (cOf S ψ₁ h₁).1 = (cOf S ψ₂ h₂).1 := by
  subst e; rfl

lemma mem_range_of (S : GroupExtension A E₂ G) (y : E₂) (hy : S.rightHom y = 1) :
    ∃ a, S.inl a = y := by
  have : y ∈ S.rightHom.ker := hy
  rw [← S.range_inl_eq_ker_rightHom] at this
  exact this

noncomputable def pre (S : GroupExtension A E₂ G) (y : E₂) : A := Function.invFun S.inl y

lemma inl_pre (S : GroupExtension A E₂ G) (y : E₂) (hy : S.rightHom y = 1) :
    S.inl (pre S y) = y := Function.invFun_eq (mem_range_of S y hy)

noncomputable def Phi (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)
    (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ →
      S₁.conjAct e₁ = S₂.conjAct e₂)
    (f : G →* E₂) : G →* E₁ :=
  let ψ := S₂.rightHom.comp f
  let c := (cOf S₂ ψ ⟨⟨f, rfl⟩⟩).1
  have hc : S₂.rightHom.comp c = ψ := (cOf S₂ ψ ⟨⟨f, rfl⟩⟩).2
  have hu : ∀ g, S₂.rightHom (f g * (c g)⁻¹) = 1 := by
    intro g
    have := congrArg (fun φ : G →* G => φ g) hc
    simp only [MonoidHom.comp_apply] at this
    rw [map_mul, map_inv, this]
    simp [ψ]
  { toFun := fun g => S₁.inl (pre S₂ (f g * (c g)⁻¹)) * s (ψ g)
    map_one' := by
      have h1 : pre S₂ (f 1 * (c 1)⁻¹) = 1 := by
        apply S₂.inl_injective
        rw [inl_pre S₂ _ (hu 1)]
        simp
      rw [h1]
      simp
    map_mul' := by
      intro g h
      have hcg : S₁.rightHom (s (ψ g)) = S₂.rightHom (c g) := by
        rw [GroupExtension.Splitting.rightHom_splitting]
        have := congrArg (fun φ : G →* G => φ g) hc
        simpa using this.symm
      have hconj := hact _ _ hcg
      have key : pre S₂ (f (g * h) * (c (g * h))⁻¹) =
          pre S₂ (f g * (c g)⁻¹) * S₂.conjAct (c g) (pre S₂ (f h * (c h)⁻¹)) := by
        apply S₂.inl_injective
        rw [inl_pre S₂ _ (hu (g * h)), map_mul S₂.inl, GroupExtension.inl_conjAct_comm,
          inl_pre S₂ _ (hu g), inl_pre S₂ _ (hu h)]
        simp only [map_mul, mul_inv_rev]
        group
      rw [key, ← hconj, map_mul S₁.inl, GroupExtension.inl_conjAct_comm]
      simp only [map_mul]
      group }

lemma Phi_apply (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)
    (s : S₁.Splitting) (hact) (f : G →* E₂) (g : G) :
    Phi S₁ S₂ s hact f g = S₁.inl (pre S₂ (f g * ((cOf S₂ (S₂.rightHom.comp f)
      ⟨⟨f, rfl⟩⟩).1 g)⁻¹)) * s (S₂.rightHom (f g)) := rfl

end MO163041

namespace MO163041

variable {A G E₁ E₂ : Type} [CommGroup A] [Group G] [Group E₁] [Group E₂]

lemma c_spec (S₂ : GroupExtension A E₂ G) (f : G →* E₂) (g : G) :
    S₂.rightHom ((cOf S₂ (S₂.rightHom.comp f) ⟨⟨f, rfl⟩⟩).1 g) = S₂.rightHom (f g) := by
  have := congrArg (fun φ : G →* G => φ g) (cOf S₂ (S₂.rightHom.comp f) ⟨⟨f, rfl⟩⟩).2
  simpa using this

lemma rightHom_Phi (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)
    (s : S₁.Splitting) (hact) (f : G →* E₂) :
    S₁.rightHom.comp (Phi S₁ S₂ s hact f) = S₂.rightHom.comp f := by
  ext g
  rw [MonoidHom.comp_apply, Phi_apply, map_mul, GroupExtension.rightHom_inl, one_mul,
    GroupExtension.Splitting.rightHom_splitting]
  rfl

lemma Phi_inj (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)
    (s : S₁.Splitting) (hact) : Function.Injective (Phi S₁ S₂ s hact) := by
  intro f1 f2 h
  have hψ : S₂.rightHom.comp f1 = S₂.rightHom.comp f2 := by
    rw [← rightHom_Phi S₁ S₂ s hact, h, rightHom_Phi]
  have hc := cOf_congr S₂ hψ ⟨⟨f1, rfl⟩⟩ ⟨⟨f2, rfl⟩⟩
  ext g
  have hψg : S₂.rightHom (f1 g) = S₂.rightHom (f2 g) := DFunLike.congr_fun hψ g
  have h1 := DFunLike.congr_fun h g
  rw [Phi_apply, Phi_apply, hc, hψg] at h1
  have h3 := S₁.inl_injective (mul_right_cancel h1)
  have h4 := congrArg S₂.inl h3
  rw [inl_pre, inl_pre] at h4
  · exact mul_right_cancel h4
  · rw [map_mul, map_inv, c_spec]; simp
  · rw [map_mul, map_inv, c_spec, hψg]; simp

lemma finite_of_ext (S : GroupExtension A E₁ G) [Finite A] [Finite G] : Finite E₁ := by
  let σ := Function.surjInv S.rightHom_surjective
  have hσ : ∀ g, S.rightHom (σ g) = g := Function.surjInv_eq S.rightHom_surjective
  have hu : ∀ e, S.rightHom (e * (σ (S.rightHom e))⁻¹) = 1 := by
    intro e; rw [map_mul, map_inv, hσ]; simp
  refine Finite.of_injective (fun e => (pre S (e * (σ (S.rightHom e))⁻¹), S.rightHom e)) ?_
  intro e1 e2 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := congrArg S.inl h1
  rw [inl_pre S _ (hu e1), inl_pre S _ (hu e2), h2] at h3
  exact mul_right_cancel h3

end MO163041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163041.main) := by
  rintro ⟨A, G, E₁, E₂, _, _, _, _, _, _, S₁, S₂, hact, ⟨s⟩, hns, ⟨e⟩⟩
  have hE₁ : Finite E₁ := MO163041.finite_of_ext S₁
  have hfin : Finite (G →* E₁) :=
    Finite.of_injective (fun f : G →* E₁ => (f : G → E₁)) DFunLike.coe_injective
  let T : (G →* E₁) → (G →* E₁) :=
    fun f => MO163041.Phi S₁ S₂ s hact (e.toMonoidHom.comp f)
  have hT : Function.Injective T := by
    intro f1 f2 h
    have := MO163041.Phi_inj S₁ S₂ s hact h
    ext g
    have := DFunLike.congr_fun this g
    simpa using this
  obtain ⟨f, hf⟩ := (Finite.injective_iff_surjective.mp hT) s.toMonoidHom
  have h1 := MO163041.rightHom_Phi S₁ S₂ s hact (e.toMonoidHom.comp f)
  change T f = s.toMonoidHom at hf
  have h2 : S₂.rightHom.comp (e.toMonoidHom.comp f) = MonoidHom.id G := by
    rw [← h1]
    change S₁.rightHom.comp (T f) = _
    rw [hf]
    ext g
    exact GroupExtension.Splitting.rightHom_splitting s g
  exact hns.false (GroupExtension.Splitting.mk (e.toMonoidHom.comp f)
    (fun g => DFunLike.congr_fun h2 g))
