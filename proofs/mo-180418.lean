import OMAStatements.S_mo_180418
import Mathlib
namespace H180418

theorem mem_of_mk_eq {D : Type} [Group D] (N S : Subgroup D) [N.Normal] (hN : N ≤ S) (a b : D)
    (hb : b ∈ S) (h : (QuotientGroup.mk' N a) = QuotientGroup.mk' N b) : a ∈ S := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h
  have h2 : a⁻¹ ∈ S := by
    have := S.mul_mem (hN h) (S.inv_mem hb)
    simpa using this
  simpa using S.inv_mem h2

theorem key {G D : Type} [Group G] [Group D] (H : Subgroup G) (hH : IsCoatom H)
    (C K : Subgroup D) (hCK : C ≤ K) (x : D) (hxK : x ∈ K) (hxC : x ∉ C) (y : D) (hy : y ∉ K)
    (φ : (G ⧸ H.normalCore) ≃* (D ⧸ C.normalCore))
    (hφ : (H.map (QuotientGroup.mk' H.normalCore)).map φ.toMonoidHom
      = C.map (QuotientGroup.mk' C.normalCore)) : False := by
  have hNC : C.normalCore ≤ C := Subgroup.normalCore_le C
  have hψ : Function.Surjective (φ.toMonoidHom.comp (QuotientGroup.mk' H.normalCore)) :=
    φ.surjective.comp (QuotientGroup.mk'_surjective _)
  have hmapC : ∀ d : D, QuotientGroup.mk' C.normalCore d ∈ C.map (QuotientGroup.mk' C.normalCore) → d ∈ C := by
    rintro d ⟨c, hc, hcd⟩
    exact mem_of_mk_eq _ C hNC d c hc hcd.symm
  have hmapK : ∀ d : D, QuotientGroup.mk' C.normalCore d ∈ K.map (QuotientGroup.mk' C.normalCore) → d ∈ K := by
    rintro d ⟨c, hc, hcd⟩
    exact mem_of_mk_eq _ K (hNC.trans hCK) d c hc hcd.symm
  have hin : ∀ g ∈ H, φ.toMonoidHom (QuotientGroup.mk' H.normalCore g) ∈ C.map (QuotientGroup.mk' C.normalCore) := by
    intro g hg
    rw [← hφ]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hg)
  let L := (K.map (QuotientGroup.mk' C.normalCore)).comap (φ.toMonoidHom.comp (QuotientGroup.mk' H.normalCore))
  have hHL : H ≤ L := by
    intro g hg
    exact Subgroup.mem_comap.2 (Subgroup.map_mono (f := QuotientGroup.mk' C.normalCore) hCK (hin g hg))
  have hlt : H < L := by
    refine lt_of_le_of_ne hHL ?_
    intro heq
    obtain ⟨g, hg⟩ := hψ (QuotientGroup.mk' C.normalCore x)
    have hgL : g ∈ L := by
      rw [Subgroup.mem_comap, hg]
      exact Subgroup.mem_map_of_mem _ hxK
    rw [← heq] at hgL
    have := hin g hgL
    rw [← MonoidHom.comp_apply, hg] at this
    exact hxC (hmapC _ this)
  have htop := hH.2 L hlt
  obtain ⟨g, hg⟩ := hψ (QuotientGroup.mk' C.normalCore y)
  have hgL : g ∈ L := htop ▸ Subgroup.mem_top g
  have := Subgroup.mem_comap.1 hgL
  rw [hg] at this
  exact hy (hmapK _ this)

end H180418

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ ⟨φ, hφ⟩
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ H₁ := by
    by_contra hc; push Not at hc; exact h1 (eq_top_iff.2 fun x _ => hc x)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H₂ := by
    by_contra hc; push Not at hc; exact h2 (eq_top_iff.2 fun x _ => hc x)
  exact H180418.key H hH (H₁.prod H₂) (H₁.prod ⊤) (Subgroup.prod_mono le_rfl le_top)
    ((1 : G₁), x) (Subgroup.mem_prod.2 ⟨H₁.one_mem, Subgroup.mem_top _⟩)
    (fun h => hx (Subgroup.mem_prod.1 h).2) (y, (1 : G₂)) (fun h => hy (Subgroup.mem_prod.1 h).1) φ hφ
