import OMAStatements.S_mo_132674

open OMA.S_mo_132674

lemma mo132674_refl {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X)
    (t : ℂ) : SamePair f D t t := by
  exact ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

lemma mo132674_symm {X : Type} [TopologicalSpace X] {f : X → ℂ} {D : Set X}
    {s t : ℂ} : SamePair f D s t → SamePair f D t s := by
  rintro ⟨e, he⟩
  refine ⟨e.symm, fun x => ?_⟩
  simpa only [e.apply_symm_apply] using (he (e.symm x)).symm

lemma mo132674_trans {X : Type} [TopologicalSpace X] {f : X → ℂ} {D : Set X}
    {s t r : ℂ} : SamePair f D s t → SamePair f D t r → SamePair f D s r := by
  rintro ⟨e, he⟩ ⟨g, hg⟩
  exact ⟨e.trans g, fun x => (he x).trans (hg (e x))⟩

lemma mo132674_chart {X : Type} [TopologicalSpace X] {f : X → ℂ} {D : Set X}
    {U : Set ℂ} {s t : ℂ} (hs : s ∈ U)
    (e : (f ⁻¹' U : Set X) ≃ₜ (U × (f ⁻¹' {t} : Set X)))
    (hp : ∀ x, ((e x).1 : ℂ) = f x.1)
    (hd : ∀ x, x.1 ∈ D ↔ (e x).2.1 ∈ D) :
    SamePair f D s t := by
  let a : (f ⁻¹' {s} : Set X) → (f ⁻¹' U : Set X) := fun x =>
    ⟨x.1, by
      have hx : f x.1 = s := x.2
      change f x.1 ∈ U
      rwa [hx]⟩
  let u : U := ⟨s, hs⟩
  have hfst (x : (f ⁻¹' {s} : Set X)) : (e (a x)).1 = u := by
    apply Subtype.ext
    exact (hp (a x)).trans x.2
  have hmem (y : (f ⁻¹' {t} : Set X)) : (e.symm (u, y)).1 ∈ f ⁻¹' {s} := by
    change f (e.symm (u, y)).1 = s
    rw [← hp (e.symm (u, y)), e.apply_symm_apply]
  let g : (f ⁻¹' {s} : Set X) ≃ₜ (f ⁻¹' {t} : Set X) :=
    { toFun := fun x => (e (a x)).2
      invFun := fun y => ⟨(e.symm (u, y)).1, hmem y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change (e.symm (u, (e (a x)).2)).1 = x.1
        rw [← hfst x, Prod.eta, e.symm_apply_apply]
      right_inv := by
        intro y
        change (e (a ⟨(e.symm (u, y)).1, hmem y⟩)).2 = y
        have h : a ⟨(e.symm (u, y)).1, hmem y⟩ = e.symm (u, y) := Subtype.ext rfl
        rw [h, e.apply_symm_apply]
      continuous_toFun := by
        have ha : Continuous a := continuous_subtype_val.subtype_mk _
        exact continuous_snd.comp (e.continuous.comp ha)
      continuous_invFun := by
        exact (continuous_subtype_val.comp
          (e.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _ }
  exact ⟨g, fun x => hd (a x)⟩

lemma mo132674_preconnected (E : Set ℂ) (hE : E.Finite) : IsPreconnected Eᶜ := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  apply hE.countable.isPathConnected_compl_of_one_lt_rank
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  exact_mod_cast (show (1 : ℕ) < 2 by decide)

theorem OMA.solution : type_of% @OMA.S_mo_132674.main := by
  classical
  intro X _ f D E hE hc
  have hA (F : Set ℂ) (hF : F.Finite) (hchart : ∀ r ∉ F, PairChart f D r) :
      ∀ s ∉ F, ∀ t ∉ F, SamePair f D s t := by
    intro s hs t ht
    let P : Set ℂ := {r | SamePair f D s r}
    have hloc : ∀ r ∉ F, r ∈ interior P ∨ r ∈ interior Pᶜ := by
      intro r hr
      obtain ⟨U, hU, hrU, e, hp, hd⟩ := hchart r hr
      have hnear : ∀ v ∈ U, SamePair f D v r := fun v hv =>
        mo132674_chart hv e hp hd
      by_cases h : r ∈ P
      · left
        refine interior_maximal (fun v hv => ?_) hU hrU
        exact mo132674_trans h (mo132674_symm (hnear v hv))
      · right
        refine interior_maximal (fun v hv => ?_) hU hrU
        exact fun hvP => h (mo132674_trans hvP (hnear v hv))
    have hcover : Fᶜ ⊆ interior P ∪ interior Pᶜ := fun r hr => hloc r hr
    have hsP : s ∈ P := mo132674_refl f D s
    have hsI : s ∈ interior P := by
      rcases hloc s hs with h | h
      · exact h
      · exact (interior_subset h hsP).elim
    by_contra htP
    have htI : t ∈ interior Pᶜ := by
      rcases hloc t ht with h | h
      · exact (htP (show t ∈ P from interior_subset h)).elim
      · exact h
    obtain ⟨r, _, hrP, hrPc⟩ :=
      mo132674_preconnected F hF (interior P) (interior Pᶜ)
        isOpen_interior isOpen_interior hcover ⟨s, hs, hsI⟩ ⟨t, ht, htI⟩
    exact interior_subset hrPc (interior_subset hrP)
  refine ⟨hA E hE hc, ?_⟩
  intro t₀ ht₀ t ht
  apply hA (E \ {t₀}) (hE.subset Set.sdiff_subset) ?_ t₀ ?_ t ?_
  · intro r hr
    by_cases h : r = t₀
    · exact h.symm ▸ ht₀
    · exact hc r (fun hrE => hr ⟨hrE, h⟩)
  · exact fun h => h.2 rfl
  · exact fun h => ht h.1
