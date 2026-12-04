import OMAStatements.S_mo_287681

open OMA.S_mo_287681
open Set

lemma mo287681_holDomain_univ : holDomain (univ : Set ℂ) := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  let F : Set (ℂ → ℂ) := {g | DifferentiableOn ℂ g univ}
  change convexFor univ F
  intro K _ hK
  have hull_eq :
      hull univ F K =
        ⋂ (g : ℂ → ℂ) (_ : g ∈ F) (r : ℝ) (_ : ∀ w ∈ K, ‖g w‖ ≤ r),
          {z : ℂ | ‖g z‖ ≤ r} := by
    ext z
    simp only [hull, mem_setOf_eq, mem_univ, true_and, mem_iInter]
  have hclosed : IsClosed (hull univ F K) := by
    rw [hull_eq]
    refine isClosed_iInter fun g => isClosed_iInter fun hg =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    have hd : DifferentiableOn ℂ g univ := hg
    exact isClosed_le (differentiableOn_univ.mp hd).continuous.norm continuous_const
  obtain ⟨r, hr⟩ :=
    (hK.image (continuous_norm : Continuous (fun z : ℂ => ‖z‖))).bddAbove
  have hbound : ∀ w ∈ K, ‖w‖ ≤ r := by
    intro w hw
    exact hr ⟨w, hw, rfl⟩
  have hid : (id : ℂ → ℂ) ∈ F :=
    (differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).differentiableOn
  refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hclosed ?_
  intro z hz
  simp only [hull, mem_setOf_eq, mem_univ, true_and] at hz
  exact mem_closedBall_zero_iff.mpr (hz id hid r hbound)

theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · refine ⟨univ, fun z : ℂ => z ^ (2 : ℕ), mo287681_holDomain_univ, ?_, ?_, ?_⟩
    · exact differentiableOn_pow 2
    · have himage : (fun z : ℂ => z ^ (2 : ℕ)) '' univ = (univ : Set ℂ) := by
        apply eq_univ_of_forall
        intro z
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2) z (by norm_num)
        exact ⟨w, mem_univ w, hw⟩
      rw [himage]
      exact mo287681_holDomain_univ
    · intro hinj
      have heq : (1 : ℂ) = -1 :=
        hinj (mem_univ (1 : ℂ)) (mem_univ (-1 : ℂ)) (by norm_num)
      norm_num at heq
  · intro D F G e hFG hD K hK hcompact
    subst F
    have image_mem (z : ℂ) : e z ∈ e '' D ↔ z ∈ D := by
      constructor
      · rintro ⟨w, hw, hwz⟩
        have heq : w = z := e.injective hwz
        exact heq ▸ hw
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hKD : e ⁻¹' K ⊆ D := by
      intro z hz
      change e z ∈ K at hz
      exact (image_mem z).mp (hK hz)
    have hull_eq :
        e ⁻¹' hull (e '' D) G K =
          hull D ((fun g : ℂ → ℂ => g ∘ e) '' G) (e ⁻¹' K) := by
      ext z
      simp only [mem_preimage, hull, mem_setOf_eq, image_mem]
      constructor
      · rintro ⟨hz, hb⟩
        refine ⟨hz, ?_⟩
        intro f hf r h
        rcases hf with ⟨g, hg, rfl⟩
        change ‖g (e z)‖ ≤ r
        apply hb g hg r
        intro w hw
        have hs : e (e.symm w) ∈ K := by
          rw [e.apply_symm_apply]
          exact hw
        simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm w) hs
      · rintro ⟨hz, hb⟩
        refine ⟨hz, ?_⟩
        intro g hg r h
        exact hb (g ∘ e) ⟨g, hg, rfl⟩ r (fun w hw => h (e w) hw)
    apply e.isCompact_preimage.mp
    rw [hull_eq]
    exact hD (e ⁻¹' K) hKD (e.isCompact_preimage.mpr hcompact)
