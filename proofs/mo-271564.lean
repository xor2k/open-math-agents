import OMAStatements.S_mo_271564
import Mathlib

namespace OMA_Helpers

lemma contDiffOn_comp {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {n : WithTop ℕ∞} {S : Set E}
    {f : E → Y →L[ℂ] Z} {g : E → X →L[ℂ] Y} (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S) :
    ContDiffOn ℝ n (fun J => f J ∘L g J) S := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (Y →L[ℂ] Z) × (X →L[ℂ] Y) => p.1 ∘L p.2) :=
    { add_left := fun a b c => by ext; simp
      smul_left := fun a b c => by ext; simp
      add_right := fun a b c => by ext; simp
      smul_right := fun a b c => by
        ext x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
        exact map_real_smul b b.continuous a (c x)
      bound := ⟨1, one_pos, fun a b => by
        simpa using ContinuousLinearMap.opNorm_comp_le a b⟩ }
  exact hb.contDiff.comp_contDiffOn (hf.prodMk hg)

lemma isUnit_aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (B : V →L[ℂ] V) (hB : ‖B‖ < 1) : IsUnit (1 - B) := isUnit_one_sub_of_norm_lt_one hB

lemma exists_preimage {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (A : V →L[ℂ] V) (hA : ‖1 - A‖ < 1) (K : Submodule ℂ V) (hK : IsClosed (K : Set V))
    (hAK : ∀ x ∈ K, A x ∈ K) (y : V) (hy : y ∈ K) : ∃ z ∈ K, A z = y := by
  haveI : CompleteSpace K := hK.completeSpace_coe
  let B : K →L[ℂ] K := ((1 - A) ∘L K.subtypeL).codRestrict K
    (fun x => by simpa using K.sub_mem x.2 (hAK x x.2))
  have hB : ‖B‖ < 1 := lt_of_le_of_lt
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => (1 - A).le_opNorm (x : V))) hA
  obtain ⟨u, hu⟩ := isUnit_aux B hB
  have h1 : (1 - B) * (↑u⁻¹ : K →L[ℂ] K) = 1 := by rw [← hu]; exact u.mul_inv
  have h2 := congrArg (Subtype.val) (DFunLike.congr_fun h1 ⟨y, hy⟩)
  refine ⟨((↑u⁻¹ : K →L[ℂ] K) ⟨y, hy⟩ : K), Subtype.property _, ?_⟩
  simpa [B] using h2

lemma exists_proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S)
    {V₀ V₁ V₂ : Type} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {n : WithTop ℕ∞} {D₀ : E → V₀ →L[ℂ] V₁} {D₁ : E → V₁ →L[ℂ] V₂}
    (h0 : ContDiffOn ℝ n D₀ S) (h1 : ContDiffOn ℝ n D₁ S)
    (hc : ∀ J ∈ S, D₁ J ∘L D₀ J = 0) {J₀ : E} (hJ : J₀ ∈ S)
    (hs : OMA.S_mo_271564.IsSplitExact (D₀ J₀) (D₁ J₀)) :
    ∃ U ⊆ S, IsOpen U ∧ J₀ ∈ U ∧ ∃ Q : E → V₀ →L[ℂ] V₀, ContDiffOn ℝ n Q U ∧
      ∀ J ∈ U, (∀ x, D₀ J (Q J x) = 0) ∧ ∀ x, D₀ J x = 0 → Q J x = x := by
  obtain ⟨k₁, k₂, hk⟩ := hs
  let A : E → V₁ →L[ℂ] V₁ := fun J => D₀ J ∘L k₁ + k₂ ∘L D₁ J
  have hAc : ContDiffOn ℝ n A S :=
    (contDiffOn_comp h0 contDiffOn_const).add (contDiffOn_comp contDiffOn_const h1)
  have hA0 : A J₀ = 1 := hk
  have hUo : IsOpen (S ∩ A ⁻¹' Metric.ball 1 1) :=
    hAc.continuousOn.isOpen_inter_preimage hS Metric.isOpen_ball
  have hlt : ∀ J ∈ S ∩ A ⁻¹' Metric.ball 1 1, ‖1 - A J‖ < 1 := fun J hJ => by
    have := hJ.2
    rwa [Set.mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm] at this
  have hu : ∀ J ∈ S ∩ A ⁻¹' Metric.ball 1 1, IsUnit (A J) := fun J hJ => by
    simpa using isUnit_aux _ (hlt J hJ)
  have hI : ContDiffOn ℝ n (fun J => Ring.inverse (A J)) (S ∩ A ⁻¹' Metric.ball 1 1) := by
    intro J hJ
    obtain ⟨u, hu⟩ := hu J hJ
    have h3 : ContDiffAt ℝ n Ring.inverse (A J) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact h3.comp_contDiffWithinAt J ((hAc J hJ.1).mono Set.inter_subset_left)
  refine ⟨_, Set.inter_subset_left, hUo, ⟨hJ, by simp [hA0]⟩,
    fun J => 1 - k₁ ∘L (Ring.inverse (A J) ∘L D₀ J), ?_, ?_⟩
  · exact contDiffOn_const.sub (contDiffOn_comp contDiffOn_const
      (contDiffOn_comp hI (h0.mono Set.inter_subset_left)))
  · intro J hJ
    refine ⟨fun x => ?_, fun x hx => by simp [hx]⟩
    have hc' : ∀ x, D₁ J (D₀ J x) = 0 := fun x => DFunLike.congr_fun (hc J hJ.1) x
    obtain ⟨z, hz, hzx⟩ := exists_preimage (A J) (hlt J hJ) (LinearMap.ker (D₁ J).toLinearMap)
      (D₁ J).isClosed_ker (fun x hx => by
        have hx' : D₁ J x = 0 := hx
        change D₁ J (A J x) = 0
        simp [A, hx', hc']) (D₀ J x) (hc' x)
    have hz' : D₁ J z = 0 := hz
    have h4 : Ring.inverse (A J) (D₀ J x) = z := by
      rw [← hzx]
      exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu J hJ)) z
    have h5 : D₀ J (k₁ z) = D₀ J x := by simpa [A, hz'] using hzx
    simp [h4, h5]

lemma exists_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S)
    {V₀ V₁ V₂ : Type} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [CompleteSpace V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {n : WithTop ℕ∞} {D₀ : E → V₀ →L[ℂ] V₁} {D₁ : E → V₁ →L[ℂ] V₂}
    (h0 : ContDiffOn ℝ n D₀ S) (h1 : ContDiffOn ℝ n D₁ S)
    (hc : ∀ J ∈ S, D₁ J ∘L D₀ J = 0) {J₀ : E} (hJ : J₀ ∈ S)
    (hf : FiniteDimensional ℂ (LinearMap.ker (D₀ J₀).toLinearMap))
    (hs : OMA.S_mo_271564.IsSplitExact (D₀ J₀) (D₁ J₀)) :
    ∃ U ⊆ S, IsOpen U ∧ J₀ ∈ U ∧
      ∃ s : Fin (Module.finrank ℂ (LinearMap.ker (D₀ J₀).toLinearMap)) → E → V₀,
          (∀ i, ContDiffOn ℝ n (s i) U) ∧
          ∀ J ∈ U, LinearIndependent ℂ (fun i => s i J) ∧
            Submodule.span ℂ (Set.range fun i => s i J) = LinearMap.ker (D₀ J).toLinearMap := by
  obtain ⟨U, hUS, hUo, hJU, Q, hQ, hQp⟩ := exists_proj hS h0 h1 hc hJ hs
  let G : E → V₀ →L[ℂ] V₀ := fun J => Q J ∘L Q J₀ + (1 - Q J) ∘L (1 - Q J₀)
  have hG : ContDiffOn ℝ n G U := (contDiffOn_comp hQ contDiffOn_const).add
    (contDiffOn_comp (contDiffOn_const.sub hQ) contDiffOn_const)
  have hQQ : ∀ J ∈ U, ∀ x, Q J (Q J x) = Q J x := fun J hJ x => (hQp J hJ).2 _ ((hQp J hJ).1 x)
  have hG0 : G J₀ = 1 := by
    ext x
    simp [G, hQQ J₀ hJU]
  let b := Module.finBasis ℂ (LinearMap.ker (D₀ J₀).toLinearMap)
  have hGb : ∀ J, ∀ x ∈ LinearMap.ker (D₀ J₀).toLinearMap, G J x = Q J x := fun J x hx => by
    simp [G, (hQp J₀ hJU).2 x hx]
  refine ⟨U ∩ G ⁻¹' {x | IsUnit x}, Set.inter_subset_left.trans hUS,
    hG.continuousOn.isOpen_inter_preimage hUo Units.isOpen, ⟨hJU, by simp [hG0]⟩,
    fun i J => Q J (b i), fun i => ?_, ?_⟩
  · have hl : ContDiff ℝ n (fun f : V₀ →L[ℂ] V₀ => f (b i : V₀)) :=
      ((ContinuousLinearMap.apply ℂ V₀ (b i : V₀)).restrictScalars ℝ).contDiff
    exact hl.comp_contDiffOn (hQ.mono Set.inter_subset_left)
  · rintro J ⟨hJ1, hJ2⟩
    obtain ⟨u, hu⟩ := hJ2
    have hl : ∀ x, (↑u⁻¹ : V₀ →L[ℂ] V₀) (G J x) = x := fun x => by
      rw [← hu]; exact DFunLike.congr_fun u.inv_mul x
    have hr : ∀ x, G J ((↑u⁻¹ : V₀ →L[ℂ] V₀) x) = x := fun x => by
      rw [← hu]; exact DFunLike.congr_fun u.mul_inv x
    have he : (fun i => Q J (b i : V₀)) =
        (G J).toLinearMap ∘ (LinearMap.ker (D₀ J₀).toLinearMap).subtype ∘ b := by
      funext i
      exact (hGb J _ (b i).2).symm
    rw [he]
    constructor
    · refine (b.linearIndependent.map' _ (Submodule.ker_subtype _)).map' _ ?_
      exact LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective hl)
    · rw [Set.range_comp, Set.range_comp, Submodule.span_image, Submodule.span_image, b.span_eq,
        Submodule.map_top, Submodule.range_subtype]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change D₀ J (G J y) = 0
        rw [hGb J y hy]
        exact (hQp J hJ1).1 y
      · intro hx
        refine ⟨Q J₀ ((↑u⁻¹ : V₀ →L[ℂ] V₀) x), (hQp J₀ hJU).1 _, ?_⟩
        have h6 : ∀ z, G J (Q J₀ z) = Q J (G J z) := fun z => by
          simp [G, hQQ J₀ hJU, hQQ J hJ1]
        change G J (Q J₀ _) = x
        rw [h6, hr]
        exact (hQp J hJ1).2 x hx

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_271564.main := by
  intro E _ _ S hS hP V₀ V₁ V₂ _ _ _ _ _ _ _ _ n D₀ D₁ h0 h1 hc hf hs
  have key := fun J₀ (hJ : J₀ ∈ S) => exists_frame hS h0 h1 hc hJ (hf J₀ hJ) (hs J₀ hJ)
  rcases S.eq_empty_or_nonempty with rfl | ⟨J₁, hJ₁⟩
  · exact ⟨0, by simp, by simp⟩
  have hcont : ContinuousOn
      (fun J => Module.finrank ℂ (LinearMap.ker (D₀ J).toLinearMap)) S := by
    intro J₀ hJ
    obtain ⟨U, -, hUo, hJU, s, -, h⟩ := key J₀ hJ
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := Module.finrank ℂ (LinearMap.ker (D₀ J₀).toLinearMap))).congr ?_
    filter_upwards [hUo.mem_nhds hJU] with J hJ'
    rw [← (h J hJ').2, finrank_span_eq_card (h J hJ').1, Fintype.card_fin]
  have hd : ∀ J ∈ S, Module.finrank ℂ (LinearMap.ker (D₀ J).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (D₀ J₁).toLinearMap) :=
    fun J hJ => hP.constant hcont hJ hJ₁
  refine ⟨_, hd, fun J₀ hJ => ?_⟩
  rw [← hd J₀ hJ]
  exact key J₀ hJ
