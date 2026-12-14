import OMAStatements.S_mo_53360

open OMA.S_mo_53360 Set TopologicalSpace Filter
open scoped Topology

namespace DomainProof

variable {U : Set ℂ}

private lemma closedHol (ho : IsOpen U) : IsClosed (Holomorphic U : Set C(U, ℂ)) := by
  letI := ho.locallyCompactSpace
  apply isClosed_of_closure_subset
  intro f hf
  let l := 𝓝[(Holomorphic U : Set C(U, ℂ))] f
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
  have ht : Tendsto (id : C(U, ℂ) → C(U, ℂ)) l (𝓝 f) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : TendstoLocallyUniformlyOn (fun g : C(U, ℂ) => extendMap g) (extendMap f) l U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have he (g : C(U, ℂ)) : extendMap g ∘ ((↑) : U → ℂ) = ⇑g := by
      funext z
      simp [extendMap]
    have he' (g : C(U, ℂ)) (z : U) : extendMap g z = g z := congrFun (he g) z
    simp only [he, he']
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  exact hu.differentiableOn (show ∀ᶠ g in l, g ∈ Holomorphic U from self_mem_nhdsWithin) ho

private lemma dif (ho : IsOpen U) (f : Holomorphic U) (z : U) :
    DifferentiableAt ℂ (extendMap f.val) z :=
  (show DifferentiableOn ℂ (extendMap f.val) U from f.property).differentiableAt
    (ho.mem_nhds z.property)

private lemma line (ho : IsOpen U) (f g : Holomorphic U) (a : ℂ) (z : U) :
    deriv (extendMap (f + a • g).val) z =
      deriv (extendMap f.val) z + a * deriv (extendMap g.val) z := by
  have he : extendMap (f + a • g).val = (fun w => extendMap f.val w + a * extendMap g.val w) := by
    funext w
    by_cases hw : w ∈ U <;> simp [extendMap, hw]
  rw [he]
  exact ((dif ho f z).hasDerivAt.add ((dif ho g z).hasDerivAt.const_mul a)).deriv

end DomainProof
open DomainProof

theorem OMA.solution : type_of% @OMA.S_mo_53360.main := by
  constructor
  · intro U ho
    letI := ho.locallyCompactSpace
    haveI : SigmaCompactSpace U := inferInstance
    haveI : MetrizableSpace C(U, ℂ) := inferInstance
    exact ⟨(closedHol ho).completeSpace_coe, Topology.IsEmbedding.subtypeVal.metrizableSpace,
      inferInstance, inferInstance, inferInstance⟩
  intro U ho hc
  constructor
  · intro h
    let i : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi (z : U) : HasDerivAt (extendMap i) 1 (z : ℂ) := by
      apply (hasDerivAt_id (z : ℂ)).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds z.property] with w hw
      simp [extendMap, hw, i]
    let F : Holomorphic U := ⟨i, show DifferentiableOn ℂ (extendMap i) U from
      fun w hw => (hi ⟨w, hw⟩).differentiableAt.differentiableWithinAt⟩
    have hd (a : ℂ) (z : U) : deriv (extendMap (a • F).val) z = a := by
      have he : extendMap (a • F).val = (fun w => a * extendMap i w) := by
        funext w
        by_cases hw : w ∈ U <;> simp [extendMap, hw, F]
      rw [he, ((hi z).const_mul a).deriv, mul_one]
    have ht : Tendsto (fun a : ℂ => a • F) (𝓝[≠] 0) (𝓝 ((0 : ℂ) • F)) :=
      (continuous_id.smul (continuous_const (y := F))).continuousWithinAt
    have hm : (0 : ℂ) • F ∈ Conformal U := by
      apply h.mem_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with a ha
      intro z
      rw [hd]
      exact ha
    obtain ⟨w, hw⟩ := hc.nonempty
    exact hm ⟨w, hw⟩ (hd 0 ⟨w, hw⟩)
  · intro f hf g
    constructor
    · intro h
      obtain ⟨c, he⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected
        (show DifferentiableOn ℂ (extendMap g.val) U from g.property) (by
          intro w hw
          let z : U := ⟨w, hw⟩
          by_contra hn
          have ha := h (-(deriv (extendMap f.val) w) / deriv (extendMap g.val) w) z
          rw [line ho] at ha
          exact ha (by simp [z, div_mul_cancel₀ _ hn]))
      exact ⟨c, fun z => by simpa [extendMap] using he z z.property⟩
    · rintro ⟨c, he⟩ a z
      have hz : extendMap g.val =ᶠ[𝓝 (z : ℂ)] fun _ => c := by
        filter_upwards [ho.mem_nhds z.property] with w hw
        simp [extendMap, hw, he]
      rw [line ho, hz.deriv_eq]
      simpa using hf z
