import OMAStatements.S_mo_374930
import Mathlib

open OMA.S_mo_374930

universe u

lemma mo374930_coeff (k G : Type u) [Field k] [Group G] (g a : G) (v : MonoidAlgebra k G) :
    ((Representation.ofMulAction k G G g) v).coeff (g * a) = v.coeff a := by
  rw [Representation.ofMulAction_def]
  simp [Finsupp.lmapDomain]
  exact Finsupp.mapDomain_apply (mul_right_injective g) _ _

theorem OMA.solution : type_of% @OMA.S_mo_374930.main := by
  intro k G _ _ _ _ _ hb
  constructor
  · intro h
    by_contra hnd
    let aug : MonoidAlgebra k G →ₗ[k] k :=
      Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have hinv : ∀ (g : G) (v : MonoidAlgebra k G),
        aug (Representation.ofMulAction k G G g v) = aug v := by
      intro g v
      simp only [aug, LinearMap.comp_apply]
      rw [Representation.ofMulAction_def]
      simp [Finsupp.lmapDomain, Finsupp.linearCombination_mapDomain]
      rfl
    let F : (Representation.ofMulAction k G G).IntertwiningMap (Representation.trivial k G k) :=
      aug.intertwiningMap_of_isIntertwiningMap _ _ (fun g v => by simpa using hinv g v)
    have hsurj : Function.Surjective F := by
      intro c
      refine ⟨MonoidAlgebra.single 1 c, ?_⟩
      show aug _ = c
      simp [aug]
    obtain ⟨v, ⟨K, hK, hKo, hKfix⟩, hv⟩ := h (MonoidAlgebra k G) k _ _ F hsurj 1
      (by
        obtain ⟨K0, h1, h2, -⟩ := hb Set.univ Filter.univ_mem
        exact ⟨K0, h1, h2, fun g _ => by simp⟩)
    have hv' : aug v = 1 := hv
    have hne : v.coeff ≠ 0 := by
      intro h0
      have : aug v = 0 := by simp [aug, h0]
      rw [this] at hv'
      exact zero_ne_one hv'
    obtain ⟨g0, hg0⟩ := Finsupp.support_nonempty_iff.2 hne
    have hg0' : v.coeff g0 ≠ 0 := Finsupp.mem_support_iff.1 hg0
    have hfin : (K : Set G).Finite := by
      have hinj : Function.Injective (fun x : G => x * g0) := mul_left_injective g0
      refine ((v.coeff.support.finite_toSet).preimage hinj.injOn).subset ?_
      intro x hx
      simp only [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff]
      have e := mo374930_coeff k G x g0 v
      rw [hKfix x hx] at e
      rw [e]; exact hg0'
    apply hnd
    apply discreteTopology_of_isOpen_singleton_one
    have hcl : IsClosed ((K : Set G) \ {1}) := (hfin.subset Set.diff_subset).isClosed
    have : ({1} : Set G) = (K : Set G) ∩ ((K : Set G) \ {1})ᶜ := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
      constructor
      · rintro rfl; exact ⟨K.one_mem, by tauto⟩
      · rintro ⟨h1, h2⟩; by_contra hx; exact h2 ⟨h1, hx⟩
    rw [this]
    exact hKo.inter hcl.isOpen_compl
  · intro hd V W _ _ _ _ ρ σ f hf w _
    obtain ⟨v, hv⟩ := hf w
    refine ⟨v, ⟨⊥, ?_, ?_, fun g hg => ?_⟩, hv⟩
    · simp
    · simp
    · have : g = 1 := hg
      subst this; simp
