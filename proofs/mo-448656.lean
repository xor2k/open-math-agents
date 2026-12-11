import OMAStatements.S_mo_448656

open MvPolynomial TensorProduct OMA.S_mo_448656

namespace OMA.SliceProof

universe u

variable {K ι : Type u} [Field K]

private lemma slice_tmul (a : ι →₀ ℕ) (p q : P ι K) :
    slice a (p ⊗ₜ[K] q) = coeff a p • q := by
  simp [slice, MvPolynomial.lcoeff]

private lemma slice_ext {t w : P ι K ⊗[K] P ι K}
    (h : ∀ a, slice a t = slice a w) : t = w := by
  let B := MvPolynomial.basisMonomials ι K
  have coord (z : P ι K ⊗[K] P ι K) (a b : ι →₀ ℕ) :
      (B.tensorProduct B).repr z (a, b) = coeff b (slice a z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, slice_tmul]
      change coeff b q * coeff a p = coeff b (coeff a p • q)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
    | add z v hz hv => simp [coeff_add, hz, hv]
  apply (B.tensorProduct B).repr.injective
  ext ⟨a, b⟩
  rw [coord, coord, h]

private lemma delta_comm (f : P ι K) :
    TensorProduct.comm K (P ι K) (P ι K) ((delta (K := K) (ι := ι)) f) =
      (delta (K := K) (ι := ι)) f := by
  let e := Algebra.TensorProduct.comm K (P ι K) (P ι K)
  have he : e.toAlgHom.comp delta = delta := by
    apply MvPolynomial.algHom_ext
    intro i
    change e ((delta (K := K) (ι := ι)) (X i)) = (delta (K := K) (ι := ι)) (X i)
    simp [e, delta, add_comm]
  exact DFunLike.congr_fun he f

private lemma slice_mem {S : Submodule K (P ι K)}
    {t : P ι K ⊗[K] P ι K}
    (ht : t ∈ LinearMap.range (TensorProduct.map S.subtype S.subtype)) (a : ι →₀ ℕ) :
    slice a t ∈ S := by
  obtain ⟨v, rfl⟩ := ht
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [TensorProduct.map_tmul, slice_tmul]
    exact S.smul_mem (coeff a (p : P ι K)) q.property
  | add v w hv hw => simpa only [map_add] using S.add_mem hv hw

private lemma mem_range_of_slices {S : Submodule K (P ι K)}
    {t : P ι K ⊗[K] P ι K}
    (hc : TensorProduct.comm K (P ι K) (P ι K) t = t)
    (ht : ∀ a, slice a t ∈ S) :
    t ∈ LinearMap.range (TensorProduct.map S.subtype S.subtype) := by
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let p := S.subtype.comp r
  have hp (x : P ι K) (hx : x ∈ S) : p x = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hr (⟨x, hx⟩ : S))
  have hs (a : ι →₀ ℕ) :
      (slice a).comp (TensorProduct.map LinearMap.id p) = p.comp (slice a) := by
    apply TensorProduct.ext'
    intro x y
    simp [slice_tmul]
  have hright : TensorProduct.map LinearMap.id p t = t := by
    apply slice_ext
    intro a
    exact (DFunLike.congr_fun (hs a) t).trans (hp _ (ht a))
  have hswap :
      (TensorProduct.comm K (P ι K) (P ι K)).toLinearMap.comp
        (TensorProduct.map LinearMap.id p) =
      (TensorProduct.map p LinearMap.id).comp
        (TensorProduct.comm K (P ι K) (P ι K)).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    simp
  have hleft : TensorProduct.map p LinearMap.id t = t := by
    have hh := DFunLike.congr_fun hswap t
    change TensorProduct.comm K (P ι K) (P ι K) (TensorProduct.map LinearMap.id p t) =
      TensorProduct.map p LinearMap.id (TensorProduct.comm K (P ι K) (P ι K) t) at hh
    rw [hright, hc] at hh
    exact hh.symm
  refine ⟨TensorProduct.map r r t, ?_⟩
  change ((TensorProduct.map S.subtype S.subtype).comp (TensorProduct.map r r)) t = t
  rw [← TensorProduct.map_comp]
  change TensorProduct.map p p t = t
  have he :
      (TensorProduct.map p LinearMap.id).comp (TensorProduct.map LinearMap.id p) =
        TensorProduct.map p p := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [← he, LinearMap.comp_apply, hright, hleft]

private noncomputable def step (a : ι →₀ ℕ) : P ι K →ₗ[K] P ι K :=
  (slice a).comp delta.toLinearMap

private lemma block_stable (f : P ι K) (a : ι →₀ ℕ) :
    block f ≤ (block f).comap (step a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  exact Submodule.subset_span ⟨a :: l, rfl⟩

end OMA.SliceProof

open OMA.SliceProof in
theorem OMA.solution : type_of% @OMA.S_mo_448656.main := by
  intro K ι _ S
  constructor
  · intro h
    refine ⟨(S : Set (P ι K)), le_antisymm ?_ ?_⟩
    · intro f hf
      have hle : block f ≤ ⨆ p ∈ (S : Set (P ι K)), block p := le_iSup₂_of_le f hf le_rfl
      exact hle (Submodule.subset_span ⟨[], rfl⟩)
    · refine iSup_le fun f => iSup_le fun hf => Submodule.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      induction l with
      | nil => exact hf
      | cons a l ih => exact slice_mem (h _ ih) a
  · rintro ⟨F, rfl⟩ f hf
    apply mem_range_of_slices (delta_comm f)
    intro a
    let T : Submodule K (P ι K) := ⨆ p ∈ F, block p
    have hT : T ≤ T.comap (step a) := by
      refine iSup_le fun p => iSup_le fun hp => (block_stable p a).trans ?_
      exact Submodule.comap_mono (le_iSup₂_of_le p hp le_rfl)
    exact hT hf
