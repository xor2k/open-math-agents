import OMAStatements.S_mo_500602
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_500602

theorem fin {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {ev : N →ₗ[R] M →ₗ[R] R} {n : ℕ} {m : Fin n → M} {w : Fin n → N}
    (h : IsDualPair ev m w) : Module.Finite R M := by
  refine Module.Finite.of_surjective (Fintype.linearCombination R m) ?_
  intro x
  refine ⟨fun i => ev (w i) x, ?_⟩
  rw [Fintype.linearCombination_apply]
  exact h.1 x

theorem proj {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {ev : N →ₗ[R] M →ₗ[R] R} {n : ℕ} {m : Fin n → M} {w : Fin n → N}
    (h : IsDualPair ev m w) : Module.Projective R M := by
  refine Module.Projective.of_split (LinearMap.pi fun i => ev (w i))
    (Fintype.linearCombination R m) ?_
  ext x
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.pi_apply,
    LinearMap.id_apply]
  exact h.1 x

theorem ofSplit {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (g : M →ₗ[R] (Fin n → R)) (hfg : ∀ x, f (g x) = x) :
    IsDualPair (LinearMap.id : Module.Dual R M →ₗ[R] M →ₗ[R] R)
      (fun i => f (Pi.single i 1)) (fun i => (LinearMap.proj i).comp g) := by
  have key : ∀ x : M, ∑ i, g x i • f (Pi.single i 1) = x := by
    intro x
    conv_rhs => rw [← hfg x, pi_eq_sum_univ' (g x)]
    simp only [map_sum, map_smul]
  refine ⟨key, fun y => ?_⟩
  ext x
  conv_rhs => rw [← key x]
  simp [LinearMap.sum_apply, mul_comm]

theorem tr {R M N N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup N'] [Module R N'] {ev : N →ₗ[R] M →ₗ[R] R}
    {ev' : N' →ₗ[R] M →ₗ[R] R} {n n' : ℕ} {m : Fin n → M} {w : Fin n → N} {m' : Fin n' → M}
    {w' : Fin n' → N'} (h : IsDualPair ev m w) (h' : IsDualPair ev' m' w') :
    ∑ i, ev (w i) (m i) = ∑ j, ev' (w' j) (m' j) := by
  have h1 : ∀ i, ev (w i) (m i) = ∑ j, ev' (w' j) (m i) * ev (w i) (m' j) := by
    intro i
    conv_lhs => rw [← h'.1 (m i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h2 : ∀ j, ev' (w' j) (m' j) = ∑ i, ev' (w' j) (m i) * ev (w i) (m' j) := by
    intro j
    conv_lhs => rw [← h.1 (m' j)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  simp only [h1, h2]
  exact Finset.sum_comm

end OMA_Helpers

open OMA.S_mo_500602 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_500602.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ _
    constructor
    · rintro ⟨N, _, _, ev, n, m, w, h⟩
      exact ⟨fin h, proj h⟩
    · rintro ⟨_, _⟩
      obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
      exact ⟨Module.Dual R M, inferInstance, inferInstance, LinearMap.id, n, _, _,
        ofSplit f g fun x => LinearMap.congr_fun hfg x⟩
  · intro R M N _ _ _ _ _ ev n m w h
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      rw [← h.2 y, hy]
      simp
    · intro φ
      refine ⟨∑ i, φ (m i) • w i, ?_⟩
      ext x
      conv_rhs => rw [← h.1 x]
      simp [LinearMap.sum_apply, mul_comm]
  · intro R M N N' _ _ _ _ _ _ _ ev ev' n n' m w m' w' h h'
    exact tr h h'
  · intro K M N _ _ _ _ _ ev n m w h
    haveI := fin h
    let b := Module.finBasis K M
    have h' := ofSplit b.equivFun.symm.toLinearMap b.equivFun.toLinearMap
      (fun x => b.equivFun.symm_apply_apply x)
    rw [tr h h']
    simp
  · rintro K _ ⟨N, _, _, ev, n, m, w, h⟩
    exact Polynomial.not_finite (fin h)
