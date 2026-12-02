import OMAStatements.S_arxiv_2112_01268
import Mathlib

namespace OMA.S_arxiv_2112_01268

theorem sol_aux : ∀ (H V : Type) [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V),
    ω.IsAlt → ω.Nondegenerate → (∀ g x y, ω (ρ g x) (ρ g y) = ω x y) →
    let U := ρ.invariants
    let W := ω.orthogonal U
    (ω.restrict U).Nondegenerate ∧ (ω.restrict W).Nondegenerate ∧
      IsCompl U W ∧ (∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W) ∧
      (∀ W' : Submodule ℂ V, IsCompl U W' →
        (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = W) := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv U W
  have hrefl : ω.IsRefl := halt.isRefl
  have hcard : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let avg : V → V := fun v => (Fintype.card H : ℂ)⁻¹ • ∑ g, ρ g v
  have avg_mem : ∀ v, avg v ∈ U := by
    intro v h
    show ρ h (avg v) = avg v
    simp only [avg, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g v)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [← Module.End.mul_apply, ← map_mul]
  have avg_id : ∀ u ∈ U, avg u = u := by
    intro u hu
    have : ∀ g, ρ g u = u := hu
    simp only [avg, this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have avg_add : ∀ a b, avg (a + b) = avg a + avg b := by
    intro a b; simp [avg, Finset.sum_add_distrib, smul_add]
  have hUW : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro u hu huW
    have hu' : ∀ g, ρ g u = u := hu
    apply hnd.2
    intro v
    have h1 : ω v u = ω (avg v) u := by
      simp only [avg, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
      have : ∀ g, ω (ρ g v) u = ω v u := by
        intro g; conv_lhs => rw [← hu' g]
        exact hinv g v u
      simp [this, Finset.sum_const, Finset.card_univ, smul_smul, hcard]
    rw [h1]
    exact huW _ (avg_mem v)
  have hU : (ω.restrict U).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal ω hrefl hUW
  have hC : IsCompl U W := (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).1 hU
  have hWinv : ∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W := by
    intro g x hx u hu
    have hu' : ρ g u = u := hu g
    rw [← hu', hinv g u x]
    exact hx u hu
  have hWnd : (ω.restrict W).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal ω hrefl
    rw [Submodule.disjoint_def]
    intro x hxW hxW'
    apply hnd.1
    intro y
    have hy : y ∈ U ⊔ W := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    have h1 : ω x u = 0 := hrefl _ _ (hxW u hu)
    have h2 : ω x w = 0 := hrefl _ _ (hxW' w hw)
    rw [h1, h2, add_zero]
  refine ⟨hU, hWnd, hC, hWinv, ?_⟩
  intro W' hC' hinv'
  have hle : W' ≤ W := by
    intro x hx
    have hxs : x ∈ U ⊔ W := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, hxe⟩ := Submodule.mem_sup.1 hxs
    have h1 : avg x ∈ W' := by
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => hinv' g x hx)
    have h2 : avg w ∈ W := by
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => hWinv g w hw)
    have h3 : avg w = 0 := (Submodule.disjoint_def.1 hUW) _ (avg_mem w) h2
    have h4 : avg x = u := by
      rw [← hxe, avg_add, avg_id u hu, h3, add_zero]
    rw [h4] at h1
    have h5 : u = 0 := (Submodule.disjoint_def.1 hC'.disjoint) _ hu h1
    rw [← hxe, h5, zero_add]
    exact hw
  apply le_antisymm hle
  intro y hy
  have hys : y ∈ U ⊔ W' := by rw [hC'.sup_eq_top]; trivial
  obtain ⟨u, hu, w, hw, hye⟩ := Submodule.mem_sup.1 hys
  have h6 : u ∈ W := by
    have : u = y - w := by rw [← hye]; abel
    rw [this]; exact W.sub_mem hy (hle hw)
  have h7 : u = 0 := (Submodule.disjoint_def.1 hUW) _ hu h6
  rw [← hye, h7, zero_add]; exact hw

end OMA.S_arxiv_2112_01268

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := @OMA.S_arxiv_2112_01268.sol_aux
