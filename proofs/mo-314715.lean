import OMAStatements.S_mo_314715

open scoped Matrix BigOperators
open OMA.S_mo_314715

namespace OMA.Mo314715

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem restrict_vec (e : J ↪ I) (w : I → ℝ) :
    w ᵥ* realEntries (inclusion e) = w ∘ e := by
  funext j
  simp [Matrix.vecMul, dotProduct, inclusion, Matrix.map_apply, apply_ite]

omit [Fintype I] in
private theorem inclusion_row (e : J ↪ I) (D : Matrix J J ℤ) (k j : J) :
    (inclusion e * D) (e k) j = D k j := by
  simp [Matrix.mul_apply, inclusion, e.injective.eq_iff, ite_mul]

private theorem nonneg_of_positive_pairing (a : I → ℤ)
    (h : ∀ x : I → ℝ, (∀ k, 0 < x k) → 0 < ∑ k, x k * (a k : ℝ)) :
    ∀ i, 0 ≤ a i := by
  intro i
  by_contra! hi
  have ha : (a i : ℝ) ≤ -1 := by exact_mod_cast (show a i ≤ -1 by omega)
  let s : ℝ := ∑ k ∈ Finset.univ.erase i, (a k : ℝ)
  let t : ℝ := |s| + 1
  have ht : 0 < t := by
    dsimp [t]
    positivity
  let x : I → ℝ := fun k => if k = i then t else 1
  have hx (k : I) : 0 < x k := by
    by_cases hk : k = i <;> simp [x, hk, ht]
  have hs : (∑ k ∈ Finset.univ.erase i, x k * (a k : ℝ)) = s := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [x, (Finset.mem_erase.mp hk).1]
  have hp := h x hx
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), hs] at hp
  simp only [x, if_pos rfl] at hp
  have hm := mul_le_mul_of_nonneg_left ha ht.le
  have hab := le_abs_self s
  dsimp [t] at hp hm
  linarith

end OMA.Mo314715

open OMA.Mo314715 in
theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' hC hCi hC'
  dsimp only
  let A := Cinv * (inclusion e * C')
  change C * A = inclusion e * C' ∧
    (∀ B : Matrix I J ℤ, C * B = inclusion e * C' → B = A) ∧ _
  have hA : C * A = inclusion e * C' := by
    simp [A, ← Matrix.mul_assoc, hC]
  refine ⟨hA, ?_, ?_⟩
  · intro B hB
    calc
      B = Cinv * (C * B) := by rw [← Matrix.mul_assoc, hCi, Matrix.one_mul]
      _ = A := by rw [hB]
  have hAr : realEntries C * realEntries A =
      realEntries (inclusion e) * realEntries C' := by
    simpa only [realEntries, Matrix.map_mul] using congrArg realEntries hA
  have hCir : realEntries Cinv * realEntries C = 1 := by
    simpa only [realEntries, Matrix.map_mul,
      Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ))]
      using congrArg realEntries hCi
  have hpair (w : I → ℝ) :
      (w ∘ e) ᵥ* realEntries C' = (w ᵥ* realEntries C) ᵥ* realEntries A := by
    rw [← restrict_vec e w, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hAr]
  change (∀ w ∈ chamber C, w ∘ e ∈ chamber C') ↔ ∀ i j, 0 ≤ A i j
  constructor
  · intro h i j
    apply nonneg_of_positive_pairing (fun k => A k j) _ i
    intro x hx
    let w := x ᵥ* realEntries Cinv
    have hw : w ᵥ* realEntries C = x := by
      change (x ᵥ* realEntries Cinv) ᵥ* realEntries C = x
      rw [Matrix.vecMul_vecMul, hCir, Matrix.vecMul_one]
    have hwC : w ∈ chamber C := by
      change ∀ k, 0 < (w ᵥ* realEntries C) k
      simpa only [hw] using hx
    have hp : 0 < ((w ∘ e) ᵥ* realEntries C') j := h w hwC j
    rw [hpair, hw] at hp
    exact hp
  · intro h w hw j
    change 0 < ((w ∘ e) ᵥ* realEntries C') j
    rw [hpair]
    change 0 < ∑ k, (w ᵥ* realEntries C) k * (A k j : ℝ)
    have hpos : ∃ k, 0 < A k j := by
      by_contra! hn
      have hz (k : I) : A k j = 0 := le_antisymm (hn k) (h k j)
      have hz' (k : J) : C' k j = 0 := by
        rw [← inclusion_row e C' k j, ← hA]
        simp [Matrix.mul_apply, hz]
      have hd := congrArg (fun M : Matrix J J ℤ => M j j) hC'
      simp [Matrix.mul_apply, hz', Matrix.one_apply] at hd
    obtain ⟨k, hk⟩ := hpos
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hw l).le (by exact_mod_cast h l j))
      ⟨k, Finset.mem_univ k, mul_pos (hw k) (by exact_mod_cast hk)⟩
