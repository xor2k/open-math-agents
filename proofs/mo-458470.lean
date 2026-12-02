import OMAStatements.S_mo_458470
import Mathlib

namespace MO458470Aux

lemma formula {k : Type} [Field k] (n : ℕ) (hn : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) (v : Fin n → k) :
    M.mulVec v = b • v + (((a - b) / n) * ∑ i, v i) • (fun _ => (1 : k)) := by
  set c : k := (∑ i, v i) / n with hc
  have hu : ∑ i, (fun i => v i - c) i = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hc]; field_simp; ring
  have hv : v = (fun i => v i - c) + c • (fun _ => (1 : k)) := by
    funext i; simp
  have key := h2 _ hu
  conv_lhs => rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, h1, key]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hc]; field_simp; ring

lemma perm_exists {n : ℕ} (i j : Fin n) (h2 : 2 ≤ n) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  set z : Fin n := ⟨0, by omega⟩
  set o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  set j' := Equiv.swap z i j with hj'
  have hj0 : j' ≠ z := by
    intro h
    have : Equiv.swap z i j = Equiv.swap z i i := by
      rw [← hj', h]; simp
    exact hij (Equiv.injective _ this).symm
  by_cases h : j' = o
  · refine ⟨Equiv.swap z i, by simp, ?_⟩
    rw [← h]; simp [hj']
  · refine ⟨Equiv.swap z i * Equiv.swap o j', ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hzo hj0.symm]; simp
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, hj']
      simp

lemma entry_eq {k : Type} [Field k] (n : ℕ) (M : Matrix (Fin n) (Fin n) k)
    (hc : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M (σ i) (σ j) = M i j := by
  have := congrFun (hc σ (Pi.single (σ j) 1)) i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at this
  have e1 : ∀ x, (Pi.single (σ j) (1 : k) : Fin n → k) (σ x) = if x = j then 1 else 0 := by
    intro x; simp [Pi.single_apply]
  simp only [e1, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact this.symm

lemma comm_of {k : Type} [Field k] (n : ℕ) (hn : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → k) : M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  rw [formula n hn M a b h1 h2 (v ∘ σ), formula n hn M a b h1 h2 v]
  have : ∑ x, v (σ x) = ∑ i, v i := Equiv.sum_comp σ v
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [this]

end MO458470Aux

open MO458470Aux in
theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  refine ⟨fun M => ⟨fun hc => ?_, fun ⟨a, b, h1, h2⟩ σ v => comm_of n hn M a b h1 h2 σ v⟩, ?_⟩
  · set z : Fin n := ⟨0, by omega⟩ with hz
    set o : Fin n := ⟨1, by omega⟩ with ho
    have hent : ∀ i j, M i j = if i = j then M z z else M z o := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have := entry_eq n M hc (Equiv.swap z i) z z
        rw [Equiv.swap_apply_left] at this
        exact this
      · rw [if_neg hij]
        obtain ⟨σ, h1, h2⟩ := perm_exists i j hn2 hij
        have := entry_eq n M hc σ z o
        rw [h1, h2] at this
        exact this
    set d := M z z
    set e := M z o
    have hmv : ∀ (v : Fin n → k) i, M.mulVec v i = (d - e) * v i + e * ∑ j, v j := by
      intro v i
      have : ∀ j, M i j * v j = (d - e) * (if i = j then v j else 0) + e * v j := by
        intro j; rw [hent]; split_ifs <;> ring
      simp only [Matrix.mulVec, dotProduct, this, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine ⟨d - e + e * n, d - e, ?_, ?_⟩
    · funext i
      rw [hmv]
      simp
    · intro v hv
      funext i
      rw [hmv, hv]
      simp
  · intro a b
    refine ⟨Matrix.of fun i j => (if i = j then b else 0) + (a - b) / n, ?_⟩
    have h1 : (Matrix.of fun i j : Fin n => (if i = j then b else 0) + (a - b) / n).mulVec
        (fun _ => (1 : k)) = a • (fun _ => (1 : k)) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
      field_simp
      ring
    have h2 : ∀ v : Fin n → k, ∑ i, v i = 0 →
        (Matrix.of fun i j : Fin n => (if i = j then b else 0) + (a - b) / n).mulVec v = b • v := by
      intro v hv
      funext i
      simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    exact ⟨fun σ v => comm_of n hn _ a b h1 h2 σ v, h1, h2⟩

