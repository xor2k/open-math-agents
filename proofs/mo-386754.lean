import OMAStatements.S_mo_386754
import Mathlib

open OMA.S_mo_386754 Matrix Finset

namespace LatticeProof

variable {p n : ℕ} [Fact p.Prime]

lemma count (x : Fin n → ℤ) (hx : ∃ i, (x i : ZMod p) ≠ 0) :
    (((univ : Finset (Fin n → ZMod p)).erase 0).filter
      (fun a => modLattice a x)).card = p ^ (n - 1) - 1 := by
  obtain ⟨i, hi⟩ := hx
  let f : (Fin n → ZMod p) →+ ZMod p :=
    { toFun := fun a => ∑ j, a j * (x j : ZMod p)
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, sum_add_distrib] }
  have hs : Function.Surjective f := by
    intro b
    refine ⟨fun j => if i = j then b / (x i : ZMod p) else 0, ?_⟩
    simp [f, ite_mul, div_mul_cancel₀ _ hi]
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at h
  have hn : n - 1 + 1 = n := by have := i.isLt; omega
  have hc : Nat.card f.ker = p ^ (n - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos (Fact.out : p.Prime))
    rw [← h, ← pow_succ', hn]
  rw [filter_erase, card_erase_of_mem (by simp [modLattice])]
  change Nat.card {a // modLattice a x} = _ at hc
  rw [← hc, Nat.card_eq_fintype_card]
  exact (congrArg (fun m : ℕ => m - 1)
    (Fintype.card_subtype (fun a => modLattice a x)).symm)

lemma total (S : Finset (Fin n → ℤ))
    (h : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) :
    ∑ a ∈ (univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (modLattice a)).card = S.card * (p ^ (n - 1) - 1) := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp only [← sum_filter, ← card_eq_sum_ones]
  rw [sum_congr rfl (fun x hx => count x (h x hx))]
  simp

lemma avoid (S : Finset (Fin n → ℤ))
    (h : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) (m : ℕ)
    (bound : S.card * (p ^ (n - 1) - 1) < (p ^ n - 1) * m)
    (lower : ∀ a : Fin n → ZMod p, ∀ x ∈ S, modLattice a x →
      m ≤ (S.filter (modLattice a)).card) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra! bad
  apply bound.not_ge
  rw [← total S h]
  let A := (univ : Finset (Fin n → ZMod p)).erase 0
  have hc : A.card = p ^ n - 1 := by
    simp [A, card_erase_of_mem, ZMod.card]
  rw [← hc, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨x, hx, hm⟩ := bad a (mem_erase.mp ha).1
  exact lower a x hx hm

lemma determinant (a : Fin n → ZMod p) (k : Fin n) :
    (genMatrix a k).det = (p : ℤ) := by
  rw [det_apply, sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [genMatrix]
  intro σ _ hσ
  suffices ∏ i, genMatrix a k (σ i) i = 0 by rw [this, smul_zero]
  by_cases hk : σ k = k
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! hf
      exact hσ (Equiv.ext hf)
    have hik : i ≠ k := by rintro rfl; contradiction
    have hsk : σ i ≠ k := fun he => hik (σ.injective (he.trans hk.symm))
    exact prod_eq_zero (mem_univ i) (by simp [genMatrix, hik, hi, hsk])
  · exact prod_eq_zero (mem_univ k) (by simp [genMatrix, hk])

lemma span_eq (a : Fin n → ZMod p) (k : Fin n) (ha : a k ≠ 0) (x : Fin n → ℤ) :
    modLattice a x ↔ ∃ z : Fin n → ℤ, genMatrix a k *ᵥ z = x := by
  let T (z : Fin n → ℤ) := ∑ j ∈ univ.erase k, (((a k)⁻¹ * a j).val : ℤ) * z j
  have row (z : Fin n → ℤ) : (genMatrix a k *ᵥ z) k = p * z k - T z := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ k)]
    simp only [genMatrix, if_true, T, sub_eq_add_neg, ← sum_neg_distrib]
    apply congrArg (p * z k + ·)
    apply sum_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    simp [h, Ne.symm h]
  have other (z : Fin n → ℤ) (i : Fin n) (hi : i ≠ k) :
      (genMatrix a k *ᵥ z) i = z i := by
    rw [mulVec, dotProduct, sum_eq_single_of_mem i (mem_univ _)]
    · simp [genMatrix, hi]
    intro j _ hj
    simp [genMatrix, hi, Ne.symm hj]
  have same (z : Fin n → ℤ) (hz : ∀ i, i ≠ k → z i = x i) : T z = T x := by
    exact sum_congr rfl fun j hj => by rw [hz j (mem_erase.mp hj).1]
  have castEq : a k * ((↑(x k + T x) : ZMod p)) = ∑ i, a i * (x i : ZMod p) := by
    rw [← add_sum_erase _ (fun i => a i * (x i : ZMod p)) (mem_univ k)]
    simp only [T, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, mul_add, mul_sum, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  unfold modLattice
  rw [← castEq, mul_eq_zero, or_iff_right ha, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨b, hb⟩
    let z := Function.update x k b
    have hz : ∀ i, i ≠ k → z i = x i := fun i hi => Function.update_of_ne hi _ _
    refine ⟨z, ?_⟩
    funext i
    by_cases hi : i = k
    · subst i
      rw [row, same z hz, show z k = b by simp [z], ← hb, add_sub_cancel_right]
    · rw [other z i hi, hz i hi]
  · rintro ⟨z, hz⟩
    have he := congrFun hz k
    rw [row, same z (fun i hi => (other z i hi).symm.trans (congrFun hz i))] at he
    exact ⟨z k, by omega⟩

lemma symmetric (hn : 2 ≤ n) (S : Finset (Fin n → ℤ))
    (h : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0)
    (hs : ∀ x ∈ S, -x ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hc : S.card ≤ 2 * p) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  apply avoid S h 2
  · apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hc)
    have hp := (Fact.out : p.Prime).two_le
    have he : p * p ^ (n - 1) = p ^ n := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    have ht : 2 ≤ p ^ n := hp.trans (Nat.le_self_pow (by omega) _)
    rw [mul_assoc, Nat.mul_sub, he, mul_one]
    omega
  intro a x hx hm
  have hn' : x ≠ -x := by
    intro he
    apply h0
    have hz : x = 0 := by
      funext i
      have hi := congrFun he i
      simp only [Pi.neg_apply] at hi
      change x i = 0
      omega
    rwa [← hz]
  have hm' : modLattice a (-x) := by
    unfold modLattice at *
    simp [hm]
  have sub : ({x, -x} : Finset _) ⊆ S.filter (modLattice a) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨hx, hm⟩
    · exact mem_filter.mpr ⟨hs x hx, hm'⟩
  simpa [hn'] using card_le_card sub

lemma normBound (x : Fin 2 → ℤ)
    (h : modLattice (fun i => if i.val = 0 then (1 : ZMod 5) else 2) x)
    (hx : x ≠ 0) : 5 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  have he : (x 0 : ZMod 5) = -(2 * (x 1 : ZMod 5)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [modLattice, Fin.sum_univ_two] using h
  have hd : (5 : ℤ) ∣ x 0 ^ 2 + x 1 ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    rw [he]
    ring_nf
    rw [show (5 : ZMod 5) = 0 by decide, mul_zero]
  apply Int.le_of_dvd _ hd
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h1
    positivity
  · positivity

end LatticeProof

open LatticeProof

theorem OMA.solution : type_of% @OMA.S_mo_386754.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n inst S h
    exact total S h
  · intro p n inst S h hb
    apply avoid S h 1 (by simpa using hb)
    intro a x hx hm
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hm⟩⟩
  · intro p n inst hn S h hs h0 hc
    exact symmetric hn S h hs h0 hc
  · intro p n inst a x k hk
    have hu : (k : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
    unfold modLattice
    simp only [Int.cast_mul, mul_left_comm (a _) (k : ZMod p), ← mul_sum,
      mul_eq_zero, or_iff_right hu]
  · intro p n inst a k ha
    exact ⟨determinant a k, span_eq a k ha⟩
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact ⟨determinant (p := 5) (n := 2) (fun i => if i.val = 0 then 1 else 2) 0,
      normBound⟩
