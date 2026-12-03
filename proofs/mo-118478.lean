import OMAStatements.S_mo_118478
import Mathlib

namespace MO118478
open OMA.S_mo_118478
open scoped Fin.NatCast Fin.CommRing

lemma mulVec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * cyc n).mulVec v) i = d i * v (i - 1) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec, dotProduct, cyc, Matrix.of_apply]
  have : ∀ j : Fin (n+1), (i = j + 1) ↔ (j = i - 1) := fun j => by
    constructor <;> intro h <;> subst h <;> ring
  simp [this]

lemma chain {n : ℕ} (d v : Fin (n + 1) → ℂ) (μ : ℂ)
    (h : ∀ i, d i * v (i - 1) = μ * v i) :
    ∀ k : ℕ, k ≤ n → v (k : Fin (n+1)) * μ ^ k = (∏ m ∈ Finset.range k, d ((m + 1 : ℕ) : Fin (n+1))) * v 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have := h ((k + 1 : ℕ) : Fin (n+1))
    have e : ((k + 1 : ℕ) : Fin (n+1)) - 1 = (k : Fin (n+1)) := by push_cast; ring
    rw [e] at this
    rw [Finset.prod_range_succ, pow_succ]
    calc v ((k+1 : ℕ) : Fin (n+1)) * (μ ^ k * μ) = (μ * v ((k+1 : ℕ) : Fin (n+1))) * μ ^ k := by ring
      _ = (d ((k + 1 : ℕ) : Fin (n+1)) * v (k : Fin (n+1))) * μ ^ k := by rw [this]
      _ = d ((k + 1 : ℕ) : Fin (n+1)) * (v (k : Fin (n+1)) * μ ^ k) := by ring
      _ = _ := by rw [ih (by omega)]; ring


lemma prod_split {n : ℕ} (d : Fin (n + 1) → ℂ) :
    ∏ i, d i = d 0 * ∏ m ∈ Finset.range n, d ((m + 1 : ℕ) : Fin (n+1)) := by
  rw [Fin.prod_univ_succ, ← Fin.prod_univ_eq_prod_range (fun m => d ((m + 1 : ℕ) : Fin (n+1))) n]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.2)]

lemma neg_one_eq {n : ℕ} : (0 : Fin (n+1)) - 1 = (n : Fin (n+1)) := by
  have : ((n+1 : ℕ) : Fin (n+1)) = 0 := Fin.natCast_self (n+1)
  push_cast at this
  rw [← this]; ring

lemma spec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    spec (Matrix.diagonal d * cyc n) = {μ | μ ^ (n + 1) = ∏ i, d i} := by
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by have := hd i; rw [h] at this; simp at this
  ext μ
  simp only [spec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, hμ⟩
    have h : ∀ i, d i * v (i - 1) = μ * v i := fun i => by
      have := congr_fun hμ i
      rw [mulVec_eq] at this; simpa using this
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      apply hv; funext j
      have := h (j + 1)
      simp only [zero_mul, add_sub_cancel_right] at this
      exact (mul_eq_zero.mp this).resolve_left (hd0 _)
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv; funext j
      have := chain d v μ h j.val (by omega)
      rw [h0, mul_zero, Fin.cast_val_eq_self] at this
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hμ0)
    have h1 := h 0
    rw [neg_one_eq] at h1
    have h2 := chain d v μ h n le_rfl
    rw [prod_split]
    apply mul_right_cancel₀ hv0
    calc μ ^ (n + 1) * v 0 = μ ^ n * (μ * v 0) := by ring
      _ = μ ^ n * (d 0 * v n) := by rw [h1]
      _ = d 0 * (v n * μ ^ n) := by ring
      _ = _ := by rw [h2]; ring
  · intro hμ
    have hp : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
    have hμ0 : μ ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hμ; exact hp hμ.symm
    rw [prod_split] at hμ
    refine ⟨fun i => (∏ m ∈ Finset.range i.val, d ((m + 1 : ℕ) : Fin (n+1))) / μ ^ i.val, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp at this
    · funext i
      rw [mulVec_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ i = (k : Fin (n+1)) :=
        ⟨i.val, by omega, (Fin.cast_val_eq_self i).symm⟩
      have hkv : ((k : Fin (n+1))).val = k := by simp [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hnv : ((n : Fin (n+1))).val = n := by
          simp [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        simp only [Nat.cast_zero]
        rw [neg_one_eq, hnv]
        simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, pow_zero, div_one]
        field_simp
        rw [pow_succ] at hμ
        linear_combination -hμ
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e : ((j + 1 : ℕ) : Fin (n+1)) - 1 = (j : Fin (n+1)) := by push_cast; ring
        have hjv : ((j : Fin (n+1))).val = j := by simp [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < n + 1)]
        rw [e, hkv, hjv, Finset.prod_range_succ, pow_succ]
        field_simp


lemma roots_eq (n : ℕ) (a w : ℂ) (ha : ‖a‖ = 1) (hw : IsPrimitiveRoot w (n + 1)) :
    {z : ℂ | z ^ (n + 1) = a ^ (n + 1)} = {z : ℂ | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have h1 : (z / a) ^ (n + 1) = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ ha0)]
    obtain ⟨i, hi, hiz⟩ := hw.eq_pow_of_pow_eq_one h1
    by_cases hi0 : i = 0
    · refine ⟨n + 1, by simp, ?_⟩
      subst hi0
      rw [hw.pow_eq_one]; rw [pow_zero] at hiz
      field_simp at hiz; rw [one_mul]; exact hiz.symm
    · refine ⟨i, by simp; omega, ?_⟩
      rw [hiz]; field_simp
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]

end MO118478

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [MO118478.spec_eq d hd]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (by omega : 0 < n + 1)
    have hn : ‖a‖ = 1 := by
      have : ‖a‖ ^ (n + 1) = 1 := by
        rw [← norm_pow, ha, norm_prod]; simp [hd]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
    have hw := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
    refine ⟨a, _, hn, hw, ?_⟩
    rw [← MO118478.roots_eq n a _ hn hw, ha]
  · rintro ⟨a, w, ha, hw, rfl⟩
    refine ⟨fun i => if i = 0 then a ^ (n + 1) else 1, fun i => ?_, ?_⟩
    · by_cases h : i = 0 <;> simp [h, ha]
    · rw [MO118478.spec_eq _ (fun i => by by_cases h : i = 0 <;> simp [h, ha])]
      have : (∏ i : Fin (n + 1), (if i = 0 then a ^ (n + 1) else 1)) = a ^ (n + 1) := by
        simp
      rw [this, ← MO118478.roots_eq n a w ha hw]
