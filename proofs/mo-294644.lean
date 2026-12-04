import OMAStatements.S_mo_294644

open OMA.S_mo_294644
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  have coeff_shift (a : ℕ → ℕ) (n k : ℕ) :
      (∑ i ∈ Finset.range n, C (a i) * ((X : ℕ[X]) + 1)^i).coeff k =
        ∑ i ∈ Finset.range n, a i * i.choose k := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_add_one_pow, Nat.cast_id]
  constructor
  · intro r D a lam k
    exact coeff_shift (fun i => a i lam) D k
  · intro h
    obtain ⟨b, hb⟩ := h (fun _ => 1)
    obtain ⟨N, hN⟩ := hb 0
    have hbase := (coeff_shift (fun _ => 1) N 0).symm.trans (hN N (Nat.le_refl N))
    have hsucc :=
      (coeff_shift (fun _ => 1) (N + 1) 0).symm.trans (hN (N + 1) (Nat.le_succ N))
    rw [Finset.sum_range_succ] at hsucc
    simp only [Nat.choose_zero_right, mul_one] at hbase hsucc
    rw [hbase] at hsucc
    omega
