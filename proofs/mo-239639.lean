import OMAStatements.S_mo_239639
import Mathlib

open OMA.S_mo_239639

theorem OMA.solution : type_of% @OMA.S_mo_239639.main := by
  have hdvd : ∀ (n : ℕ) (d : Fin n → ℕ), (∏ i : Fin n, (d i).factorial) ∣ (∑ i : Fin n, d i).factorial := by
    intro n d
    have h := Nat.multinomial_spec Finset.univ d
    exact ⟨Nat.multinomial Finset.univ d, h.symm⟩
  have hmul_eq : ∀ (n : ℕ) (d : Fin n → ℕ),
      psiInt d * (∏ i : Fin n, (d i).factorial) = (∑ i : Fin n, d i).factorial := fun n d =>
    Nat.div_mul_cancel (hdvd n d)
  refine ⟨?_, hdvd, ?_, by decide⟩
  · intro g n a b hba ha1
    have hsum_ba : ∑ i : Fin n, b i ≤ ∑ i : Fin n, a i :=
      Finset.sum_le_sum fun i _ => hba i
    have hsum_a1 : ∑ i : Fin n, a i ≤ (n : ℚ) := by
      calc ∑ i : Fin n, a i ≤ ∑ _ : Fin n, (1 : ℚ) := Finset.sum_le_sum fun i _ => ha1 i
        _ = (n : ℚ) := by simp
    refine ⟨fun hb => ⟨by linarith, by linarith⟩, fun hg ha => ?_⟩
    subst hg
    have hlt : (2 : ℚ) < (n : ℚ) := by simp at ha; linarith
    have hn : 2 < n := by exact_mod_cast hlt
    omega
  · intro n d hpos
    set S := ∑ i : Fin n, d i
    set P := ∏ i : Fin n, (d i).factorial
    have hPpos : 0 < P := Finset.prod_pos fun i _ => Nat.factorial_pos (d i)
    have hcons : psiInt (Fin.cons 0 d) = psiInt d := by
      unfold psiInt
      simp [Fin.sum_univ_succ, Fin.prod_univ_succ]
    rw [hcons]
    apply Nat.eq_of_mul_eq_mul_right hPpos
    rw [hmul_eq n d, Finset.sum_mul]
    have hterm : ∀ i : Fin n,
        (if d i = 0 then 0 else psiInt (decAt d i)) * P = d i * (S - 1).factorial := by
      intro i
      by_cases hdi : d i = 0
      · simp [hdi]
      · simp only [hdi, ↓reduceIte]
        have hSdec : ∑ j : Fin n, decAt d i j = S - 1 := by
          have h1 := Finset.add_sum_erase Finset.univ (decAt d i) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
          have heq : ∑ j ∈ Finset.univ.erase i, decAt d i j = ∑ j ∈ Finset.univ.erase i, d j :=
            Finset.sum_congr rfl fun j hj => by
              simp [decAt, (Finset.mem_erase.mp hj).1]
          rw [heq] at h1
          have hself : decAt d i i = d i - 1 := by simp [decAt]
          rw [hself] at h1
          omega
        have hPdec : P = d i * ∏ j : Fin n, (decAt d i j).factorial := by
          have h1 := Finset.mul_prod_erase Finset.univ (fun j => (decAt d i j).factorial) (Finset.mem_univ i)
          have h2 := Finset.mul_prod_erase Finset.univ (fun j => (d j).factorial) (Finset.mem_univ i)
          have heq : ∏ j ∈ Finset.univ.erase i, (decAt d i j).factorial =
              ∏ j ∈ Finset.univ.erase i, (d j).factorial :=
            Finset.prod_congr rfl fun j hj => by
              simp [decAt, (Finset.mem_erase.mp hj).1]
          have hself : decAt d i i = d i - 1 := by simp [decAt]
          have hfac : (d i).factorial = d i * (d i - 1).factorial := by
            cases hd : d i with
            | zero => exact absurd hd hdi
            | succ m => exact Nat.factorial_succ m
          calc P = (d i).factorial * ∏ j ∈ Finset.univ.erase i, (d j).factorial := h2.symm
            _ = d i * ((d i - 1).factorial * ∏ j ∈ Finset.univ.erase i, (d j).factorial) := by
                rw [hfac, mul_assoc]
            _ = d i * ((decAt d i i).factorial * ∏ j ∈ Finset.univ.erase i, (decAt d i j).factorial) := by
                rw [hself, heq]
            _ = d i * ∏ j : Fin n, (decAt d i j).factorial := by rw [h1]
        rw [hPdec, show psiInt (decAt d i) * (d i * ∏ j : Fin n, (decAt d i j).factorial) =
            d i * (psiInt (decAt d i) * ∏ j : Fin n, (decAt d i j).factorial) by ring,
          hmul_eq n (decAt d i), hSdec]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
    cases hS : S with
    | zero => omega
    | succ m =>
      rw [show (∑ i : Fin n, d i) = m + 1 from hS, Nat.add_sub_cancel]
      exact Nat.factorial_succ m
