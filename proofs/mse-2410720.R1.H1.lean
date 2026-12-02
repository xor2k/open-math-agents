import OMAReductions.R_mse_2410720_R1
import Mathlib

namespace OMA.R_mse_2410720_R1

-- adapted from `GcdPrimeSound_prime_of_coprime_factorial` in proofs/OeisA113258.conjecture.lean
private theorem prime_of_coprime_factorial {p k : ℕ} (hp : 2 ≤ p) (hk : p.sqrt ≤ k)
    (hg : p.gcd k.factorial = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  have hfac : d ∣ k.factorial := Nat.dvd_factorial (by omega) (hds.trans hk)
  have h := Nat.dvd_gcd hdp hfac
  rw [hg, Nat.dvd_one] at h
  omega

private def certifies (m e : ℕ) : Bool :=
  let p := m ^ 2 + e ^ 2
  Nat.blt e m && Nat.ble 2 p && Nat.beq (p.gcd p.sqrt.factorial) 1

private theorem certifies_sound {m e : ℕ} (h : certifies m e = true) :
    e < m ∧ (m ^ 2 + e ^ 2).Prime := by
  simp only [certifies, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hem, hp⟩, hg⟩ := h
  exact ⟨hem, prime_of_coprime_factorial hp le_rfl hg⟩

private def hasWitness (m : ℕ) : Bool :=
  (List.range' 1 100).any (certifies m)

private theorem hasWitness_sound {m : ℕ} (h : hasWitness m = true) :
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime := by
  obtain ⟨e, he, hcheck⟩ := List.any_eq_true.mp h
  have he0 : 0 < e := by
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp he
    omega
  exact ⟨e, he0, certifies_sound hcheck⟩

-- For each m from 2 through 2000, there is a witness among the first 100 positive integers.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem allWitnesses : (List.range' 2 1999).all hasWitness = true := by
  decide +kernel

end OMA.R_mse_2410720_R1

open OMA.R_mse_2410720_R1 in
theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  intro m hlow hhigh
  have hm : m ∈ List.range' 2 1999 := by
    exact List.mem_range'.mpr ⟨m - 2, by omega, by omega⟩
  exact hasWitness_sound (List.all_eq_true.mp allWitnesses m hm)
