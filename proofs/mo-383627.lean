import OMAStatements.S_mo_383627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  obtain ⟨p, hp⟩ : ∃ p, CharP F p := CharP.exists F
  have hpp : p.Prime := CharP.char_is_prime F p
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨n, hn, hcard⟩ := FiniteField.card F p
  have h2 : p = 2 := by
    rw [hF] at hcard
    have hdvd : p ∣ 4 := by
      rw [hcard]; exact dvd_pow_self p n.ne_zero
    have : p ∣ 2 ^ 2 := by simpa using hdvd
    exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow this)
  subst h2
  have hcube : ∀ x : F, x * x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hF] at this
      simpa [pow_succ, mul_assoc] using this
  have hsum : ∀ v : Fin 4 → F, ∑ i, v i * v i ^ 2 =
      ((Finset.univ.filter (fun i => v i ≠ 0)).card : F) := by
    intro v
    simp only [hcube]
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : v i = 0 <;> simp [h]
  have hiff : ∀ v : Fin 4 → F, ∑ i, v i * v i ^ 2 = 0 ↔
      Even (Finset.univ.filter (fun i => v i ≠ 0)).card := by
    intro v
    rw [hsum, CharP.cast_eq_zero_iff F 2, even_iff_two_dvd]
  obtain ⟨e0⟩ : Nonempty (F ≃ Fin 4) := by
    apply Fintype.card_eq.mp; simp [hF]
  let e : F ≃ Fin 4 := (e0.trans (Equiv.swap (e0 0) 0)) 
  have he : e 0 = 0 := by simp [e]
  have : Fintype.card {v : Fin 4 → F // v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0} =
      Fintype.card {w : Fin 4 → Fin 4 // w ≠ 0 ∧ Even (Finset.univ.filter (fun i => w i ≠ 0)).card} := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e) ?_
    intro v
    have h0 : ∀ i, e (v i) ≠ 0 ↔ v i ≠ 0 := fun i => by
      rw [← he]; exact e.injective.ne_iff
    have h0' : ∀ i, e (v i) = 0 ↔ v i = 0 := fun i => not_iff_not.mp (h0 i)
    show (v ≠ 0 ∧ _) ↔ ((fun i => e (v i)) ≠ 0 ∧ Even (Finset.univ.filter fun i => e (v i) ≠ 0).card)
    rw [hiff]
    simp only [Ne, funext_iff, Pi.zero_apply, h0']
  rw [this]
  set_option maxRecDepth 100000 in decide
