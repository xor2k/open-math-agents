import OMAStatements.S_mo_469858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469858.main := by
  constructor
  · intro R ι _ p _ s f m hp
    let : Fact p.Prime := ⟨hp⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, sum_pow_char]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← pow_mul]
  · intro F _ _ k hk
    classical
    have hcard_u : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    constructor
    · intro hndvd
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hgk : g ^ k ≠ 1 := by
        intro heq
        have hord : orderOf g = Fintype.card Fˣ := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
        have hd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one heq
        rw [hord, hcard_u] at hd
        exact hndvd hd
      have hmul : (g : F) ^ k * ∑ c : F, c ^ k = ∑ c : F, c ^ k := by
        rw [Finset.mul_sum]
        have hbij : (∑ c : F, (g : F) ^ k * c ^ k) = ∑ c : F, ((g : F) * c) ^ k :=
          Finset.sum_congr rfl fun c _ ↦ by rw [mul_pow]
        rw [hbij]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : F) g.ne_zero) _ _ (fun _ ↦ rfl)
      have hsub : ((g : F) ^ k - 1) * ∑ c : F, c ^ k = 0 := by linear_combination hmul
      have hne : (g : F) ^ k - 1 ≠ 0 := by
        intro h0
        apply hgk
        apply Units.ext
        simpa [sub_eq_zero] using h0
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · have h0 : (0 : F) ^ (Fintype.card F - 1) = 0 := by
        have hgt : 1 < Fintype.card F := Fintype.one_lt_card
        exact zero_pow (by omega)
      have hsum : (∑ c : F, c ^ (Fintype.card F - 1)) =
          ∑ c ∈ Finset.univ.erase (0 : F), (1 : F) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c : F ↦ c ^ (Fintype.card F - 1)) (Finset.mem_univ 0),
          h0, zero_add]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : c ≠ 0 := (Finset.mem_erase.mp hc).1
        let u : Fˣ := Units.mk0 c hne
        have hu : u ^ (Fintype.card F - 1) = 1 := by
          rw [← hcard_u]; exact pow_card_eq_one
        simpa [u] using congrArg Units.val hu
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
      have hsub : ((Fintype.card F - 1 : ℕ) : F) = ((Fintype.card F : ℕ) : F) - 1 := by
        have hge : 1 ≤ Fintype.card F := Fintype.card_pos
        rw [Nat.cast_sub hge, Nat.cast_one]
      rw [hsub, hq0, zero_sub]
