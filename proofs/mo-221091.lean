import OMAStatements.S_mo_221091
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.HigmanHelpers

open OMA.S_mo_221091

private lemma rel_eq (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have h1 : PresentedGroup.mk (Set.range higmanRel) (higmanRel i) = 1 :=
    PresentedGroup.one_of_mem ⟨i, rfl⟩
  simp only [higmanRel, map_mul, map_inv, map_pow] at h1
  exact eq_of_mul_inv_eq_one h1

private lemma pow_conj (i : Fin 4) (k : ℕ) :
    higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹ = higmanGen (i + 1) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      higmanGen i ^ (k + 1) * higmanGen (i + 1) * (higmanGen i ^ (k + 1))⁻¹
          = higmanGen i * (higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹) *
              (higmanGen i)⁻¹ := by
            rw [pow_succ', mul_inv_rev]
            group
      _ = higmanGen i * higmanGen (i + 1) ^ (2 ^ k) * (higmanGen i)⁻¹ := by rw [ih]
      _ = (higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹) ^ (2 ^ k) := by
            rw [conj_pow]
      _ = (higmanGen (i + 1) ^ 2) ^ (2 ^ k) := by rw [rel_eq]
      _ = higmanGen (i + 1) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul, pow_succ']

private lemma ker_step {K : Type} [Group K] (φ : HigmanGroup →* K) {i : Fin 4}
    (hi : φ (higmanGen i) = 1) : φ (higmanGen (i + 1)) = 1 := by
  have hrel := congrArg φ (rel_eq i)
  simp only [map_mul, map_inv, map_pow, hi, one_mul, inv_one, mul_one] at hrel
  have h := congrArg (· * (φ (higmanGen (i + 1)))⁻¹) hrel
  simpa [sq, mul_assoc] using h.symm

private lemma cyclic_collapse (K : Type) [Group K] (φ : HigmanGroup →* K)
    (h : ∃ i : Fin 4, φ (higmanGen i) = 1) (g : HigmanGroup) : φ g = 1 := by
  obtain ⟨i, hi⟩ := h
  have h1 := ker_step φ hi
  have h2 := ker_step φ h1
  have h3 := ker_step φ h2
  have hall : ∀ j : Fin 4, higmanGen j ∈ φ.ker := by
    intro j
    rw [MonoidHom.mem_ker]
    fin_cases i <;> fin_cases j <;> simp_all
  exact PresentedGroup.generated_by (Set.range higmanRel) φ.ker hall g

private lemma comm_trivial (A : Type) [CommGroup A] (φ : HigmanGroup →* A)
    (g : HigmanGroup) : φ g = 1 := by
  have hrel := congrArg φ (rel_eq 0)
  simp only [map_mul, map_inv, map_pow] at hrel
  rw [mul_comm (φ (higmanGen 0)), mul_assoc, mul_inv_cancel, mul_one] at hrel
  have h : φ (higmanGen (0 + 1)) = 1 := by
    have h' := congrArg (· * (φ (higmanGen (0 + 1)))⁻¹) hrel
    simpa [sq, mul_assoc] using h'.symm
  exact cyclic_collapse A φ ⟨0 + 1, h⟩ g

private lemma finite_trivial (H : Type) [Group H] [Fintype H] (φ : HigmanGroup →* H)
    (g : HigmanGroup) : φ g = 1 := by
  by_contra hg
  have hne : ∀ j : Fin 4, φ (higmanGen j) ≠ 1 := by
    intro j hj
    exact hg (cyclic_collapse H φ ⟨j, hj⟩ g)
  let n : Fin 4 → ℕ := fun j => orderOf (φ (higmanGen j))
  have hn_pos : ∀ j : Fin 4, 0 < n j := fun j => orderOf_pos (φ (higmanGen j))
  have hn_gt_one : ∀ j : Fin 4, 1 < n j := by
    intro j
    have hne1 : n j ≠ 1 := fun h => hne j (orderOf_eq_one_iff.mp h)
    have := hn_pos j
    omega
  let N : ℕ := ∏ j : Fin 4, n j
  have hN_pos : 0 < N := Finset.prod_pos (fun j _ => hn_pos j)
  have hN_gt_one : 1 < N := by
    have := Nat.le_of_dvd hN_pos (Finset.dvd_prod_of_mem n (Finset.mem_univ (0 : Fin 4)))
    have := hn_gt_one 0
    omega
  let p : ℕ := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN_gt_one.ne'
  have hp_dvd_N : p ∣ N := Nat.minFac_dvd N
  obtain ⟨j, _, hp_dvd_nj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_dvd_N
  let i : Fin 4 := j - 1
  have hij : i + 1 = j := sub_add_cancel j 1
  have hp_dvd : p ∣ n (i + 1) := hij ▸ hp_dvd_nj
  have hconj := congrArg φ (pow_conj i (n i))
  simp only [map_mul, map_inv, map_pow] at hconj
  have hpow1 : φ (higmanGen i) ^ n i = 1 := pow_orderOf_eq_one _
  rw [hpow1, one_mul, inv_one, mul_one] at hconj
  have hpow2_ge : 1 ≤ 2 ^ n i := Nat.one_le_pow _ _ (by omega)
  have hpow_sub : φ (higmanGen (i + 1)) ^ (2 ^ n i - 1) = 1 := by
    have hmul : φ (higmanGen (i + 1)) ^ (2 ^ n i - 1) * φ (higmanGen (i + 1)) =
        1 * φ (higmanGen (i + 1)) := by
      rw [← pow_succ, Nat.sub_add_cancel hpow2_ge, one_mul]
      exact hconj.symm
    exact mul_right_cancel hmul
  have hni1_dvd : n (i + 1) ∣ 2 ^ n i - 1 := orderOf_dvd_of_pow_eq_one hpow_sub
  have hp_dvd_mers : p ∣ 2 ^ n i - 1 := hp_dvd.trans hni1_dvd
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd_mers
    have h2_dvd : 2 ∣ 2 ^ n i := dvd_pow_self 2 (hn_pos i).ne'
    have h2_dvd_one : 2 ∣ 1 := by
      have : 2 ^ n i - 1 + 1 = 2 ^ n i := Nat.sub_add_cancel hpow2_ge
      exact (Nat.dvd_add_right hp_dvd_mers).mp (this ▸ h2_dvd)
    omega
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    exact hp_ne_two ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)
  have h2_pow : (2 : ZMod p) ^ n i = 1 := by
    have hcast : ((2 ^ n i - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_mers
    have heq : (2 ^ n i - 1 : ℕ) + 1 = 2 ^ n i := Nat.sub_add_cancel hpow2_ge
    have hcast2 := congrArg (Nat.cast : ℕ → ZMod p) heq
    push_cast at hcast2
    rw [hcast, zero_add] at hcast2
    exact hcast2.symm
  let d : ℕ := orderOf (2 : ZMod p)
  have hd_dvd_ni : d ∣ n i := orderOf_dvd_of_pow_eq_one h2_pow
  have hd_dvd_pm1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne_zero
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    have h21 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp hd1
    have h10 : ((1 : ℕ) : ZMod p) = 0 := by
      have := congrArg (· - 1) h21
      simp only [sub_self] at this
      rw [← this]; norm_num
    have hp1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h10
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  let q : ℕ := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd_ne_one
  have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
  have hq_lt_p : q < p := by
    have hq_le : q ≤ p - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hq_dvd_d.trans hd_dvd_pm1)
    have := hp.one_lt
    omega
  have hq_dvd_N : q ∣ N :=
    (hq_dvd_d.trans hd_dvd_ni).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_N
  omega

end OMA.HigmanHelpers

theorem OMA.solution : type_of% @OMA.S_mo_221091.main :=
  ⟨OMA.HigmanHelpers.rel_eq,
   OMA.HigmanHelpers.pow_conj,
   OMA.HigmanHelpers.cyclic_collapse,
   OMA.HigmanHelpers.comm_trivial,
   OMA.HigmanHelpers.finite_trivial⟩
