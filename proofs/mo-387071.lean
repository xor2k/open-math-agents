import OMAStatements.S_mo_387071
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Group

open Subgroup

private lemma conj_pow_eq_pow_two_pow {G : Type} [Group G] (a c : G)
    (h : c * a * c⁻¹ = a ^ 2) :
    ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := conj_pow_eq_pow_two_pow a c h k
    calc
      c ^ (k + 1) * a * (c ^ (k + 1))⁻¹
          = (c ^ k * c) * a * (c ^ k * c)⁻¹ := by rw [pow_succ]
      _ = c ^ k * (c * a * c⁻¹) * (c ^ k)⁻¹ := by group
      _ = c ^ k * a ^ 2 * (c ^ k)⁻¹ := by rw [h]
      _ = (c ^ k * a * (c ^ k)⁻¹) ^ 2 := by
          rw [sq, sq]
          group
      _ = (a ^ (2 ^ k)) ^ 2 := by rw [ih]
      _ = a ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

private lemma one_of_dvd_two_pow_sub_one {n : ℕ} (hn_pos : 0 < n) (hdvd : n ∣ 2 ^ n - 1) :
    n = 1 := by
  by_contra hn1
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp_dvd : p ∣ 2 ^ n - 1 := hpn.trans hdvd
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 hn_pos.ne'
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_sub heven hp_dvd
      rwa [Nat.sub_sub_self Nat.one_le_two_pow] at this
    omega
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h0
    exact hp_ne_two (Nat.le_antisymm (Nat.le_of_dvd (by decide) h0) hp.two_le)
  have h2p : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne_zero
  have h2n : (2 : ZMod p) ^ n = 1 := by
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ n - 1) p).mpr hp_dvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hord : orderOf (2 : ZMod p) ∣ Nat.gcd n (p - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2n) (orderOf_dvd_of_pow_eq_one h2p)
  have hgcd : Nat.gcd n (p - 1) = 1 := by
    by_contra hgcd1
    set q := (Nat.gcd n (p - 1)).minFac
    have hq : q.Prime := Nat.minFac_prime hgcd1
    have hqn : q ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n (p - 1))
    have hqp : q ∣ p - 1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n (p - 1))
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp
    have hp_le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
    have hp2 : 2 ≤ p := hp.two_le
    omega
  rw [hgcd, Nat.dvd_one, orderOf_eq_one_iff] at hord
  have h10 : (1 : ZMod p) = 0 := by
    calc
      (1 : ZMod p) = 2 - 1 := by norm_num
      _ = 1 - 1 := by rw [hord]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  have ha : a = 1 := by
    have hfin : IsOfFinOrder a := isOfFinOrder_of_finite a
    have hn_pos : 0 < orderOf a := hfin.orderOf_pos
    set n := orderOf a
    have hc_pow : (b⁻¹ * a * b) ^ n = 1 := by
      have hconj := conj_pow (a := b⁻¹) (b := a) (i := n)
      simp only [inv_inv] at hconj
      rw [hconj, pow_orderOf_eq_one]
      simp
    have ha_pow : a ^ (2 ^ n) = a := by
      rw [← conj_pow_eq_pow_two_pow a (b⁻¹ * a * b) h n, hc_pow]
      simp
    have ha_pow' : a ^ (2 ^ n - 1) = 1 := by
      have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hmul : a ^ (2 ^ n - 1) * a = 1 * a := by
        rw [← pow_succ, Nat.sub_add_cancel hle, ha_pow, one_mul]
      exact mul_right_cancel hmul
    have hdvd : n ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one ha_pow'
    have hn1 : n = 1 := one_of_dvd_two_pow_sub_one hn_pos hdvd
    exact orderOf_eq_one_iff.mp hn1
  refine ⟨ha, fun htop => ?_⟩
  subst ha
  refine ⟨b, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure ({(1 : G), b} : Set G) := htop ▸ Subgroup.mem_top g
  have hcl : Subgroup.closure ({(1 : G), b} : Set G) = Subgroup.zpowers b := by
    rw [Subgroup.zpowers_eq_closure]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
    · intro x hx
      rcases hx with rfl | rfl
      · exact one_mem _
      · exact Subgroup.subset_closure rfl
    · intro x hx
      simp [hx]
  exact Subgroup.mem_zpowers_iff.mp (hcl ▸ hg)
