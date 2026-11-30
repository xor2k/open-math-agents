import OMAStatements.S_mo_432968
import Mathlib

namespace OMA.P_mo_432968

open Finset OMA.S_mo_432968

/-- monotonicity of the expectation in the payoff -/
lemma expected_mono {n : ℕ} (d : Fin n → ℕ) (f g : Finset (Fin n) → ℝ) (hfg : ∀ s, f s ≤ g s) :
    ∀ q s, expected d f q s ≤ expected d g q s := by
  intro q
  induction q with
  | zero => intro s; exact hfg s
  | succ q ih =>
    intro s
    simp only [expected]
    split_ifs with hs
    · exact hfg _
    · refine sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (ih _) (by positivity)

/-- the survival bound: payoff constant plus weights of survivors -/
lemma expected_lin {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (S C : ℝ) (hS : 0 < S)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ q s, (∑ j ∈ s, (d j : ℝ)) ≤ S →
      expected d (fun t => C + ∑ i ∈ t, a i) q s ≤
        C + ∑ i ∈ s, a i * (1 - (d i : ℝ) / S) ^ q := by
  intro q
  induction q with
  | zero => intro s _; simp [expected]
  | succ q ih =>
    intro s hsS
    simp only [expected]
    split_ifs with hs
    · subst hs; simp
    · have hne : s.Nonempty := nonempty_iff_ne_empty.mpr hs
      have hD : 0 < ∑ j ∈ s, (d j : ℝ) := by
        obtain ⟨x, hx⟩ := hne
        exact lt_of_lt_of_le (by exact_mod_cast hd x)
          (single_le_sum (f := fun j => (d j : ℝ)) (fun j _ => by positivity) hx)
      set D := ∑ j ∈ s, (d j : ℝ) with hDdef
      have hdi : ∀ i ∈ s, (d i : ℝ) ≤ D := fun i hi =>
        single_le_sum (f := fun j => (d j : ℝ)) (fun j _ => by positivity) hi
      have hx0 : ∀ i ∈ s, 0 ≤ 1 - (d i : ℝ) / S := by
        intro i hi
        have := hdi i hi
        rw [sub_nonneg, div_le_one hS]; linarith
      -- step 1: induction hypothesis inside
      have step1 : ∑ l ∈ s, (d l : ℝ) / D * expected d (fun t => C + ∑ i ∈ t, a i) q (s.erase l) ≤
          ∑ l ∈ s, (d l : ℝ) / D * (C + ∑ i ∈ s.erase l, a i * (1 - (d i : ℝ) / S) ^ q) := by
        refine sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left (ih _ ?_) (by positivity))
        calc ∑ j ∈ s.erase l, (d j : ℝ) ≤ D :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ S := hsS
      refine le_trans step1 ?_
      have hp1 : ∑ l ∈ s, (d l : ℝ) / D = 1 := by
        rw [← sum_div]; exact div_self hD.ne'
      -- rewrite the double sum
      have hrw : ∑ l ∈ s, (d l : ℝ) / D * (C + ∑ i ∈ s.erase l, a i * (1 - (d i : ℝ) / S) ^ q) =
          C + ∑ i ∈ s, a i * (1 - (d i : ℝ) / S) ^ q * (1 - (d i : ℝ) / D) := by
        have e1 : ∀ l ∈ s, (d l : ℝ) / D * (C + ∑ i ∈ s.erase l, a i * (1 - (d i : ℝ) / S) ^ q) =
            (d l : ℝ) / D * C + ∑ i ∈ s, (d l : ℝ) / D * (a i * (1 - (d i : ℝ) / S) ^ q) -
              (d l : ℝ) / D * (a l * (1 - (d l : ℝ) / S) ^ q) := by
          intro l hl
          rw [← sum_erase_add _ _ hl, mul_add, mul_sum]
          ring
        rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, ← sum_mul, hp1, sum_comm]
        simp_rw [← sum_mul, hp1]
        simp only [one_mul]
        rw [add_sub_assoc, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl (fun i _ => ?_); ring
      rw [hrw]
      have : ∑ i ∈ s, a i * (1 - (d i : ℝ) / S) ^ q * (1 - (d i : ℝ) / D) ≤
          ∑ i ∈ s, a i * (1 - (d i : ℝ) / S) ^ (q + 1) := by
        refine sum_le_sum (fun i hi => ?_)
        rw [pow_succ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i) (pow_nonneg (hx0 i hi) _))
        have : (d i : ℝ) / S ≤ (d i : ℝ) / D :=
          div_le_div_of_nonneg_left (by positivity) hD hsS
        linarith
      linarith

lemma top_le {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (L : ℝ) (hL : 0 ≤ L) (s : Finset (Fin n)) :
    (topDegrees d m s : ℝ) ≤ m * L + ∑ i ∈ s, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
  have ha : ∀ i, 0 ≤ (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
    intro i; split_ifs <;> positivity
  have hnn : 0 ≤ m * L + ∑ i ∈ s, (if L < (d i : ℝ) then (d i : ℝ) else 0) :=
    add_nonneg (by positivity) (sum_nonneg (fun i _ => ha i))
  unfold topDegrees
  rcases (s.powersetCard m).eq_empty_or_nonempty with he | hne
  · rw [he, sup_empty]; simpa using hnn
  · obtain ⟨u, hu, hEq⟩ := exists_mem_eq_sup _ hne (fun u => ∑ i ∈ u, d i)
    rw [hEq]
    rw [mem_powersetCard] at hu
    push_cast
    calc ∑ i ∈ u, (d i : ℝ) ≤ ∑ i ∈ u, (L + (if L < (d i : ℝ) then (d i : ℝ) else 0)) := by
          refine sum_le_sum (fun i _ => ?_)
          split_ifs with h
          · linarith
          · push Not at h; linarith
      _ = m * L + ∑ i ∈ u, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
          rw [sum_add_distrib, sum_const, hu.2]; simp
      _ ≤ _ := by
          linarith [sum_le_sum_of_subset_of_nonneg hu.1 (fun i _ _ => ha i)]

theorem main_thm :
    ∀ (n q m : ℕ) (d : Fin n → ℕ), 2 ≤ n → 0 < m → q + m ≤ n →
    (∀ i, 0 < d i) → (∑ i, d i = 2*(n-1)) →
    let S : ℝ := 2*((n:ℝ)-1)
    let E := expected d (fun s => topDegrees d m s) q Finset.univ
    (∀ L : ℝ, 0 ≤ L → E ≤ m*L + S*Real.exp (-(q:ℝ)*L/S)) ∧
      (m ≤ q → E ≤ (S*m/q) * (1 + Real.log ((q:ℝ)/m))) := by
  intro n q m d hn hm hqm hd hsum S E
  have hSdef : S = 2*((n:ℝ)-1) := rfl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 < S := by rw [hSdef]; linarith
  have hsumR : ∑ i, (d i : ℝ) = S := by
    rw [hSdef]
    have : ((∑ i, d i : ℕ) : ℝ) = ((2 * (n - 1) : ℕ) : ℝ) := by rw [hsum]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  have bound : ∀ L : ℝ, 0 ≤ L → E ≤ m*L + S*Real.exp (-(q:ℝ)*L/S) := by
    intro L hL
    set a : Fin n → ℝ := fun i => if L < (d i : ℝ) then (d i : ℝ) else 0 with hadef
    have ha : ∀ i, 0 ≤ a i := by intro i; simp only [hadef]; split_ifs <;> positivity
    have h1 : E ≤ expected d (fun t => (m * L : ℝ) + ∑ i ∈ t, a i) q univ :=
      expected_mono d _ _ (fun s => top_le d m L hL s) q univ
    have h2 := expected_lin d hd S (m * L) hS a ha q univ (le_of_eq hsumR)
    refine le_trans h1 (le_trans h2 ?_)
    have h3 : ∑ i, a i * (1 - (d i : ℝ) / S) ^ q ≤ ∑ i, (d i : ℝ) * Real.exp (-(q:ℝ)*L/S) := by
      refine sum_le_sum (fun i _ => ?_)
      have hdi : (d i : ℝ) ≤ S := by
        rw [← hsumR]
        exact single_le_sum (f := fun j => (d j : ℝ)) (fun j _ => by positivity) (mem_univ i)
      have hx0 : 0 ≤ 1 - (d i : ℝ) / S := by
        rw [sub_nonneg, div_le_one hS]; exact hdi
      simp only [hadef]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (1 - (d i : ℝ) / S) ^ q ≤ (Real.exp (-((d i : ℝ) / S))) ^ q := by
              refine pow_le_pow_left₀ hx0 ?_ _
              have := Real.add_one_le_exp (-((d i : ℝ) / S)); linarith
          _ = Real.exp (-(q:ℝ) * (d i : ℝ) / S) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(q:ℝ)*L/S) := by
              apply Real.exp_le_exp.mpr
              rw [div_le_div_iff_of_pos_right hS]
              have : (0 : ℝ) ≤ q := by positivity
              nlinarith
      · simp only [zero_mul]; positivity
    rw [← sum_mul, hsumR] at h3
    linarith
  refine ⟨bound, fun hmq => ?_⟩
  have hq : 0 < q := lt_of_lt_of_le hm hmq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmqR : (m : ℝ) ≤ q := by exact_mod_cast hmq
  have hlog : 0 ≤ Real.log ((q:ℝ)/m) := Real.log_nonneg (by rw [le_div_iff₀ hmR]; linarith)
  have := bound (S / q * Real.log ((q:ℝ)/m)) (by positivity)
  have he : Real.exp (-(q:ℝ) * (S / q * Real.log ((q:ℝ)/m)) / S) = m / q := by
    have : -(q:ℝ) * (S / q * Real.log ((q:ℝ)/m)) / S = - Real.log ((q:ℝ)/m) := by
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [he] at this
  calc E ≤ m * (S / q * Real.log ((q:ℝ)/m)) + S * (m / q) := this
    _ = (S*m/q) * (1 + Real.log ((q:ℝ)/m)) := by ring

end OMA.P_mo_432968

theorem OMA.solution : type_of% @OMA.S_mo_432968.main := OMA.P_mo_432968.main_thm
