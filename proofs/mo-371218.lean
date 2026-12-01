import OMAStatements.S_mo_371218

/-!
A finite-field hyperplane cover by dot-product kernels over `(ZMod p)^m` yields a
nonempty zero-sum subset via an additive character sum with a primitive `p`-th
root of unity. When the integer vectors have subset sums strictly between `-p`
and `p` in every coordinate, the modular zero sum lifts to an exact integer zero
sum, and linearity transfers it to the real image.
-/

open OMA.S_mo_371218

private lemma exists_nonempty_zero_sum_mod {p m k : ℕ} (hp : p.Prime)
    (v : Fin k → Fin m → ZMod p)
    (hcov : ∀ x : Fin m → ZMod p, ∃ i : Fin k, (∑ j : Fin m, v i j * x j) = 0) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j : Fin m, (∑ i ∈ S, v i j) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let χ : ZMod p → ℂ := fun u => ζ ^ u.val
  have hχ_zero : χ 0 = 1 := by
    simp [χ]
  have hχ_pow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hχ_add : ∀ u w : ZMod p, χ (u + w) = χ u * χ w := by
    intro u w
    simp only [χ, ZMod.val_add, hχ_pow_mod, pow_add]
  have hχ_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod p),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro ι _ s f
    induction s using Finset.induction with
    | empty => simp [hχ_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hχ_add, ih]
  have hχ_univ_sum : ∑ u : ZMod p, χ u = 0 := by
    have h_bij : ∑ u : ZMod p, χ u = ∑ r ∈ Finset.range p, ζ ^ r := by
      refine Finset.sum_bij (fun (u : ZMod p) _ => u.val) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_range.mpr (ZMod.val_lt u)
      · intro u₁ _ u₂ _ h
        exact ZMod.val_injective p h
      · intro r hr
        refine ⟨(r : ZMod p), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)
      · intro u _
        rfl
    rw [h_bij]
    exact hζ.geom_sum_eq_zero hp.one_lt
  have hχ_mul_sum : ∀ c : ZMod p, ∑ t : ZMod p, χ (c * t) = if c = 0 then (p : ℂ) else 0 := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [hχ_zero, ZMod.card]
    · rw [if_neg hc]
      rw [Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun t => χ (c * t)) χ (fun t => rfl)]
      exact hχ_univ_sum
  have h_inner_sum : ∀ w : Fin m → ZMod p,
      (∑ x : Fin m → ZMod p, χ (∑ j : Fin m, w j * x j)) =
        if (∀ j : Fin m, w j = 0) then (p : ℂ) ^ m else 0 := by
    intro w
    have h_rew : ∀ x : Fin m → ZMod p,
        χ (∑ j : Fin m, w j * x j) = ∏ j : Fin m, χ (w j * x j) :=
      fun x => hχ_sum Finset.univ (fun j => w j * x j)
    simp_rw [h_rew, ← Fintype.prod_sum (fun j t => χ (w j * t)), hχ_mul_sum]
    by_cases hw : ∀ j : Fin m, w j = 0
    · rw [if_pos hw]
      calc
        ∏ j : Fin m, (if w j = 0 then (p : ℂ) else 0)
            = ∏ _j : Fin m, (p : ℂ) := Finset.prod_congr rfl fun j _ => if_pos (hw j)
        _ = (p : ℂ) ^ m := by simp
    · rw [if_neg hw]
      push Not at hw
      obtain ⟨j, hj⟩ := hw
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have h_zero_prod : ∀ x : Fin m → ZMod p,
      (∏ i : Fin k, (1 + (-χ (∑ j : Fin m, v i j * x j)))) = 0 := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi, hχ_zero, add_neg_cancel]
  have h_total_zero :
      (∑ x : Fin m → ZMod p, ∏ i : Fin k, (1 + (-χ (∑ j : Fin m, v i j * x j)))) = 0 := by
    simp [h_zero_prod]
  have h_expand :
      (∑ x : Fin m → ZMod p, ∏ i : Fin k, (1 + (-χ (∑ j : Fin m, v i j * x j)))) =
        ∑ S : Finset (Fin k), (-1 : ℂ) ^ S.card *
          (if ∀ j : Fin m, (∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0) := by
    have h_prod : ∀ x : Fin m → ZMod p,
        (∏ i : Fin k, (1 + (-χ (∑ j : Fin m, v i j * x j)))) =
          ∑ S : Finset (Fin k), ∏ i ∈ S, (-χ (∑ j : Fin m, v i j * x j)) := by
      intro x
      rw [Finset.prod_one_add (s := Finset.univ)
        (f := fun i => -χ (∑ j : Fin m, v i j * x j)), Finset.powerset_univ]
    simp_rw [h_prod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h_term : ∀ x : Fin m → ZMod p,
        (∏ i ∈ S, (-χ (∑ j : Fin m, v i j * x j))) =
          (-1 : ℂ) ^ S.card * χ (∑ j : Fin m, (∑ i ∈ S, v i j) * x j) := by
      intro x
      have h_neg : (∏ i ∈ S, (-χ (∑ j : Fin m, v i j * x j))) =
          ∏ i ∈ S, ((-1 : ℂ) * χ (∑ j : Fin m, v i j * x j)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        ring
      rw [h_neg, Finset.prod_mul_distrib, Finset.prod_const, ← hχ_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    simp_rw [h_term, ← Finset.mul_sum, h_inner_sum]
  have h_total := h_expand.symm.trans h_total_zero
  by_contra hnone
  push Not at hnone
  have h_empty_only :
      (∑ S : Finset (Fin k), (-1 : ℂ) ^ S.card *
        (if ∀ j : Fin m, (∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0)) =
        (-1 : ℂ) ^ (∅ : Finset (Fin k)).card *
          (if ∀ j : Fin m, (∑ i ∈ (∅ : Finset (Fin k)), v i j) = 0 then (p : ℂ) ^ m else 0) := by
    refine Finset.sum_eq_single (∅ : Finset (Fin k)) ?_ ?_
    · intro S _ hSne
      obtain ⟨j, hj⟩ := hnone S (Finset.nonempty_iff_ne_empty.mpr hSne)
      rw [if_neg (fun h => hj (h j)), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h_empty_only] at h_total
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, implies_true,
    ite_true] at h_total
  exact pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero) h_total

theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb hcov hrange
  obtain ⟨S, hS_ne, hS_mod⟩ :=
    exists_nonempty_zero_sum_mod hp (fun i j => (a i j : ZMod p)) hcov
  have hS_int : ∀ j : Fin m, (∑ i ∈ S, a i j) = 0 := by
    intro j
    have hdvd : (p : ℤ) ∣ ∑ i ∈ S, a i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [Int.cast_sum] using hS_mod j)
    have h_low : -(p : ℤ) < ∑ i ∈ S, a i j := by
      have h1 : -(p : ℤ) < ∑ i : Fin k, min (a i j) 0 := (hrange j).1
      have h_sdiff : (∑ i ∈ Finset.univ \ S, min (a i j) 0) + (∑ i ∈ S, min (a i j) 0) =
          ∑ i : Fin k, min (a i j) 0 :=
        Finset.sum_sdiff (Finset.subset_univ S)
      have h_nonpos : (∑ i ∈ Finset.univ \ S, min (a i j) 0) ≤ 0 :=
        Finset.sum_nonpos fun i _ => min_le_right _ _
      have h2 : ∑ i : Fin k, min (a i j) 0 ≤ ∑ i ∈ S, min (a i j) 0 := by
        linarith
      have h3 : ∑ i ∈ S, min (a i j) 0 ≤ ∑ i ∈ S, a i j :=
        Finset.sum_le_sum fun i _ => min_le_left _ _
      linarith
    have h_high : ∑ i ∈ S, a i j < (p : ℤ) := by
      have h1 : ∑ i ∈ S, a i j ≤ ∑ i ∈ S, max (a i j) 0 :=
        Finset.sum_le_sum fun i _ => le_max_left _ _
      have h_sdiff : (∑ i ∈ Finset.univ \ S, max (a i j) 0) + (∑ i ∈ S, max (a i j) 0) =
          ∑ i : Fin k, max (a i j) 0 :=
        Finset.sum_sdiff (Finset.subset_univ S)
      have h_nonneg : 0 ≤ ∑ i ∈ Finset.univ \ S, max (a i j) 0 :=
        Finset.sum_nonneg fun i _ => le_max_right _ _
      have h2 : ∑ i ∈ S, max (a i j) 0 ≤ ∑ i : Fin k, max (a i j) 0 := by
        linarith
      have h3 : ∑ i : Fin k, max (a i j) 0 < (p : ℤ) := (hrange j).2
      linarith
    obtain ⟨q, hq⟩ := hdvd
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hq_zero : q = 0 := by
      rw [hq] at h_low h_high
      nlinarith
    rw [hq, hq_zero, mul_zero]
  refine ⟨S, hS_ne, hS_int, ?_⟩
  have h_sum_b : (∑ i ∈ S, b i) = ∑ i ∈ S, L (fun j => (a i j : ℝ)) :=
    Finset.sum_congr rfl fun i _ => hb i
  rw [h_sum_b, ← map_sum L]
  have h_zero_vec : (∑ i ∈ S, fun j : Fin m => (a i j : ℝ)) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.zero_apply, ← Int.cast_sum, hS_int j, Int.cast_zero]
  rw [h_zero_vec, map_zero]
