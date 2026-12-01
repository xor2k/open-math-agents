import OMAStatements.S_mo_66962

open Polynomial

private noncomputable def elementary {m : ℕ} (a : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, a i

private theorem coeff_root_product {m j : ℕ} (a : Fin m → ℂ) (hj : j ≤ m) :
    (∏ i : Fin m, (X - C (a i))).coeff j = (-1) ^ (m - j) * elementary a (m - j) := by
  let s : Finset (Fin m) := Finset.univ
  have hc : (s.val.map a).card = m := by simp [s]
  have h := Multiset.prod_X_sub_C_coeff (s.val.map a) (k := j) (by rwa [hc])
  rw [hc, Multiset.map_map, Finset.esymm_map_val] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_66962.main := by
  intro n hn a b
  let p := ∏ i : Fin n, (X - C (a i))
  let q := ∏ i : Fin (n - 1), (X - C (b i))
  change derivative p = C (n : ℂ) * q ↔
    ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      elementary b k = ((n : ℂ) - (k : ℂ)) / (n : ℂ) * elementary a k
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- At degree j, both root products contribute the same sign (-1)^k.
  have hcoeff (j k : ℕ) (hjk : j + k = n - 1) :
      (derivative p).coeff j = (C (n : ℂ) * q).coeff j ↔
        elementary b k = ((n : ℂ) - (k : ℂ)) / (n : ℂ) * elementary a k := by
    have ha := coeff_root_product a (j := j + 1) (by omega)
    have hb := coeff_root_product b (j := j) (by omega)
    rw [show n - (j + 1) = k by omega] at ha
    rw [show n - 1 - j = k by omega] at hb
    have hcast : (j : ℂ) + 1 = (n : ℂ) - (k : ℂ) := by
      rw [← Nat.cast_succ, ← Nat.cast_sub (show k ≤ n by omega)]
      exact congrArg (fun m : ℕ => (m : ℂ)) (by omega)
    rw [coeff_derivative, coeff_C_mul, ha, hb, hcast, div_mul_eq_mul_div,
      eq_div_iff_mul_eq hn₀]
    let sign : ℂ := (-1) ^ k
    change sign * elementary a k * ((n : ℂ) - (k : ℂ)) =
        (n : ℂ) * (sign * elementary b k) ↔ _
    rw [show sign * elementary a k * ((n : ℂ) - (k : ℂ)) =
          sign * (((n : ℂ) - (k : ℂ)) * elementary a k) by ring,
        show (n : ℂ) * (sign * elementary b k) = sign * (elementary b k * (n : ℂ)) by ring,
        mul_right_inj' (show sign ≠ 0 from pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
    exact eq_comm
  constructor
  · intro h k _ hk
    exact (hcoeff (n - 1 - k) k (by omega)).mp (congrArg (fun r => r.coeff (n - 1 - k)) h)
  · intro h
    apply Polynomial.ext
    intro j
    by_cases hj : j ≤ n - 1
    · by_cases htop : j = n - 1
      · apply (hcoeff j 0 (by omega)).mpr
        simp [elementary, hn₀]
      · exact (hcoeff j (n - 1 - j) (by omega)).mpr (h _ (by omega) (by omega))
    · have hp : p.natDegree = n := by simp [p]
      have hq : q.natDegree = n - 1 := by simp [q]
      rw [coeff_derivative, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < j + 1),
        coeff_eq_zero_of_natDegree_lt (p := q) (by omega : q.natDegree < j),
        zero_mul, mul_zero]
