import OMAStatements.S_mo_91718

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_91718.main := by
  intro f g hf hg
  refine ⟨by simp [hf.map_one, hg.map_one], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have convolution (k : ℕ) :
      (f * g) k = ∑ d ∈ k.divisors, f d * g (k / d) :=
    ArithmeticFunction.mul_apply.trans (Nat.sum_divisorsAntidiagonal fun a b => f a * g b)
  simp only [convolution, Finset.sum_mul_sum]
  rw [← Finset.sum_product m.divisors n.divisors
    (fun p => (f p.1 * g (m / p.1)) * (f p.2 * g (n / p.2)))]
  symm
  -- Multiplying a divisor of each factor gives a divisor of the product.
  -- Taking the gcd with each factor recovers the two divisors.
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 * p.2)
    (fun d => (d.gcd m, d.gcd n)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1,
        mul_ne_zero hm hn⟩
  · intro d _
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn⟩⟩
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have ham := (Nat.mem_divisors.mp ha).1
    have hbn := (Nat.mem_divisors.mp hb).1
    apply Prod.ext
    · change (p.1 * p.2).gcd m = p.1
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel_right p.1 (hmn.of_dvd_right hbn).symm,
        Nat.gcd_eq_right_iff_dvd.mpr ham]
    · change (p.1 * p.2).gcd n = p.2
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel_right p.2 (hmn.of_dvd_left ham),
        Nat.gcd_eq_right_iff_dvd.mpr hbn]
  · intro d hd
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hmn).mpr (Nat.mem_divisors.mp hd).1
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have ham := (Nat.mem_divisors.mp ha).1
    have hbn := (Nat.mem_divisors.mp hb).1
    have hab := (hmn.of_dvd_left ham).of_dvd_right hbn
    have hquot := (hmn.of_dvd_left (Nat.div_dvd_of_dvd ham)).of_dvd_right (Nat.div_dvd_of_dvd hbn)
    change (f p.1 * g (m / p.1)) * (f p.2 * g (n / p.2)) =
      f (p.1 * p.2) * g (m * n / (p.1 * p.2))
    rw [← Nat.div_mul_div_comm ham hbn, hf.map_mul_of_coprime hab, hg.map_mul_of_coprime hquot]
    ac_rfl
