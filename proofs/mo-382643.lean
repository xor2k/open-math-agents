import OMAStatements.S_mo_382643

open Filter Topology

-- The reciprocal differences telescope to 1.
private theorem telescoping :
    HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun m => ?_) 1).2
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hsum : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h
    convert hsum using 1
    ext N
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      Finset.sum_range_sub' (fun m : ℕ => 1 / ((m : ℝ) + 1)) N
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

-- For a fixed denominator, the powers form a geometric series.
private theorem geometric (m : ℕ) :
    HasSum (fun n : ℕ => 1 / ((m : ℝ) + 2) ^ (n + 2))
      (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
  have hm : 1 < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlt : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 hm
  have h := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left
    (1 / ((m : ℝ) + 2) ^ 2)
  have hval : 1 / ((m : ℝ) + 2) ^ 2 * (1 - 1 / ((m : ℝ) + 2))⁻¹ =
      1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
    have hratio : 1 - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
      field_simp
      ring
    rw [hratio, inv_div]
    field_simp
    ring
  rw [hval] at h
  refine h.congr_fun fun n => ?_
  rw [pow_add, div_pow]
  simp [mul_comm]

private theorem zeta_tail (n : ℕ) :
    riemannZeta ((n : ℂ) + 2) - 1 = ∑' m : ℕ, 1 / ((m : ℂ) + 2) ^ (n + 2) := by
  have hn : 1 < n + 2 := by omega
  have hs : Summable (fun m : ℕ => 1 / (m : ℂ) ^ (n + 2)) := by
    simpa only [Complex.cpow_natCast] using
      (Complex.summable_one_div_nat_cpow (p := ((n + 2 : ℕ) : ℂ))).2
        (by exact_mod_cast hn)
  have hs' := (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℂ) ^ (n + 2)) 1).2 hs
  have hcast : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by simp
  rw [hcast, zeta_nat_eq_tsum_of_gt_one hn,
    hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add]
  simp [Nat.cast_add, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  let f : ℕ × ℕ → ℝ := fun p => 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)
  have hgeom (m : ℕ) :
      HasSum (fun n : ℕ => f (m, n)) (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) :=
    geometric m
  -- The nonnegative double series is summable by its geometric row sums.
  have hf : Summable f := by
    have hnonneg : 0 ≤ f := fun p => by
      dsimp [f]
      positivity
    refine (summable_prod_of_nonneg hnonneg).2
      ⟨fun m => (hgeom m).summable, ?_⟩
    simp_rw [(hgeom _).tsum_eq]
    exact telescoping.summable
  have hprod : HasSum f 1 :=
    hf.hasSum_iff.2 ((hf.hasSum.prod_fiberwise hgeom).unique telescoping)
  have hswap : HasSum (fun p : ℕ × ℕ => f p.swap) 1 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hprod
  have hreal : HasSum (fun n : ℕ => ∑' m : ℕ, f (m, n)) 1 :=
    hswap.prod_fiberwise fun n => (hswap.summable.prod_factor n).hasSum
  have hcomplex := Complex.hasSum_ofReal.mpr hreal
  rw [Complex.ofReal_one] at hcomplex
  refine hcomplex.congr_fun fun n => ?_
  rw [zeta_tail, Complex.ofReal_tsum]
  simp [f]
