import OMAStatements.S_mo_343522

open OMA.S_mo_343522 Filter Topology

theorem zpow_eq_inv_pow (p : ℕ) (n : ℕ) : (p : ℝ) ^ (-(n : ℤ)) = ((p : ℝ)⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem part_limit (p : ℕ) [hp : Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (d : ℕ) (x : Fin d → L) :
    (∀ n : ℕ, InRatDisc p n x) ↔ ∃ a : Fin d → ℤ_[p], ∀ i, x i = algebraMap ℚ_[p] L (a i) := by
  constructor
  · intro h
    choose A hA using h
    obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (A n))
    refine ⟨a, fun i => ?_⟩
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hp0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hg : Tendsto (fun k => ((p : ℝ)⁻¹) ^ (φ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).comp hφ.tendsto_atTop
    have h1 : Tendsto (fun k => algebraMap ℚ_[p] L (A (φ k) i)) atTop (𝓝 (x i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hg
      rw [norm_sub_rev, ← zpow_eq_inv_pow]
      exact hA (φ k) i
    have hci : Tendsto (fun k => A (φ k) i) atTop (𝓝 (a i)) :=
      ((continuous_apply i).tendsto a).comp hlim
    have hcont : Continuous (fun z : ℤ_[p] => algebraMap ℚ_[p] L (z : ℚ_[p])) :=
      (continuous_algebraMap ℚ_[p] L).comp continuous_subtype_val
    have h2 : Tendsto (fun k => algebraMap ℚ_[p] L (A (φ k) i)) atTop (𝓝 (algebraMap ℚ_[p] L (a i))) :=
      (hcont.tendsto (a i)).comp hci
    exact tendsto_nhds_unique h1 h2
  · rintro ⟨a, ha⟩ n
    refine ⟨a, fun i => ?_⟩
    rw [ha i, sub_self, norm_zero]
    positivity

theorem part_nested (p : ℕ) [hp : Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    (d : ℕ) (n : ℕ) (x : Fin d → L) : InRatDisc p (n + 1) x → InRatDisc p n x := by
  rintro ⟨a, ha⟩
  refine ⟨a, fun i => (ha i).trans ?_⟩
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  exact zpow_le_zpow_right₀ h1 (by push_cast; omega)

theorem part_congr (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : ℤ_[p]) :
    ‖a - b‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero]

theorem part_card (p : ℕ) (d n : ℕ) : Nat.card (Fin d → ZMod (p ^ n)) = p ^ (d * n) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_343522.main := by
  intro p _ L _ _ d
  exact ⟨part_limit p L d, part_nested p L d, part_congr p, part_card p d⟩
