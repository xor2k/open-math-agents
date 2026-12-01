import OMAStatements.S_mo_390702
import Mathlib

namespace OMA.S_mo_390702

open Filter Set MeasureTheory
open scoped BigOperators Topology

/-- the enumeration with f (2k) = 1/(k+1) -/
theorem exists_f : ∃ f : ℕ ≃ {q : ℚ // 0 < q}, ∀ k : ℕ, (f (2 * k)).val = 1 / ((k : ℚ) + 1) := by
  let g : ℕ → {q : ℚ // 0 < q} := fun k => ⟨1 / ((k : ℚ) + 1), by positivity⟩
  have hg : Function.Injective g := by
    intro a b h
    have h' : (1 : ℚ) / ((a : ℚ) + 1) = 1 / ((b : ℚ) + 1) := congrArg Subtype.val h
    have : ((a : ℚ) + 1) = (b : ℚ) + 1 := by
      field_simp at h'; linarith
    exact_mod_cast (by linarith : (a : ℚ) = b)
  let A : Set {q : ℚ // 0 < q} := Set.range g
  let eA : ℕ ≃ A := Equiv.ofInjective g hg
  have hinf : Infinite (↥Aᶜ) := by
    refine Infinite.of_injective (fun n : ℕ => (⟨⟨(n : ℚ) + 2, by positivity⟩, ?_⟩ : ↥Aᶜ)) ?_
    · rintro ⟨k, hk⟩
      have h1 : (1 : ℚ) / ((k : ℚ) + 1) = (n : ℚ) + 2 := congrArg Subtype.val hk
      have h2 : (1 : ℚ) / ((k : ℚ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro a b h
      have : ((a : ℚ) + 2) = (b : ℚ) + 2 := congrArg (fun x : ↥Aᶜ => x.1.1) h
      exact_mod_cast (by linarith : (a : ℚ) = b)
  classical
  obtain ⟨dB⟩ := nonempty_denumerable (↥Aᶜ)
  let eB : ℕ ≃ ↥Aᶜ := (Denumerable.eqv (↥Aᶜ)).symm
  refine ⟨(Equiv.natSumNatEquivNat.symm.trans (Equiv.sumCongr eA eB)).trans (Equiv.Set.sumCompl A), ?_⟩
  intro k
  simp [A, g]
  show (g k).val = _
  simp [g]


noncomputable def cc : ℕ → ℂ := fun n => if n % 2 = 0 then (-1 : ℂ) ^ (n / 2) / (((n / 2 : ℕ) : ℂ) + 1) else 0

noncomputable def aa (z : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k / ((k : ℂ) + 1) * z ^ (((1 / ((k : ℚ) + 1) : ℚ)) : ℂ)

theorem partial_sum (f : ℕ ≃ {q : ℚ // 0 < q}) (hf : ∀ k : ℕ, (f (2 * k)).val = 1 / ((k : ℚ) + 1))
    (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, term f cc z n = ∑ k ∈ Finset.range ((N + 1) / 2), aa z k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ]
      congr 1
      simp [term, cc, aa, hf k]
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2]
      simp [term, cc]

theorem converges (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ∃ s : ℂ, Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, aa z k) atTop (𝓝 s) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  -- alternating harmonic part
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
    (f := fun k : ℕ => 1 / ((k : ℝ) + 1))
    (fun a b hab => by
      simp only
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hab 1)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl' : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (-1 : ℂ) ^ k / ((k : ℂ) + 1)) atTop (𝓝 (l : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto l).comp hl
    refine this.congr (fun K => ?_)
    simp [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [div_eq_mul_inv]
  -- absolutely convergent remainder
  have hd : Summable (fun k : ℕ => (-1 : ℂ) ^ k / ((k : ℂ) + 1) * (z ^ (((1 / ((k : ℚ) + 1) : ℚ)) : ℂ) - 1)) := by
    set R := ‖Complex.log z‖ with hR
    have hsq : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))
    refine Summable.of_norm_bounded (hsq.mul_left (R * Real.exp R)) (fun k => ?_)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hw : ((((1 / ((k : ℚ) + 1) : ℚ)) : ℂ)) = 1 / ((k : ℂ) + 1) := by push_cast; ring
    rw [hw, Complex.cpow_def_of_ne_zero hz0]
    have hu : ‖Complex.log z * (1 / ((k : ℂ) + 1))‖ = R / ((k : ℝ) + 1) := by
      rw [norm_mul, norm_div, norm_one]
      have : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      rw [this]; ring
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.log z * (1 / ((k : ℂ) + 1))) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one] at h1
    have hRk : R / ((k : ℝ) + 1) ≤ R := div_le_self (norm_nonneg _) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have h2 : ‖Complex.exp (Complex.log z * (1 / ((k : ℂ) + 1))) - 1‖ ≤ R / ((k : ℝ) + 1) * Real.exp R := by
      calc _ ≤ _ := h1
        _ ≤ _ := by rw [hu]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hRk) (by positivity)
    have h3 : ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ = 1 / ((k : ℝ) + 1) := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      have : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      rw [this]
    rw [norm_mul, h3]
    calc 1 / ((k : ℝ) + 1) * ‖Complex.exp (Complex.log z * (1 / ((k : ℂ) + 1))) - 1‖
        ≤ 1 / ((k : ℝ) + 1) * (R / ((k : ℝ) + 1) * Real.exp R) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = R * Real.exp R * (1 / (((k + 1 : ℕ) : ℝ)) ^ 2) := by push_cast; field_simp
  obtain ⟨d, hd'⟩ := hd
  refine ⟨l + d, ?_⟩
  have := hl'.add hd'.tendsto_sum_nat
  refine this.congr (fun K => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [aa]; ring


theorem conv_tendsto (f : ℕ ≃ {q : ℚ // 0 < q}) (hf : ∀ k : ℕ, (f (2 * k)).val = 1 / ((k : ℚ) + 1))
    (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ∃ s : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term f cc z n) atTop (𝓝 s) := by
  obtain ⟨s, hs⟩ := converges z hz
  refine ⟨s, ?_⟩
  have h2 : Tendsto (fun N : ℕ => (N + 1) / 2) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)
  have := hs.comp h2
  refine this.congr (fun N => ?_)
  simp only [Function.comp]
  rw [partial_sum f hf z N]

theorem norm_term_one (f : ℕ ≃ {q : ℚ // 0 < q}) (hf : ∀ k : ℕ, (f (2 * k)).val = 1 / ((k : ℚ) + 1))
    (k : ℕ) : ‖term f cc 1 (2 * k)‖ = 1 / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [term, cc, Complex.one_cpow, mul_one, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  rw [if_pos h1, h2, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  have : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  rw [this]

theorem disproof_aux : ¬ (∀ (f : ℕ ≃ {q : ℚ // 0 < q}) (c : ℕ → ℂ),
      (convSet f c).Nontrivial →
        ((∀ z ∈ convSet f c, (¬ Summable (fun n : ℕ => ‖term f c z n‖)) →
            z ∈ frontier (convSet f c)) ∧
          volume (frontier (convSet f c)) = 0)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_f
  have hconv : convSet f cc = Complex.slitPlane := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz, conv_tendsto f hf z hz⟩
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have h2 : (2 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hnt : (convSet f cc).Nontrivial := by
    rw [hconv]; exact ⟨1, h1, 2, h2, by norm_num⟩
  have hA := (h f cc hnt).1 1 (by rw [hconv]; exact h1) (by
    intro hs
    have := hs.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
    have h3 : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ))) := by
      refine this.congr (fun k => ?_)
      simp only [Function.comp]
      rw [norm_term_one f hf k]; push_cast; rfl
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3))
  rw [hconv, Complex.isOpen_slitPlane.frontier_eq] at hA
  exact hA.2 h1

end OMA.S_mo_390702

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390702.main) :=
  OMA.S_mo_390702.disproof_aux
