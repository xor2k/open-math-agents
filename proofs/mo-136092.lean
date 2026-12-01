import OMAStatements.S_mo_136092
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff

open OMA.S_mo_136092 Filter
open scoped Topology Matrix

namespace OMA.Mo136092

private def form (a b c : ℤ) : BinaryForm := ⟨a, b, c⟩

private theorem eqv_of_matrix (Q R : BinaryForm) (a b c d : ℤ)
    (hdet : a * d - b * c = 1)
    (h : ∀ x y : ℤ, Q.value x y = R.value (a * x + b * y) (c * x + d * y)) :
    equivalentOver ℤ Q R := by
  refine ⟨⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hdet⟩, ?_⟩
  intro v
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h (v 0) (v 1)

private theorem eqv_trans {Q R S : BinaryForm}
    (hQR : equivalentOver ℤ Q R) (hRS : equivalentOver ℤ R S) :
    equivalentOver ℤ Q S := by
  obtain ⟨g, hg⟩ := hQR
  obtain ⟨h, hh⟩ := hRS
  refine ⟨h * g, fun v => ?_⟩
  rw [hg, hh, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

private theorem eqv_symm {Q R : BinaryForm} (hQR : equivalentOver ℤ Q R) :
    equivalentOver ℤ R Q := by
  obtain ⟨g, hg⟩ := hQR
  refine ⟨g⁻¹, fun v => ?_⟩
  have he := hg ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val.mulVec v)
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at he
  exact he.symm

private theorem shear (a b c k : ℤ) :
    equivalentOver ℤ (form a b c) (form a (b + 2 * a * k) (c + b * k + a * k ^ 2)) := by
  apply eqv_of_matrix _ _ 1 (-k) 0 1 (by ring)
  intro x y
  simp [form, BinaryForm.value]
  ring

private theorem swap (a b c : ℤ) :
    equivalentOver ℤ (form a b c) (form c (-b) a) := by
  apply eqv_of_matrix _ _ 0 (-1) 1 0 (by ring)
  intro x y
  simp [form, BinaryForm.value]
  ring

private theorem sq_ne_five : ∀ t : ℤ, t ^ 2 ≠ 5 := by
  intro t ht
  have hu : -2 ≤ t := by
    by_contra! h
    have : t ≤ -3 := by omega
    nlinarith
  have hv : t ≤ 2 := by
    by_contra! h
    have : 3 ≤ t := by omega
    nlinarith
  interval_cases t <;> norm_num at ht

-- Minimize the absolute leading coefficient and shear to make the middle
-- coefficient no larger in absolute value. Swapping the variables then forces a unit.
private theorem reduce_five (a b c : ℤ) (hd : b ^ 2 - 4 * a * c = 5) :
    equivalentOver ℤ (form a b c) (form (-1) (-1) 1) := by
  classical
  let A := (form a b c)
  let P (n : ℕ) := ∃ u v w : ℤ, u.natAbs = n ∧ v ^ 2 - 4 * u * w = 5 ∧
    equivalentOver ℤ A (form u v w)
  have he : ∃ n, P n := ⟨a.natAbs, a, b, c, rfl, hd,
    eqv_of_matrix _ _ 1 0 0 1 (by ring) (by simp [A])⟩
  obtain ⟨u, v, w, hu, hdisc, hrel⟩ := Nat.find_spec he
  have hmin (u' v' w' : ℤ) (hd' : v'^2 - 4 * u'*w' = 5)
      (hr' : equivalentOver ℤ A (form u' v' w')) : u.natAbs ≤ u'.natAbs :=
    hu ▸ Nat.find_min' he ⟨u', v', w', rfl, hd', hr'⟩
  have hnu : u ≠ 0 := by
    intro h
    exact sq_ne_five v (by simpa [h] using hdisc)
  let m : ℤ := u.natAbs
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Int.natAbs_pos.mpr hnu
  have hmu : m = u ∨ m = -u := by
    simpa [m, Int.natCast_natAbs] using (abs_choice u)
  have hshift (k : ℤ) (hb₁ : -m ≤ v + 2 * u * k) (hb₂ : v + 2 * u * k ≤ m) :
      u.natAbs ≤ 1 := by
    let V := v + 2 * u * k
    let W := w + v * k + u * k ^ 2
    have hD : V ^ 2 - 4 * u * W = 5 := by
      dsimp [V, W]
      linear_combination hdisc
    have hW := hmin W (-V) u (by linear_combination hD)
      (eqv_trans (eqv_trans hrel (shear u v w k)) (swap u V W))
    have hWa : m ≤ |W| := by
      rw [← Int.natCast_natAbs]
      dsimp [m]
      exact_mod_cast hW
    have hVa : |V| ≤ m := abs_le.mpr ⟨hb₁, hb₂⟩
    have hVs : V ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs V]
      exact pow_le_pow_left₀ (abs_nonneg _) hVa 2
    have hprod : 4 * m ^ 2 ≤ |4 * u * W| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4),
        ← Int.natCast_natAbs u]
      dsimp [m] at *
      nlinarith [mul_le_mul_of_nonneg_left hWa (show 0 ≤ (u.natAbs : ℤ) by positivity)]
    rw [show 4 * u * W = V ^ 2 - 5 by linarith] at hprod
    by_contra! h
    have hm₂ : 2 ≤ m := by
      dsimp [m]
      exact_mod_cast (show 2 ≤ u.natAbs by omega)
    rcases abs_choice (V ^ 2 - 5) with hsign | hsign <;> rw [hsign] at hprod <;> nlinarith
  let t := (v + m) / (2 * m)
  have ht : 0 ≤ (v + m) % (2 * m) := Int.emod_nonneg _ (by omega)
  have ht' : (v + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
  have hdiv := Int.emod_add_mul_ediv (v + m) (2 * m)
  have hbound : u.natAbs ≤ 1 := by
    rcases hmu with h | h
    · apply hshift (-t) <;> dsimp [t] <;> rw [← h] <;> nlinarith
    · have h' : u = -m := by linarith
      apply hshift t <;> dsimp [t] <;> rw [h'] <;> nlinarith
  have hunit : u = 1 ∨ u = -1 := by
    have h : m ≤ 1 := by
      dsimp [m]
      exact_mod_cast hbound
    rcases hmu with e | e <;> omega
  have hvodd : v % 2 = 1 := by
    have hh := congrArg (· % 4) hdisc
    simp [Int.sub_emod, Int.mul_emod, pow_two] at hh
    by_contra! hv
    have hz : v % 2 = 0 := by omega
    have hh' : v % 4 = 0 ∨ v % 4 = 2 := by omega
    rcases hh' with e | e <;> rw [e] at hh <;> norm_num at hh
  rcases hunit with rfl | rfl
  · let k := (1 - v) / 2
    have hb : v + 2 * 1 * k = 1 := by dsimp [k]; omega
    have hc : w + v * k + 1 * k ^ 2 = -1 := by
      have hd' : (v + 2 * 1 * k) ^ 2 - 4 * 1 * (w + v * k + 1 * k ^ 2) = 5 := by
        linear_combination hdisc
      rw [hb] at hd'
      linarith
    have hh := eqv_trans hrel (shear 1 v w k)
    rw [hb, hc] at hh
    exact eqv_trans hh (swap 1 1 (-1))
  · let k := (v + 1) / 2
    have hb : v + 2 * (-1) * k = -1 := by dsimp [k]; omega
    have hc : w + v * k + (-1) * k ^ 2 = 1 := by
      have hd' : (v + 2 * (-1) * k) ^ 2 - 4 * (-1) * (w + v * k + (-1) * k ^ 2) = 5 := by
        linear_combination hdisc
      rw [hb] at hd'
      linarith
    have hh := eqv_trans hrel (shear (-1) v w k)
    rwa [hb, hc] at hh

private theorem genus_five : oneClassPerGenus 5 := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ _ _ h₁ h₂ _ _
  exact eqv_trans (reduce_five a b c h₁) (eqv_symm (reduce_five d e f h₂))

private def counterexample : BinaryForm := form (-1) (-25) (-155)

private theorem counterexample_disc : counterexample.discriminant = 5 := by
  norm_num [counterexample, form, BinaryForm.discriminant]

private theorem represents_progression {p : ℕ} (hp : p.Prime) (hp1 : (p : ZMod 5) = 1) :
    ∃ x y : ℤ, counterexample.value x y = (p : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have := hp1
    contradiction
  have hp5 : p ≠ 5 := by
    intro h
    subst p
    have := hp1
    contradiction
  have h5 : (5 : ZMod p) ≠ 0 := by
    change ((5 : ℕ) : ZMod p) ≠ 0
    intro h
    have h := (ZMod.natCast_eq_zero_iff 5 p).mp h
    exact hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    have h := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have hleg : legendreSym p 5 = 1 := by
    change legendreSym p ((5 : ℕ) : ℤ) = 1
    rw [legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2]
    simp [legendreSym, hp1]
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p (a := 5) (by simpa using h5)).mp hleg
  let z : ZMod p := (r - 1) / 2
  have hz : z ^ 2 + z - 1 = 0 := by
    dsimp [z]
    field_simp [h2]
    linear_combination -hr
  let t : ℤ := z.val
  have ht : (t : ZMod p) = z := by
    simp [t]
  have hdiv : (p : ℤ) ∣ t ^ 2 + t - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ht] using hz
  obtain ⟨c, hc⟩ := hdiv
  have hD : (2 * t + 1) ^ 2 - 4 * (p : ℤ) * c = 5 := by linear_combination 4 * hc
  have he := eqv_trans (reduce_five p (2 * t + 1) c hD)
    (eqv_symm (reduce_five (-1) (-25) (-155) (by norm_num)))
  obtain ⟨g, hg⟩ := he
  let v : Fin 2 → ℤ := ![1, 0]
  exact ⟨(g.val.mulVec v) 0, (g.val.mulVec v) 1, by
    simpa [v, counterexample, form, BinaryForm.value] using (hg v).symm⟩


open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt

private noncomputable def density (N : ℕ) : ℝ :=
  (representedPrimes counterexample N).card / (Nat.primeCounting N : ℝ)

private theorem eventual_pi_log_upper :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) * Real.log n ≤ (3 * Real.log 2) * n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hncast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := hncast.eventually
    (Chebyshev.eventually_primeCounting_le hlog)
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [Nat.floor_natCast] at hn
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h := (le_div_iff₀ hlogn).mp hn
  rw [h4] at h
  linarith

private theorem residue_sum_bound (n : ℕ) :
    ∑ k ∈ Icc 1 n, residueClass (1 : ZMod 5) k ≤
      (representedPrimes counterexample n).card * Real.log n + (Chebyshev.psi n - Chebyshev.theta n) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) Nat.Prime]
  apply add_le_add
  · let S := (Icc 1 n).filter fun k : ℕ => k.Prime ∧ (k : ZMod 5) = 1
    have hs : S ⊆ representedPrimes counterexample n := by
      intro k hk
      simp only [S, mem_filter, mem_Icc] at hk
      simp only [representedPrimes, mem_filter, mem_range]
      exact ⟨by omega, hk.2.1, represents_progression hk.2.1 hk.2.2⟩
    have he : ∑ k ∈ (Icc 1 n).filter Nat.Prime, residueClass (1 : ZMod 5) k =
        ∑ k ∈ S, Real.log k := by
      rw [sum_filter, show S = (Icc 1 n).filter
        (fun k : ℕ => k.Prime ∧ (↑k : ZMod 5) = 1) from rfl, sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases hp : k.Prime <;> by_cases he : (k : ZMod 5) = 1 <;>
        simp [hp, he, residueClass, Set.indicator, vonMangoldt_apply_prime]
    rw [he]
    calc
      _ ≤ ∑ _k ∈ S, Real.log n := by
        apply sum_le_sum
        intro k hk
        simp only [S, mem_filter, mem_Icc] at hk
        exact Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hk.1.2)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs)
          (Real.log_natCast_nonneg n)
  · have hI : Icc (1 : ℕ) n = Ioc 0 n := by ext k; simp; omega
    rw [hI]
    exact sum_le_sum fun k _ => residueClass_le _ k

private theorem residue_average_zero (hd : Tendsto density atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, residueClass (1 : ZMod 5) k) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hsqrt : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlim : Tendsto (fun n : ℕ => (3 * Real.log 2) * density n + C * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (hd.const_mul (3 * Real.log 2)).add (hsqrt.const_mul C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => div_nonneg
      (sum_nonneg fun k _ => residueClass_nonneg _ k) (Nat.cast_nonneg n)
  · filter_upwards [eventual_pi_log_upper, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hπ : (Nat.primeCounting n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.primeCounting_eq_zero_iff.not.mpr (by omega : ¬ n ≤ 1))
    have hden : 0 ≤ density n := by unfold density; positivity
    have hcard : density n * (Nat.primeCounting n : ℝ) =
        (representedPrimes counterexample n).card := div_mul_cancel₀ _ hπ
    calc
      _ ≤ ((representedPrimes counterexample n).card * Real.log n + (Chebyshev.psi n - Chebyshev.theta n)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (residue_sum_bound n) hnpos.le
      _ ≤ (density n * ((3 * Real.log 2) * n) + C * Real.sqrt n) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hnpos.le
        rw [← hcard, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hn hden) (hC n)
      _ = _ := by
        rw [show density n * ((3 * Real.log 2) * (n : ℝ)) =
          ((3 * Real.log 2) * density n) * n by ring, add_div,
          mul_div_cancel_right₀ _ hnpos.ne', mul_div_assoc, Real.sqrt_div_self]

-- Zero relative density would give a zero mean for the von Mangoldt function
-- in the residue class 1 modulo 5, contradicting the residue of its Dirichlet series.
private theorem density_positive {d : ℝ} (hd : Tendsto density atTop (𝓝 d)) : 0 < d := by
  have hnonneg : 0 ≤ d := ge_of_tendsto' hd (fun n => by unfold density; positivity)
  by_contra! h
  have hzero : d = 0 := le_antisymm h hnonneg
  have habel := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
    (residueClass (1 : ZMod 5)) (residue_average_zero (hzero ▸ hd)) (residueClass_nonneg _)
  have haux : Tendsto (fun s : ℝ => LFunctionResidueClassAux (1 : ZMod 5) (s : ℂ))
      (𝓝[>] 1) (𝓝 (LFunctionResidueClassAux (1 : ZMod 5) 1)) := by
    apply ContinuousWithinAt.tendsto
    have hcont : ContinuousOn
        (fun s : ℝ => LFunctionResidueClassAux (1 : ZMod 5) (s : ℂ)) (Set.Ici 1) :=
      (continuousOn_LFunctionResidueClassAux _).comp Complex.continuous_ofReal.continuousOn
        (fun s hs => by simpa using hs)
    exact (hcont 1 (by simp)).mono Set.Ioi_subset_Ici_self
  have hfac : Tendsto (fun s : ℝ => ((s : ℂ) - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => (s : ℂ) - 1) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * LSeries (fun n => (residueClass (1 : ZMod 5) n : ℂ)) s)
      (𝓝[>] 1) (𝓝 ((Nat.totient 5 : ℂ)⁻¹)) := by
    have ht := (hfac.mul haux).add (tendsto_const_nhds (x := (Nat.totient 5 : ℂ)⁻¹))
    simp only [zero_mul, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
    have hsr : 1 < (s : ℂ).re := by simpa using hs
    have hsn : (s : ℂ) - 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re (sub_eq_zero.mp he)
      simp at this
      exact hs.ne' this
    rw [eqOn_LFunctionResidueClassAux (isUnit_one : IsUnit (1 : ZMod 5)) hsr,
      mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hsn, sub_add_cancel]
  have hbad := tendsto_nhds_unique habel hlim
  norm_num [show Nat.totient 5 = 4 by decide] at hbad


private theorem eventual_pi_log_lower :
    ∀ᶠ n : ℕ in atTop,
      Real.log 2 * n / 2 ≤ (Nat.primeCounting n : ℝ) * Real.log n := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hncast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := hncast.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity))
  filter_upwards [hh, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
  change ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 4) * ‖(n : ℝ)‖ at hn
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
  have he : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    calc
      _ ≤ Real.log ((n : ℝ) ^ 2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr hn₂') (Nat.cast_nonneg (α := ℝ) n)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hl := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge n)
  linarith

private theorem eventual_pi_dilation :
    ∀ᶠ n : ℕ in atTop, 2 * Nat.primeCounting n ≤ Nat.primeCounting (64 * n) := by
  have h64 : Tendsto (fun n : ℕ => 64 * n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards [eventual_pi_log_upper, h64.eventually eventual_pi_log_lower,
    eventually_ge_atTop (64 : ℕ)] with n hu hl hn
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have he : Real.log ((64 * n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    push_cast
    calc
      _ ≤ Real.log ((n : ℝ) ^ 2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg (α := ℝ) n)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have he' := mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (64 * n)))
  have hp : 0 ≤ Real.log 2 * (n : ℝ) := by positivity
  push_cast at hl he'
  have hle : (2 * (Nat.primeCounting n : ℝ)) * Real.log n ≤
      (Nat.primeCounting (64 * n) : ℝ) * Real.log n := by
    linarith only [hu, hl, he', hp]
  exact_mod_cast (le_of_mul_le_mul_right hle hlog)

private def positiveCutoff (B : ℕ) : ℕ := 2 * B ^ 2

private theorem cutoff_tendsto : Tendsto positiveCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  have hs : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => nlinarith
  unfold positiveCutoff
  omega

-- Completing the square bounds every positive value in the box by 5B² / 4.
private theorem box_prime_bound (B : ℕ) :
    (boxPrimes counterexample B).card ≤ (representedPrimes counterexample (positiveCutoff B)).card := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨hpimage, hprime⟩ := mem_filter.mp hp
  obtain ⟨⟨x, y⟩, hxy, hpval⟩ := mem_image.mp hpimage
  have hy : -(B : ℤ) ≤ y ∧ y ≤ B := by
    simpa [box] using (mem_product.mp hxy).2
  have hnonneg : 0 ≤ counterexample.value x y := by
    by_contra! h
    have hz : (counterexample.value x y).toNat = 0 := Int.toNat_eq_zero.mpr h.le
    exact hprime.ne_zero (hpval ▸ hz)
  have hpval' : counterexample.value x y = (p : ℤ) := by
    rw [← hpval, Int.toNat_of_nonneg hnonneg]
  have hysq : y ^ 2 ≤ (B : ℤ) ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 2
  have hq : 4 * counterexample.value x y = 5 * y ^ 2 - (2 * x + 25 * y) ^ 2 := by
    simp [counterexample, form, BinaryForm.value]
    ring
  have hbound : (p : ℤ) ≤ (positiveCutoff B : ℤ) := by
    simp only [positiveCutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linarith [sq_nonneg (2 * x + 25 * y), sq_nonneg (B : ℤ)]
  have hb : p ≤ positiveCutoff B := by exact_mod_cast hbound
  simpa [representedPrimes, hprime] using
    (show p < positiveCutoff B + 1 ∧ ∃ x y : ℤ, counterexample.value x y = (p : ℤ) from
      ⟨by omega, x, y, hpval'⟩)

-- The value at (0, B) already has absolute value 155B².
private theorem box_magnitude_bound (B : ℕ) :
    64 * positiveCutoff B ≤ boxMagnitude counterexample B := by
  have hp : ((0 : ℤ), (B : ℤ)) ∈ box B := by
    simp [box]
  have h := le_sup (f := fun xy : ℤ × ℤ => (counterexample.value xy.1 xy.2).natAbs) hp
  have hval : counterexample.value (0 : ℤ) (B : ℤ) = (-155) * (B : ℤ) ^ 2 := by
    simp [counterexample, form, BinaryForm.value]
  simp only [hval, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  change 155 * B ^ 2 ≤ boxMagnitude counterexample B at h
  apply le_trans _ h
  rw [positiveCutoff, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem eventual_box_bound :
    ∀ᶠ B : ℕ in atTop,
      (boxPrimes counterexample B).card / (Nat.primeCounting (boxMagnitude counterexample B) : ℝ) ≤
        density (positiveCutoff B) / 2 := by
  have h₂ : ∀ᶠ B : ℕ in atTop, 2 ≤ positiveCutoff B :=
    cutoff_tendsto.eventually (eventually_ge_atTop 2)
  filter_upwards [cutoff_tendsto.eventually eventual_pi_dilation, h₂] with B hπ hB
  have hπ' : (2 : ℝ) * Nat.primeCounting (positiveCutoff B) ≤
      Nat.primeCounting (boxMagnitude counterexample B) := by
    exact_mod_cast hπ.trans (Nat.monotone_primeCounting (box_magnitude_bound B))
  have hsmall : 0 < (Nat.primeCounting (positiveCutoff B) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.primeCounting_eq_zero_iff.not.mpr (by omega))
  have hlarge := (mul_pos (by norm_num : (0 : ℝ) < 2) hsmall).trans_le hπ'
  calc
    _ ≤ (representedPrimes counterexample (positiveCutoff B)).card / (Nat.primeCounting (boxMagnitude counterexample B) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast box_prime_bound B) hlarge.le
    _ ≤ (representedPrimes counterexample (positiveCutoff B)).card / ((2 : ℝ) * Nat.primeCounting (positiveCutoff B)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) hsmall) hπ'
    _ = _ := by rw [density, div_div, mul_comm 2]

end OMA.Mo136092

open OMA.Mo136092 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136092.main) := by
  intro h
  have hdpos : 0 < counterexample.discriminant := by rw [counterexample_disc]; decide
  have hdsq : ¬ IsSquare counterexample.discriminant := by
    rw [counterexample_disc]
    rintro ⟨z, hz⟩
    exact sq_ne_five z (by simpa [pow_two] using hz.symm)
  have hprim : counterexample.primitive := by
    norm_num [counterexample, form, BinaryForm.primitive]
  obtain ⟨d, hbox, hd⟩ := h counterexample hprim hdpos hdsq
    (counterexample_disc.symm ▸ genus_five)
  change Tendsto density atTop (𝓝 d) at hd
  have hle : d ≤ d / 2 :=
    le_of_tendsto_of_tendsto hbox ((hd.comp cutoff_tendsto).div_const 2) eventual_box_bound
  linarith [density_positive hd]
