import OMAStatements.S_mo_79605

open Filter
open scoped Topology
open OMA.S_mo_79605

private noncomputable def taylorCoeff (f : ℂ → ℂ) (ρ : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f ρ / n.factorial

private lemma taylorCoeff_mul {f g : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hg : AnalyticAt ℂ g ρ) (n : ℕ) :
    taylorCoeff (fun z ↦ f z * g z) ρ n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeff f ρ k * taylorCoeff g ρ (n - k) := by
  simp only [taylorCoeff]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℂ hkn]
  have hfac (j : ℕ) : (j.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hfac]

private lemma taylorCoeff_monomial (ρ : ℂ) (n m : ℕ) :
    taylorCoeff (fun z : ℂ ↦ (z - ρ) ^ m) ρ n = if n = m then 1 else 0 := by
  rw [taylorCoeff, iteratedDeriv_comp_sub_const n (fun z : ℂ ↦ z ^ m) ρ]
  simp only [sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst n
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  · simp

private lemma zeta_order_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro h
  have hzero := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (by simpa using hρ) (analyticOrderAt_eq_top.mp h)
  have hz : riemannZeta 0 = 0 := hzero (x := 0) (by simp)
  rw [riemannZeta_zero] at hz
  norm_num at hz

theorem OMA.solution : type_of% @OMA.S_mo_79605.main := by
  intro ρ hzero
  have hρ : ρ ≠ 1 := fun h ↦ riemannZeta_one_ne_zero (h ▸ hzero)
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ)
  let m := analyticOrderNatAt riemannZeta ρ
  have hm : analyticOrderAt riemannZeta ρ = m :=
    (Nat.cast_analyticOrderNatAt (zeta_order_ne_top hρ)).symm
  have hmpos : 0 < m := by
    by_contra! h
    have hmzero : m = 0 := Nat.eq_zero_of_le_zero h
    exact (ha.analyticOrderAt_ne_zero.mpr hzero) (by simp [hm, hmzero])
  obtain ⟨g, hg, hg₀, hfactor⟩ := ha.analyticOrderAt_eq_natCast.mp hm
  let u : ℂ → ℂ := fun z ↦ (g z)⁻¹
  have hu : AnalyticAt ℂ u ρ := hg.fun_inv hg₀
  let c : ℕ → ℂ := taylorCoeff u ρ
  have hg_ne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg₀
  have hprod : (fun z ↦ riemannZeta z * u z) =ᶠ[𝓝 ρ] (fun z ↦ (z - ρ) ^ m) := by
    filter_upwards [hfactor, hg_ne] with z hz hgz
    simp [u, hz, smul_eq_mul, hgz]
  have hconv (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), zetaCoeff ρ k * c (n - k)) =
        if n = m then 1 else 0 := by
    change (∑ k ∈ Finset.range (n + 1), taylorCoeff riemannZeta ρ k *
      taylorCoeff u ρ (n - k)) = _
    rw [← taylorCoeff_mul ha hu, taylorCoeff, hprod.iteratedDeriv_eq n]
    exact taylorCoeff_monomial ρ n m
  have hlead : c 0 = (zetaCoeff ρ m)⁻¹ := by
    have hvanish (k : ℕ) (hk : k < m) : zetaCoeff ρ k = 0 := by
      have hle : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := hm.ge
      simp [zetaCoeff, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp hle k hk]
    have h := hconv m
    rw [if_pos rfl, Finset.sum_eq_single m, Nat.sub_self] at h
    · have hz : zetaCoeff ρ m ≠ 0 := by
        intro heq
        simp [heq] at h
      rw [← one_div]
      exact (eq_div_iff hz).mpr (by simpa only [mul_comm] using h)
    · intro k hk hkm
      rw [hvanish k (by have := Finset.mem_range.mp hk; omega), zero_mul]
    · simp
  refine ⟨m, c, hmpos, hm, ?_, hlead, hconv⟩
  have hseries : ∀ᶠ z in 𝓝 ρ, HasSum (fun j : ℕ ↦ c j * (z - ρ) ^ j) (u z) := by
    simpa only [c, taylorCoeff, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      using hu.hasFPowerSeriesAt.eventually_hasSum_sub
  unfold IsLaurentExpansion
  filter_upwards [hseries.filter_mono nhdsWithin_le_nhds,
    hfactor.filter_mono nhdsWithin_le_nhds] with z hz hzf
  rw [hzf, smul_eq_mul, mul_inv]
  simpa only [div_eq_mul_inv, u, mul_comm] using hz.div_const ((z - ρ) ^ m)
