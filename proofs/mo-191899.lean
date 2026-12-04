import OMAStatements.S_mo_191899

open OMA.S_mo_191899
open Filter

lemma oma191899_harmonic_cast (n : ℕ) : H n = (harmonic n : ℝ) := by
  unfold H harmonic
  push_cast
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk' := (Finset.mem_Icc.mp hk).1
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel hk', Nat.cast_one, one_div]

lemma oma191899_tendsto :
    Tendsto (fun n : ℕ => H n - Real.log (n : ℝ)) atTop
      (nhds Real.eulerMascheroniConstant) := by
  simpa only [oma191899_harmonic_cast] using Real.tendsto_harmonic_sub_log

lemma oma191899_gamma_eq : eulerGamma = Real.eulerMascheroniConstant :=
  oma191899_tendsto.limUnder_eq

lemma oma191899_gamma_nonneg : 0 ≤ eulerGamma := by
  rw [oma191899_gamma_eq]
  have h := Real.one_half_lt_eulerMascheroniConstant
  linarith

lemma oma191899_log_diff (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx' : 0 < x + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
  rw [Real.log_div hx.ne' hx'.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by
    field_simp
    ring
  linarith only [h, he]

lemma oma191899_sub_log_step (n : ℕ) (hn : 0 < n) :
    H (n + 1) - Real.log ((n + 1 : ℕ) : ℝ) ≤ H n - Real.log (n : ℝ) := by
  have h := oma191899_log_diff (n : ℝ) (by exact_mod_cast hn)
  rw [oma191899_harmonic_cast, oma191899_harmonic_cast, harmonic_succ]
  push_cast
  rw [one_div] at h
  linarith only [h]

lemma oma191899_gamma_bound (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) + eulerGamma ≤ H n := by
  have h : Real.eulerMascheroniConstant ≤ H n - Real.log (n : ℝ) := by
    apply le_of_tendsto oma191899_tendsto
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
        exact (oma191899_sub_log_step m (hn.trans_le hm)).trans ih
  rw [oma191899_gamma_eq]
  linarith only [h]

lemma oma191899_log_domain (n : ℕ) (h : 1 < Real.log (Real.log (n : ℝ))) :
    0 < n ∧ 1 < Real.log (n : ℝ) := by
  have hn : 0 < n := by
    by_contra! hz
    have he : n = 0 := by omega
    subst n
    norm_num at h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨hn, (Real.log_pos_iff (Real.log_nonneg hn')).mp (by linarith)⟩

theorem OMA.solution : type_of% @OMA.S_mo_191899.main := by
  constructor
  · intro n hn hw
    obtain ⟨hn', hlogn⟩ := oma191899_log_domain n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hH := oma191899_gamma_bound n hn'
    have ha : 1 < Real.log (n : ℝ) + eulerGamma := by
      linarith [oma191899_gamma_nonneg]
    have hlog := Real.log_pos ha
    have hl := Real.log_le_log (by linarith only [ha]) hH
    have he : Real.exp eulerGamma * (n : ℝ) ≤ Real.exp (H n) := by
      calc
        _ = Real.exp (Real.log (n : ℝ) + eulerGamma) := by
          rw [Real.exp_add, Real.exp_log hnR, mul_comm]
        _ ≤ _ := Real.exp_le_exp.mpr hH
    have hm := mul_le_mul he hl hlog.le (Real.exp_pos _).le
    have hden := mul_pos hnR hlog
    unfold weakened at hw
    have hw' := (div_lt_iff₀ hden).mp hw
    rw [add_mul, div_mul_cancel₀ _ hden.ne'] at hw'
    unfold lagarias
    calc
      sigma n < Real.exp eulerGamma * ((n : ℝ) *
          Real.log (Real.log (n : ℝ) + eulerGamma)) +
          (Real.log (n : ℝ) + eulerGamma) := hw'
      _ = (Real.log (n : ℝ) + eulerGamma) + (Real.exp eulerGamma * (n : ℝ)) *
          Real.log (Real.log (n : ℝ) + eulerGamma) := by ring
      _ ≤ H n + Real.exp (H n) * Real.log (H n) := add_le_add hH hm
  · intro n hn hr
    obtain ⟨hn', hlogn⟩ := oma191899_log_domain n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have harg := le_add_of_nonneg_right (a := Real.log (n : ℝ)) oma191899_gamma_nonneg
    have ha : 1 < Real.log (n : ℝ) + eulerGamma := hlogn.trans_le harg
    have hlog := Real.log_pos ha
    have hnlog : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hn]
    have hle := Real.log_le_log (by linarith only [hlogn]) harg
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hnR.le)
      (Real.exp_pos eulerGamma).le
    unfold robin at hr
    have hr' := (div_lt_iff₀ (mul_pos hnR hnlog)).mp hr
    have hden := mul_pos hnR hlog
    unfold weakened
    apply (div_lt_iff₀ hden).mpr
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    linarith only [hr', hm, ha]
