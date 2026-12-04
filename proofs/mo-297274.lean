import OMAStatements.S_mo_297274

open OMA.S_mo_297274
open Filter Topology Real

private lemma spectrum_error (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 2 * log (2 * cosh (x / 2) + 2) - x ∧
      2 * log (2 * cosh (x / 2) + 2) - x ≤ 6 := by
  have hp : 0 < exp (x / 2) := exp_pos _
  have h₁ : 1 ≤ exp (x / 2) := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have h₂ : exp (-(x / 2)) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hlow : exp (x / 2) ≤ 2 * cosh (x / 2) + 2 := by
    rw [Real.cosh_eq]
    linarith [exp_pos (-(x / 2))]
  have hhigh : 2 * cosh (x / 2) + 2 ≤ exp (x / 2 + 3) := by
    rw [Real.cosh_eq, Real.exp_add]
    have h₃ : 4 ≤ exp (3 : ℝ) := by
      linarith [Real.add_one_le_exp (3 : ℝ)]
    calc
      _ ≤ exp (x / 2) * 4 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hp.le
  have hlo := Real.log_le_log hp hlow
  have hhi := Real.log_le_log (lt_of_lt_of_le hp hlow) hhigh
  rw [log_exp] at hlo hhi
  constructor <;> linarith

private lemma spectrum_scale {A I : Type*} {p : Filter A}
    {L Q : A → I → ℝ} {F : Finset I} {r : A → ℝ} {v : I → ℝ}
    (hF : Tendsto (fun s => ∑ i ∈ F, L s i) p atTop)
    (hr : ∀ s, 0 < r s) (hle : ∀ s i, L s i ≤ Q s i)
    (h : ∀ i, Tendsto (fun s => Q s i / r s) p (𝓝 (v i))) :
    Tendsto r p atTop := by
  have hsum : Tendsto (fun s => ∑ i ∈ F, Q s i / r s) p
      (𝓝 (∑ i ∈ F, v i)) :=
    tendsto_finsetSum F (fun i _ => h i)
  let C := max ((∑ i ∈ F, v i) + 1) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC' : (∑ i ∈ F, v i) < C := by
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbound : ∀ᶠ s in p, (∑ i ∈ F, Q s i / r s) < C :=
    hsum.eventually (Iio_mem_nhds hC')
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [tendsto_atTop.1 hF (C * b), hbound] with s hs hqs
  have h₁ : (∑ i ∈ F, L s i) ≤ ∑ i ∈ F, Q s i :=
    Finset.sum_le_sum (fun i _ => hle s i)
  have h₂ : (∑ i ∈ F, Q s i) ≤ C * r s := by
    apply (div_le_iff₀ (hr s)).mp
    rw [Finset.sum_div]
    exact hqs.le
  exact (mul_le_mul_iff_right₀ hC).mp (hs.trans (h₁.trans h₂))

theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL hT hF r hr v hv
  let Q : A → I → ℝ := fun s i => 2 * log (|T s i| + 2)
  change (∀ i, Tendsto (fun s => L s i / r s) p (𝓝 (v i))) ↔
    (∀ i, Tendsto (fun s => Q s i / r s) p (𝓝 (v i)))
  have hb (s : A) (i : I) : 0 ≤ Q s i - L s i ∧ Q s i - L s i ≤ 6 := by
    simpa only [Q, hT s i] using spectrum_error (L s i) (hL s i)
  have he (ht : Tendsto r p atTop) (i : I) :
      Tendsto (fun s => (Q s i - L s i) / r s) p (𝓝 0) := by
    have hu : Tendsto (fun s => 6 / r s) p (𝓝 0) := by
      have hinv : Tendsto (fun s => (r s)⁻¹) p (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ht
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (6 : ℝ)
    exact squeeze_zero
      (fun s => div_nonneg (hb s i).1 (hr s).le)
      (fun s => div_le_div_of_nonneg_right (hb s i).2 (hr s).le) hu
  constructor
  · intro h i
    have ht := spectrum_scale hF hr (fun s i => le_rfl (a := L s i)) h
    have ha := (h i).add (he ht i)
    simp only [add_zero] at ha
    convert ha using 1
    funext s
    rw [← add_div]
    ring
  · intro h i
    have ht := spectrum_scale hF hr (fun s i => sub_nonneg.mp (hb s i).1) h
    have ha := (h i).sub (he ht i)
    simp only [sub_zero] at ha
    convert ha using 1
    funext s
    rw [← sub_div]
    ring
