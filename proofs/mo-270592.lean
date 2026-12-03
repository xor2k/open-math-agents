import OMAStatements.S_mo_270592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  let LA : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 A
  let RA : 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸).flip A
  have hcomm : Commute LA RA := by
    ext x
    simp [LA, RA, mul_assoc]
  have hLA_pow : ∀ (n : ℕ) (x : 𝔸), (LA ^ n) x = A ^ n * x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change LA ((LA ^ n) x) = A ^ (n + 1) * x
      rw [ih]
      simp [LA, ContinuousLinearMap.mul_apply', ← mul_assoc, ← pow_succ']
  have hRA_pow : ∀ (n : ℕ) (x : 𝔸), (RA ^ n) x = x * A ^ n := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change RA ((RA ^ n) x) = x * A ^ (n + 1)
      rw [ih]
      simp [RA, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_assoc, ← pow_succ]
  have hT_pow : ∀ (n : ℕ) (x : 𝔸), ((RA + LA) ^ n) x = (fun X => X * A + A * X)^[n] x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Function.iterate_succ', Function.comp_apply]
      change (RA + LA) (((RA + LA) ^ n) x) = _
      rw [ih]
      simp [LA, RA, ContinuousLinearMap.mul_apply']
  have hexp_LA : ∀ x : 𝔸, (NormedSpace.exp LA) x = NormedSpace.exp A * x := by
    intro x
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (LA ^ n) x) ((NormedSpace.exp LA) x) := by
      have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) LA).map
        (ContinuousLinearMap.apply ℝ 𝔸 x) (ContinuousLinearMap.apply ℝ 𝔸 x).continuous
      simpa [Function.comp_def] using h0
    have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (A ^ n * x)) (NormedSpace.exp A * x) := by
      have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map
        ((ContinuousLinearMap.mul ℝ 𝔸).flip x) ((ContinuousLinearMap.mul ℝ 𝔸).flip x).continuous
      simpa [Function.comp_def, smul_mul_assoc] using h0
    simp_rw [hLA_pow] at h1
    exact h1.unique h2
  have hexp_RA : ∀ x : 𝔸, (NormedSpace.exp RA) x = x * NormedSpace.exp A := by
    intro x
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (RA ^ n) x) ((NormedSpace.exp RA) x) := by
      have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) RA).map
        (ContinuousLinearMap.apply ℝ 𝔸 x) (ContinuousLinearMap.apply ℝ 𝔸 x).continuous
      simpa [Function.comp_def] using h0
    have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (x * A ^ n)) (x * NormedSpace.exp A) := by
      have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map
        (ContinuousLinearMap.mul ℝ 𝔸 x) (ContinuousLinearMap.mul ℝ 𝔸 x).continuous
      simpa [Function.comp_def, mul_smul_comm] using h0
    simp_rw [hRA_pow] at h1
    exact h1.unique h2
  have hmain : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((RA + LA) ^ n) B)
      ((NormedSpace.exp (RA + LA)) B) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (RA + LA)).map
      (ContinuousLinearMap.apply ℝ 𝔸 B) (ContinuousLinearMap.apply ℝ 𝔸 B).continuous
    simpa [Function.comp_def] using h0
  rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm.symm
    ((NormedSpace.expSeries_radius_eq_top ℝ (𝔸 →L[ℝ] 𝔸)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (𝔸 →L[ℝ] 𝔸)).symm ▸ edist_lt_top _ _)] at hmain
  have hrhs : (NormedSpace.exp RA * NormedSpace.exp LA) B =
      NormedSpace.exp A * B * NormedSpace.exp A := by
    change (NormedSpace.exp RA) ((NormedSpace.exp LA) B) = _
    rw [hexp_RA, hexp_LA]
  rw [hrhs] at hmain
  simpa [hT_pow] using hmain
