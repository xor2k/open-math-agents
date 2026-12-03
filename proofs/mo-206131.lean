import OMAStatements.S_mo_206131

open OMA.S_mo_206131
open scoped ContDiff Matrix.Norms.Frobenius

/- In dimension four, constant sectional curvature `-k²` gives the candle function
`(sinh (k (t - r)) / k)³`. At length `4` the mixed candle expression has
derivative `63 exp (-12) - 39 exp (-4) < 0` with respect to `k` at `k = 1`. -/

namespace OMA

private noncomputable def constantCurvature (k : ℝ) : ℝ → NormalMatrix 3 :=
  fun _ => k ^ 2 • 1

private noncomputable def constantJacobi (k r t : ℝ) : NormalMatrix 3 :=
  (Real.sinh (k * (t - r)) / k) • 1

private theorem constantCurvature_bound {k : ℝ} (hk : 1 ≤ k) (L : ℝ) :
    CurvatureBound (constantCurvature k) L := by
  intro t _
  constructor
  · simp [constantCurvature, Matrix.transpose_smul]
  · intro v
    simp only [constantCurvature, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_le_sum
    intro i _
    have hk2 : 1 ≤ k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
    calc
      v i ^ 2 ≤ k ^ 2 * v i ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hk2
      _ = v i * (k ^ 2 * v i) := by ring

private theorem constantJacobi_family {k : ℝ} (hk : k ≠ 0) (L : ℝ) :
    IsJacobiFamily (constantCurvature k) (constantJacobi k) L := by
  have h₁ (r t : ℝ) : deriv (constantJacobi k r) t =
      Real.cosh (k * (t - r)) • (1 : NormalMatrix 3) := by
    have h := ((((hasDerivAt_id t).sub_const r).const_mul k).sinh.div_const k).smul_const
      (1 : NormalMatrix 3)
    simpa [constantJacobi, mul_div_cancel_right₀ _ hk] using! h.deriv
  have h₂ (r t : ℝ) :
      deriv (fun u : ℝ => Real.cosh (k * (u - r)) • (1 : NormalMatrix 3)) t =
        (k * Real.sinh (k * (t - r))) • (1 : NormalMatrix 3) := by
    have h := (((hasDerivAt_id t).sub_const r).const_mul k).cosh.smul_const
      (1 : NormalMatrix 3)
    simpa [mul_comm] using! h.deriv
  refine ⟨?_, fun r _ => ⟨?_, ?_, fun t _ => ?_⟩⟩
  · unfold constantJacobi
    fun_prop
  · simp [constantJacobi]
  · rw [h₁ r r]
    simp
  · have hd : deriv (constantJacobi k r) =
        fun u => Real.cosh (k * (u - r)) • (1 : NormalMatrix 3) := funext (h₁ r)
    rw [hd, h₂ r t]
    simp only [constantCurvature, constantJacobi, Matrix.smul_mul, one_mul, smul_smul]
    congr 1
    field_simp

private theorem det_constantJacobi (k : ℝ) :
    (fun r t => (constantJacobi k r t).det) =
      fun r t => (Real.sinh (k * (t - r)) / k) ^ 3 := by
  funext r t
  simp [constantJacobi]

private theorem mixedCandle_sub {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (r t : ℝ) :
    mixedCandle 3 (fun u v => f (v - u)) r t = f'' (t - r) - 6 * f' (t - r) + 9 * f (t - r) := by
  have hright (u : ℝ) : deriv (fun v => f (v - u)) t = f' (t - u) := by
    simpa [Function.comp_def] using (((hf (t - u)).comp t ((hasDerivAt_id t).sub_const u)).deriv)
  have hleft : deriv (fun u => f (t - u)) r = -f' (t - r) := by
    simpa [Function.comp_def] using (((hf (t - r)).comp r ((hasDerivAt_id r).const_sub t)).deriv)
  have hmix : deriv (fun u => f' (t - u)) r = -f'' (t - r) := by
    simpa [Function.comp_def] using (((hf' (t - r)).comp r ((hasDerivAt_id r).const_sub t)).deriv)
  unfold mixedCandle
  rw [show (fun u => deriv (fun v => f (v - u)) t) = (fun u => f' (t - u)) from funext hright,
    hmix, hright r, hleft]
  push_cast
  ring

private noncomputable def mixedValue (k x : ℝ) : ℝ :=
  ((9 * k ^ 2 + 9) * Real.sinh (3 * (k * x)) - 18 * k * Real.cosh (3 * (k * x)) -
    3 * ((k ^ 2 + 9) * Real.sinh (k * x) - 6 * k * Real.cosh (k * x))) / (4 * k ^ 3)

private theorem mixedCandle_constant {k : ℝ} (hk : k ≠ 0) (r t : ℝ) :
    mixedCandle 3 (fun u v => (Real.sinh (k * (v - u)) / k) ^ 3) r t =
      mixedValue k (t - r) := by
  let f : ℝ → ℝ := fun x => (Real.sinh (3 * (k * x)) - 3 * Real.sinh (k * x)) / (4 * k ^ 3)
  let f' : ℝ → ℝ := fun x =>
    (3 * k * Real.cosh (3 * (k * x)) - 3 * k * Real.cosh (k * x)) / (4 * k ^ 3)
  let f'' : ℝ → ℝ := fun x =>
    (9 * k ^ 2 * Real.sinh (3 * (k * x)) - 3 * k ^ 2 * Real.sinh (k * x)) / (4 * k ^ 3)
  have hf (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (hasDerivAt_id x).const_mul k
    have h₃ := (h.const_mul 3).sinh
    have h₁ := h.sinh.const_mul 3
    refine ((h₃.sub h₁).div_const (4 * k ^ 3)).congr_deriv ?_
    dsimp [f']
    ring
  have hf' (x : ℝ) : HasDerivAt f' (f'' x) x := by
    have h := (hasDerivAt_id x).const_mul k
    have h₃ := (h.const_mul 3).cosh.const_mul (3 * k)
    have h₁ := h.cosh.const_mul (3 * k)
    refine ((h₃.sub h₁).div_const (4 * k ^ 3)).congr_deriv ?_
    dsimp [f'']
    ring
  have hc : (fun u v => (Real.sinh (k * (v - u)) / k) ^ 3) = fun u v => f (v - u) := by
    funext u v
    dsimp [f]
    rw [Real.sinh_three_mul]
    field_simp
    ring
  rw [hc, mixedCandle_sub hf hf']
  dsimp [f, f', f'', mixedValue]
  ring

private theorem mixedValue_derivative :
    HasDerivAt (fun k => mixedValue k 4) (63 * Real.exp (-12) - 39 * Real.exp (-4)) 1 := by
  rw [← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]
  have hid := hasDerivAt_id (1 : ℝ)
  have h₁ := hid.mul_const 4
  have h₃ := h₁.const_mul 3
  have hA := ((((hid.pow 2).const_mul 9).add_const 9).mul h₃.sinh).sub
    ((hid.const_mul 18).mul h₃.cosh)
  have hB := (((hid.pow 2).add_const 9).mul h₁.sinh).sub ((hid.const_mul 6).mul h₁.cosh)
  have hD := (hid.pow 3).const_mul 4
  unfold mixedValue
  refine ((hA.sub (hB.const_mul 3)).div hD (by norm_num)).congr_deriv ?_
  norm_num [-Real.cosh_sub_sinh]
  ring

private theorem mixedValue_derivative_neg : 63 * Real.exp (-12) - 39 * Real.exp (-4) < 0 := by
  have hexp : Real.exp (-4) = Real.exp (-12) * Real.exp 8 := by
    rw [← Real.exp_add]
    norm_num
  have h : 0 < 39 * Real.exp 8 - 63 := by linarith [Real.add_one_le_exp 8]
  rw [hexp]
  nlinarith [mul_pos (Real.exp_pos (-12)) h]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206131.main) := by
  intro hmain
  have hbase : mixedCandle 3 (fun r t => (Real.sinh (t - r)) ^ 3) 0 4 = mixedValue 1 4 := by
    simpa using mixedCandle_constant (k := 1) one_ne_zero 0 4
  have hmin : IsMinOn (fun k : ℝ => mixedValue k 4) (Set.Ici 1) 1 := by
    intro k hk
    have hk' : 1 ≤ k := hk
    have hk0 : k ≠ 0 := ne_of_gt (zero_lt_one.trans_le hk')
    have h := (hmain 3 4 (by norm_num) (by norm_num) (constantCurvature k) (constantJacobi k)
      contDiff_const (constantCurvature_bound hk' 4) (constantJacobi_family hk0 4)).2
      0 (by norm_num) 4 (by norm_num) (by norm_num)
    change mixedValue 1 4 ≤ mixedValue k 4
    simpa only [det_constantJacobi, mixedCandle_constant hk0, sub_zero, hbase] using h
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (1 : ℝ)) 1 := by
    have hseg : openSegment ℝ (1 : ℝ) 2 ⊆ Set.Ici 1 := by
      rw [openSegment_eq_Ioo (by norm_num : (1 : ℝ) < 2)]
      exact fun _ hx => hx.1.le
    convert sub_mem_posTangentConeAt_of_openSegment_subset hseg using 1
    norm_num
  have hnonneg := hmin.localize.hasFDerivWithinAt_nonneg
    mixedValue_derivative.hasFDerivAt.hasFDerivWithinAt hdir
  exact (not_le_of_gt mixedValue_derivative_neg) (by simpa using hnonneg)
