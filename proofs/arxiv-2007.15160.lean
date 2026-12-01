import OMAStatements.S_arxiv_2007_15160

open Filter Asymptotics OMA.S_arxiv_2007_15160

private theorem countFamily_error {a : ℝ} (ha : 0 < a) :
    (fun σ : ℝ => countFamily a σ - σ / a) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hx : 0 < σ / a := div_pos hσ ha
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = Set.Ioo 0 ⌈σ / a⌉₊ := by
    ext n
    exact and_congr_right (fun _ => (lt_div_iff₀ ha).symm.trans Nat.lt_ceil.symm)
  have hceil : 1 ≤ ⌈σ / a⌉₊ := Nat.ceil_pos.mpr hx
  simp only [countFamily, hset, Set.ncard_Ioo_nat, Nat.sub_zero, Nat.cast_sub hceil,
    Nat.cast_one, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  exact ⟨by linarith [Nat.le_ceil (σ / a)], by linarith [Nat.ceil_lt_add_one hx.le]⟩

private theorem cornerSine_positive {q m : ℕ} (hq : 1 ≤ q) (hm : m < q / 2) :
    0 < cornerSine q m := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm' : 2 * (m : ℝ) + 1 < 2 * (q : ℝ) := by
    exact_mod_cast (show 2 * m + 1 < 2 * q by omega)
  unfold cornerSine
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (q : ℝ)), mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right hm' Real.pi_pos

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _ M hM
  have scaled (a : ℝ) (ha : 0 < a) :
      (fun σ : ℝ => countFamily (a / M) σ - M * σ / a) =O[atTop]
        (fun _ : ℝ => (1 : ℝ)) := by
    apply (countFamily_error (div_pos ha hM)).congr_left
    intro σ
    rw [div_div_eq_mul_div, mul_comm σ M]
  have corner (k : ℕ) (hk : 1 ≤ k) :
      (fun σ : ℝ => ∑ m ∈ Finset.range (k / 2),
        (countFamily (Real.pi * cornerSine k m / M) σ - M * σ / (Real.pi * cornerSine k m)))
        =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    apply IsBigO.fun_sum
    intro m hm
    exact scaled _ (mul_pos Real.pi_pos (cornerSine_positive hk (Finset.mem_range.mp hm)))
  have hbase := (scaled Real.pi Real.pi_pos).const_mul_left (((q * r) % 2 : ℕ) : ℝ)
  apply ((hbase.add (corner q hq)).add (corner r hr)).congr_left
  intro σ
  simp only [edgeCount, Finset.sum_sub_distrib]
  ring
