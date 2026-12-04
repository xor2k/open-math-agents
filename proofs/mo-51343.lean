import OMAStatements.S_mo_51343
open OMA.S_mo_51343
open MeasureTheory Set

lemma mo51343_sinh_one_le (t : ℝ) (ht : 2 ≤ t) : 1 ≤ Real.sinh t := by
  have he := Real.add_one_le_exp t
  have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith

lemma mo51343_cosh_le (t : ℝ) (ht : 1 ≤ Real.sinh t) :
    Real.cosh t ≤ 2 * Real.sinh t := by
  have hs : 1 ≤ Real.sinh t ^ 2 := by nlinarith
  have hsq : Real.cosh t ^ 2 ≤ (2 * Real.sinh t) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  by_contra! h
  have hh := mul_self_lt_mul_self (by linarith : 0 ≤ 2 * Real.sinh t) h
  nlinarith

lemma mo51343_sinh_le_cosh (t : ℝ) : Real.sinh t ≤ Real.cosh t := by
  by_contra! h
  have hh := mul_self_lt_mul_self (Real.cosh_pos t).le h
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

lemma mo51343_kernel_bound (x : ℝ) (p : ℝ × ℝ)
    (hp : 2 ≤ p.1) (hq : p.2 ≤ -2) : (1 / 16 : ℝ) ≤ -kernel x p := by
  let A := Real.cosh x
  let U := Real.cosh p.1
  let V := Real.cosh p.2
  let S := Real.sinh p.1
  let T := -Real.sinh p.2
  let M := A * U * V
  have hA : 1 ≤ A := Real.one_le_cosh _
  have hU : 1 ≤ U := Real.one_le_cosh _
  have hV : 1 ≤ V := Real.one_le_cosh _
  have hS : 1 ≤ S := mo51343_sinh_one_le _ hp
  have hT : 1 ≤ T := by
    dsimp [T]
    rw [← Real.sinh_neg]
    exact mo51343_sinh_one_le _ (by linarith)
  have hUS : U ≤ 2 * S := mo51343_cosh_le _ hS
  have hVT : V ≤ 2 * T := by
    dsimp [V, T]
    rw [← Real.sinh_neg, ← Real.cosh_neg p.2]
    exact mo51343_cosh_le _ (by simpa [T, Real.sinh_neg] using hT)
  have hSU : S ≤ U := mo51343_sinh_le_cosh _
  have hTV : T ≤ V := by
    simpa [T, V, Real.sinh_neg, Real.cosh_neg] using mo51343_sinh_le_cosh (-p.2)
  have hM : 1 ≤ M := by
    calc
      1 = 1 * 1 * 1 := by norm_num
      _ ≤ M := by dsimp [M]; gcongr
  have hL : M / 2 ≤ A * S * V + U * T := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUS (by linarith : 0 ≤ A)) (by linarith : 0 ≤ V)
    have h' : 0 ≤ U * T := mul_nonneg (by linarith) (by linarith)
    dsimp [M]
    linarith
  have hR : M / 2 ≤ A * U * T + S * V := by
    have h := mul_le_mul_of_nonneg_left hVT (by positivity : 0 ≤ A * U)
    have h' : 0 ≤ S * V := mul_nonneg (by linarith) (by linarith)
    dsimp [M]
    linarith
  have hNum : (M / 2) * (M / 2) ≤ (A * S * V + U * T) * (A * U * T + S * V) :=
    mul_le_mul hL hR (by linarith) (by linarith)
  have hST : 0 < S * T := mul_pos (by linarith) (by linarith)
  have hD : M + S * T ≤ 2 * M := by
    have h : S * T ≤ U * V := mul_le_mul hSU hTV (by linarith) (by linarith)
    have h' : U * V ≤ M := by
      calc
        U * V = 1 * U * V := by ring
        _ ≤ M := by dsimp [M]; gcongr
    linarith
  have hSq : (M + S * T) ^ 2 ≤ (2 * M) ^ 2 := by
    gcongr
  have hPos : 0 < (M + S * T) ^ 2 - 1 := by
    have h := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1)
      (show 1 < M + S * T by linarith)
    nlinarith only [h]
  have hEq : -kernel x p =
      ((A * S * V + U * T) * (A * U * T + S * V)) / ((M + S * T) ^ 2 - 1) := by
    unfold kernel
    dsimp [A, U, V, S, T, M]
    rw [← neg_div]
    congr 1 <;> ring
  rw [hEq, le_div_iff₀ hPos]
  nlinarith only [hSq, hNum]

lemma mo51343_const_integral {α : Type*} [MeasureSpace α] {s : Set α}
    (hs : volume s = ⊤) {c : ENNReal} (hc : c ≠ 0) : (∫⁻ _ in s, c) = ⊤ := by
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hs]
  exact ENNReal.mul_eq_top.mpr (Or.inl ⟨hc, rfl⟩)

def mo51343_tail (y : ℝ) : Set (ℝ × ℝ) :=
  {p | y + 2 ≤ p.1 ∧ -p.1 - y ≤ p.2 ∧ p.2 ≤ -p.1 + y}

lemma mo51343_tail_measurable (y : ℝ) : MeasurableSet (mo51343_tail y) := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le (measurable_fst.neg.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.neg.add measurable_const)))

lemma mo51343_tail_volume (y : ℝ) (hy : 0 < y) : volume (mo51343_tail y) = ⊤ := by
  have hm := mo51343_tail_measurable y
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := by
    rfl
  rw [hvol, Measure.prod_apply hm]
  have hslice (a : ℝ) (ha : a ∈ Ici (y + 2)) :
      Prod.mk a ⁻¹' mo51343_tail y = Icc (-a - y) (-a + y) := by
    ext b
    change (y + 2 ≤ a ∧ -a - y ≤ b ∧ b ≤ -a + y) ↔ _
    simp [show y + 2 ≤ a from ha]
  have hpos : (ENNReal.ofReal (2 * y)) ≠ 0 := by positivity
  apply top_unique
  calc
    ⊤ = ∫⁻ _ in Ici (y + 2), ENNReal.ofReal (2 * y) :=
      (mo51343_const_integral Real.volume_Ici hpos).symm
    _ = ∫⁻ a : ℝ, (Ici (y + 2)).indicator (fun _ => ENNReal.ofReal (2 * y)) a := by
      rw [lintegral_indicator measurableSet_Ici]
    _ ≤ _ := by
      apply lintegral_mono
      intro a
      change _ ≤ volume (Prod.mk a ⁻¹' mo51343_tail y)
      by_cases ha : a ∈ Ici (y + 2)
      · have he : -a + y - (-a - y) = 2 * y := by ring
        rw [indicator_of_mem ha, hslice a ha, Real.volume_Icc, he]
      · rw [indicator_of_notMem ha]
        exact zero_le

theorem OMA.solution : type_of% @OMA.S_mo_51343.main := by
  intro x
  have hstrip (y : ℝ) (hy : 0 < y) :
      (∫⁻ p in strip y, ENNReal.ofReal (-kernel x p)) = ⊤ := by
    have hsub : mo51343_tail y ⊆ strip y := by
      intro p hp
      rcases hp with ⟨_, hl, hr⟩
      change -y ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ y
      constructor <;> linarith
    have hpos : ENNReal.ofReal (1 / 16 : ℝ) ≠ 0 := by positivity
    apply top_unique
    calc
      ⊤ = ∫⁻ _ in mo51343_tail y, ENNReal.ofReal (1 / 16 : ℝ) :=
        (mo51343_const_integral (mo51343_tail_volume y hy) hpos).symm
      _ ≤ ∫⁻ p in mo51343_tail y, ENNReal.ofReal (-kernel x p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (mo51343_tail_measurable y)] with p hp
        rcases hp with ⟨ha, _, hb⟩
        exact ENNReal.ofReal_le_ofReal (mo51343_kernel_bound x p (by linarith) (by linarith))
      _ ≤ _ := lintegral_mono_set hsub
  refine ⟨hstrip, top_unique ?_⟩
  rw [← hstrip 1 (by norm_num)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl
