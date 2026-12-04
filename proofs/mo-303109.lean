import OMAStatements.S_mo_303109
open OMA.S_mo_303109

private def mo303109_s {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i * v i

private def mo303109_q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i * (M.mulVec v) i

private lemma mo303109_le_s {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    v i * v i ≤ mo303109_s v :=
  Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

private lemma mo303109_s_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < mo303109_s v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) (mo303109_le_s v i)

private lemma mo303109_s_scale {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    mo303109_s (fun i => a * v i) = a * a * mo303109_s v := by
  unfold mo303109_s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma mo303109_q_scale {n : ℕ} (a : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mo303109_q M (fun i => a * v i) = a * a * mo303109_q M v := by
  classical
  unfold mo303109_q Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only
  rw [show (∑ j : Fin n, M i j * (a * v j)) =
      a * ∑ j : Fin n, M i j * v j by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring]
  ring

private lemma mo303109_s_cont {n : ℕ} :
    Continuous (mo303109_s (n := n)) := by
  unfold mo303109_s
  fun_prop

private lemma mo303109_q_cont {n : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      mo303109_q p.1 p.2) := by
  unfold mo303109_q Matrix.mulVec dotProduct
  fun_prop

private lemma mo303109_s_compact (n : ℕ) :
    IsCompact {v : Fin n → ℝ | mo303109_s v = 1} := by
  have hclosed : IsClosed {v : Fin n → ℝ | mo303109_s v = 1} :=
    isClosed_eq mo303109_s_cont continuous_const
  have hsub : {v : Fin n → ℝ | mo303109_s v = 1} ⊆
      Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1) := by
    intro v hv
    change mo303109_s v = 1 at hv
    constructor
    · intro i
      have hi := mo303109_le_s v i
      rw [hv] at hi
      change -1 ≤ v i
      nlinarith [sq_nonneg (v i + 1)]
    · intro i
      have hi := mo303109_le_s v i
      rw [hv] at hi
      change v i ≤ 1
      nlinarith [sq_nonneg (v i - 1)]
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma mo303109_bounds (n : ℕ) (U K : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < mo303109_q (A x) v) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ x ∈ K, ∀ v, c * mo303109_s v ≤ mo303109_q (A x) v ∧
        mo303109_q (A x) v ≤ C * mo303109_s v := by
  classical
  let S : Set (Fin n → ℝ) := {v | mo303109_s v = 1}
  let f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => mo303109_q (A p.1) p.2
  let L : Set ℝ := f '' (K ×ˢ S) ∪ {1}
  have hAp : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1) (K ×ˢ S) :=
    hA.comp continuous_fst.continuousOn (fun p hp => hKU hp.1)
  have hf : ContinuousOn f (K ×ˢ S) :=
    mo303109_q_cont.comp_continuousOn (hAp.prodMk continuous_snd.continuousOn)
  have hL : IsCompact L :=
    ((hK.prod (mo303109_s_compact n)).image_of_continuousOn hf).union isCompact_singleton
  have h1 : (1 : ℝ) ∈ L := Or.inr rfl
  obtain ⟨c, hc, hmin⟩ := hL.exists_isMinOn ⟨1, h1⟩ continuous_id.continuousOn
  obtain ⟨C, hC, hmax⟩ := hL.exists_isMaxOn ⟨1, h1⟩ continuous_id.continuousOn
  have hcpos : 0 < c := by
    rcases hc with (⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ | heq)
    · apply hpos x (hKU hx) v
      intro hz
      change mo303109_s v = 1 at hv
      simp [hz, mo303109_s] at hv
    · rw [Set.mem_singleton_iff.mp heq]
      exact zero_lt_one
  refine ⟨c, C, hcpos, hmin hC, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv, mo303109_s, mo303109_q]
  have hs := mo303109_s_pos v hv
  let r := Real.sqrt (mo303109_s v)
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hrs : r * r = mo303109_s v := by
    simpa only [pow_two] using Real.sq_sqrt hs.le
  let w : Fin n → ℝ := fun i => r⁻¹ * v i
  have hvw : (fun i => r * w i) = v := by
    funext i
    dsimp [w]
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hw : w ∈ S := by
    change mo303109_s w = 1
    have hh := mo303109_s_scale r w
    rw [hvw, hrs] at hh
    apply mul_left_cancel₀ hs.ne'
    simpa only [mul_one] using hh.symm
  have hm : mo303109_q (A x) w ∈ L :=
    Or.inl ⟨(x, w), ⟨hx, hw⟩, rfl⟩
  have hq := mo303109_q_scale r (A x) w
  rw [hvw, hrs] at hq
  constructor
  · rw [hq, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hmin hm) hs.le
  · rw [hq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hmax hm) hs.le

private lemma mo303109_diag (x : ℝ) (v : Fin 1 → ℝ) :
    mo303109_q (Matrix.diagonal (fun _ : Fin 1 => x)) v = x * mo303109_s v := by
  simp [mo303109_q, mo303109_s, Matrix.mulVec, dotProduct]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  constructor
  · intro n U A hU hA hpos K hKU hK
    exact mo303109_bounds n U K A hA hKU hK hpos
  constructor
  · intro n U A hU hA hbounds x hx v hv
    obtain ⟨c, C, hc, _, h⟩ :=
      hbounds {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
    exact lt_of_lt_of_le (mul_pos hc (mo303109_s_pos v hv)) (h x (by simp) v).1
  constructor
  · intro n U A lam hU hA hlam hlampos hlamq K hKU hK
    apply mo303109_bounds n U K A hA hKU hK
    intro x hx v hv
    exact lt_of_lt_of_le (mul_pos (hlampos x hx) (mo303109_s_pos v hv)) (hlamq x hx v)
  constructor
  · apply Continuous.continuousOn
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact continuous_id
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact continuous_const
  constructor
  · intro x hx v hv
    change 0 < mo303109_q (Matrix.diagonal (fun _ : Fin 1 => x)) v
    rw [mo303109_diag]
    exact mul_pos hx.1 (mo303109_s_pos v hv)
  · rintro ⟨c, hc, h⟩
    let x := min (c / 2) (1 / 2)
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
      exact ⟨lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hb := h x hx (fun _ => 1)
    change c * mo303109_s (fun _ : Fin 1 => 1) ≤
      mo303109_q (Matrix.diagonal (fun _ : Fin 1 => x)) (fun _ => 1) at hb
    rw [mo303109_diag] at hb
    have hcx : c ≤ x := by simpa [mo303109_s, Fin.sum_univ_one] using hb
    have hxc : x ≤ c / 2 := min_le_left _ _
    linarith
