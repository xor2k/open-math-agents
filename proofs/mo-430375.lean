import OMAStatements.S_mo_430375
open OMA.S_mo_430375

lemma mo430375_sum_zero {n : ℕ} (x : Fin (n + 1) → A)
    (h : (∑ i, f (x i)) = 0) : x = fun _ => none := by
  classical
  let u := Finset.univ.filter (fun i => x i = some true)
  let v := Finset.univ.filter (fun i => x i = some false)
  have hf (i : Fin (n + 1)) :
      f (x i) = (if x i = some true then (1 : ℝ) else 0) -
        (if x i = some false then Real.sqrt 2 else 0) := by
    cases hx : x i with
    | none => simp [f]
    | some b => cases b <;> simp [f]
  simp_rw [hf] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h
  have hc : (u.card : ℝ) - (v.card : ℝ) * Real.sqrt 2 = 0 := by
    simpa [u, v, Finset.sum_const, nsmul_eq_mul] using h
  have hv : v.card = 0 := by
    by_contra hv
    have hv' : (v.card : ℝ) ≠ 0 := by exact_mod_cast hv
    apply irrational_sqrt_two
    refine ⟨(u.card : ℚ) / (v.card : ℚ), ?_⟩
    push_cast
    apply (div_eq_iff hv').2
    linarith
  have hu : u.card = 0 := by
    exact_mod_cast (show (u.card : ℝ) = 0 by simpa [hv] using hc)
  have hue : u = ∅ := Finset.card_eq_zero.mp hu
  have hve : v = ∅ := Finset.card_eq_zero.mp hv
  funext i
  cases hx : x i with
  | none => rfl
  | some b =>
    exfalso
    cases b
    · have hi : i ∈ v := by simp [v, hx]
      simp [hve] at hi
    · have hi : i ∈ u := by simp [u, hx]
      simp [hue] at hi

lemma mo430375_shell (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    shell n δ = {fun _ => none} := by
  classical
  ext x
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha := (le_div_iff₀ hn).mp h₁
    have hb := (le_div_iff₀ hn).mp h₂
    rw [Finset.sum_neg_distrib] at hb
    exact mo430375_sum_zero x (by linarith)
  · rintro rfl
    simp [mean, f, hδ.le]

lemma mo430375_partition_pos (t : ℝ) : 0 < ∑ a : A, Real.exp (t * f a) := by
  apply Finset.sum_pos
  · intro a ha
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

lemma mo430375_moments :
    ∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let t := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2)
  have ht : t * (1 + Real.sqrt 2) = Real.log (Real.sqrt 2) := by
    exact div_mul_cancel₀ _ (by positivity)
  have he : Real.exp t = Real.sqrt 2 * Real.exp (t * -Real.sqrt 2) := by
    calc
      Real.exp t = Real.exp (Real.log (Real.sqrt 2) + t * -Real.sqrt 2) := by
        congr 1
        rw [← ht]
        ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hs]
  have hm : (∑ a : A, p t a * f a) = 0 := by
    simp only [Fintype.sum_option, Fintype.sum_bool, f, mul_one, mul_zero, zero_add,
      p]
    rw [he]
    ring
  refine ⟨t, hm, ?_⟩
  simp only [mul_neg, Finset.sum_neg_distrib, hm, neg_zero]

theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  have hm (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : mass n δ = 0 := by
    simp [mass, mo430375_shell n δ hδ, Finset.filter_singleton]
  refine ⟨mo430375_shell, mo430375_moments, hm, ⟨fun _ => 0, ?_, ?_⟩, ?_⟩
  · intro δ hδ
    have he : (fun n => mass n δ) = (fun _ : ℕ => (0 : ℝ)) :=
      funext fun n => hm n δ hδ
    rw [he]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · intro t
    exact div_pos (Real.exp_pos _) (mo430375_partition_pos t)
