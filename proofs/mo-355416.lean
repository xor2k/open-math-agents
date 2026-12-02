import OMAStatements.S_mo_355416

open Finset OMA.S_mo_355416

private def indicator {α : Type} [DecidableEq α] (a b : α) : ℝ :=
  if b = a then 1 else 0

private def point {α : Type} [DecidableEq α] (x : α × α) : Sum α α → ℝ :=
  Sum.elim (indicator x.1) (indicator x.2)

private lemma point_injective {α : Type} [DecidableEq α] :
    Function.Injective (point (α := α)) := by
  intro x y h
  apply Prod.ext
  · by_contra hn
    simpa [point, indicator, hn] using congrFun h (Sum.inl x.1)
  · by_contra hn
    simpa [point, indicator, hn] using congrFun h (Sum.inr x.2)

private lemma sum_indicator {α : Type} [DecidableEq α] [Fintype α] (a : α) :
    (∑ z, indicator a z) = 1 := by
  simp [indicator]

private lemma indicator_dist {α : Type} [DecidableEq α] [Fintype α] (a b : α) :
    (∑ z, |indicator a z - indicator b z|) = 2 * (1 - indicator a b) := by
  by_cases hab : a = b
  · subst b
    simp [indicator]
  · have heq (z : α) :
        |indicator a z - indicator b z| = indicator a z + indicator b z := by
      unfold indicator
      split_ifs with ha hb <;> norm_num at *
      exact hab (ha.symm.trans hb)
    simp only [heq, sum_add_distrib, sum_indicator]
    norm_num [indicator, Ne.symm hab]

private lemma gram_point {α : Type} [DecidableEq α] [Fintype α] (x y : α × α) :
    gram point x y =
      -4 + 6 * indicator x.1 y.1 + 6 * indicator x.2 y.2 -
        4 * (indicator x.1 y.1 * indicator x.2 y.2) := by
  have hn (z : α × α) : normOne (point z) = 2 := by
    simp only [normOne, Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr]
    have hi (a : α) (b : α) : |indicator a b| = indicator a b := by
      exact abs_of_nonneg (by unfold indicator; split_ifs <;> norm_num)
    simp_rw [hi, sum_indicator]
    norm_num
  have hd : normOne (point x - point y) =
      2 * (1 - indicator x.1 y.1) + 2 * (1 - indicator x.2 y.2) := by
    simp only [normOne, Fintype.sum_sum_type, Pi.sub_apply, point,
      Sum.elim_inl, Sum.elim_inr, indicator_dist]
  rw [gram, hn, hn, hd]
  unfold indicator
  split_ifs <;> norm_num

private def contrast {α : Type} [DecidableEq α] (a o : α) (z : α) : ℝ :=
  indicator a z - indicator o z

private def contrastProduct {α : Type} [DecidableEq α] (o : α) (a x : α × α) : ℝ :=
  contrast a.1 o x.1 * contrast a.2 o x.2

private lemma sum_contrast {α : Type} [DecidableEq α] [Fintype α] (a o : α) :
    (∑ z, contrast a o z) = 0 := by
  simp [contrast, sum_sub_distrib, sum_indicator]

private lemma sum_indicator_mul {α : Type} [DecidableEq α] [Fintype α]
    (a : α) (f : α → ℝ) : (∑ z, indicator a z * f z) = f a := by
  simp [indicator, ite_mul]

private lemma sum_separated {α : Type} [Fintype α] (f g : α → ℝ) :
    (∑ y : α × α, f y.1 * g y.2) = (∑ z, f z) * (∑ z, g z) := by
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]

-- The constant and single-coordinate terms vanish on products of contrasts.
private lemma gram_contrastProduct {α : Type} [DecidableEq α] [Fintype α]
    (o : α) (a x : α × α) :
    (∑ y, gram point x y * contrastProduct o a y) = -4 * contrastProduct o a x := by
  let f := contrast a.1 o
  let g := contrast a.2 o
  let d := indicator x.1
  let e := indicator x.2
  calc
    (∑ y, gram point x y * contrastProduct o a y) =
        -4 * (∑ y : α × α, f y.1 * g y.2) +
        6 * (∑ y : α × α, (d y.1 * f y.1) * g y.2) +
        6 * (∑ y : α × α, f y.1 * (e y.2 * g y.2)) -
        4 * (∑ y : α × α, (d y.1 * f y.1) * (e y.2 * g y.2)) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      rw [gram_point, contrastProduct]
      dsimp [f, g, d, e]
      ring
    _ = -4 * contrastProduct o a x := by
      rw [sum_separated f g, sum_separated (fun z => d z * f z) g,
        sum_separated f (fun z => e z * g z),
        sum_separated (fun z => d z * f z) (fun z => e z * g z)]
      simp [f, g, d, e, sum_contrast, sum_indicator_mul, contrastProduct]

private def eigenvector {n : ℕ} (a : Fin n × Fin n) (x : Option (Fin n) × Option (Fin n)) :
    ℝ :=
  contrastProduct none (some a.1, some a.2) x

private lemma eigenvector_eval {n : ℕ} (a b : Fin n × Fin n) :
    eigenvector a (some b.1, some b.2) = indicator a b := by
  by_cases h₁ : b.1 = a.1 <;> by_cases h₂ : b.2 = a.2 <;>
    simp [eigenvector, contrastProduct, contrast, indicator, Prod.ext_iff, h₁, h₂]

private lemma eigenvectors_independent (n : ℕ) :
    LinearIndependent ℝ (eigenvector (n := n)) := by
  classical
  rw [linearIndependent_iff']
  intro s c h b hb
  have hv := congrFun h (some b.1, some b.2)
  simpa [Finset.sum_apply, Pi.smul_apply, eigenvector_eval, indicator, mul_ite, hb,
    eq_comm] using hv

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  let α := Option (Fin n)
  refine ⟨α × α, Fin n × Fin n, Sum α α, inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨point, point_injective, Fintype.card_pos, eigenvector, eigenvectors_independent n,
    ?_, ?_⟩
  · intro j
    exact ⟨-4, by norm_num, gram_contrastProduct none (some j.1, some j.2)⟩
  · have hεn : 2 < ε * (n : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hn
    have hεn' : 2 < ε * ((n : ℝ) + 1) := by
      linarith only [hεn, hε, mul_add ε (n : ℝ) 1, mul_one ε]
    have hmul := mul_lt_mul_of_pos_right hεn' (show 0 < (n : ℝ) + 1 by positivity)
    simp only [α, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [hmul]
