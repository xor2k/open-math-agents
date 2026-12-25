import OMAStatements.S_mo_165960

open OMA.S_mo_165960
open MvPolynomial

namespace OMA.P165960

variable {K : Type} [Field K]

theorem x_mem_line : (X 0 : MvPolynomial (Fin 3) K) ∈ line K :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem y_mem_line : (X 1 : MvPolynomial (Fin 3) K) ∈ line K :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem xt_mem_pt (t : K) : (X 0 - C t : MvPolynomial (Fin 3) K) ∈ pt K t :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem y_mem_pt (t : K) : (X 1 : MvPolynomial (Fin 3) K) ∈ pt K t :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem z_mem_pt (t : K) : (X 2 : MvPolynomial (Fin 3) K) ∈ pt K t :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem y_mem_fam (t : K) : (X 1 : MvPolynomial (Fin 3) K) ∈ fam K t :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem xxt_mem_fam (t : K) : (X 0 * (X 0 - C t) : MvPolynomial (Fin 3) K) ∈ fam K t :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem xz_mem_fam (t : K) : (X 0 * X 2 : MvPolynomial (Fin 3) K) ∈ fam K t :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem fam_le (t : K) : fam K t ≤ line K ⊓ pt K t := by
  refine Ideal.span_le.2 ?_
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact Ideal.mem_inf.2 ⟨y_mem_line, y_mem_pt t⟩
  · exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ x_mem_line, Ideal.mul_mem_left _ _ (xt_mem_pt t)⟩
  · exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ x_mem_line, Ideal.mul_mem_left _ _ (z_mem_pt t)⟩

theorem eval_pt (t : K) (g : MvPolynomial (Fin 3) K) (hg : g ∈ pt K t) :
    eval (![t, 0, 0] : Fin 3 → K) g = 0 := by
  have h : pt K t ≤ RingHom.ker (eval (![t, 0, 0] : Fin 3 → K)) := by
    refine Ideal.span_le.2 ?_
    intro g hg
    rcases hg with rfl | rfl | rfl
    · refine RingHom.mem_ker.2 ?_
      rw [map_sub, eval_X, eval_C]
      exact sub_self t
    · refine RingHom.mem_ker.2 ?_
      rw [eval_X]
      rfl
    · refine RingHom.mem_ker.2 ?_
      rw [eval_X]
      rfl
  exact RingHom.mem_ker.1 (h hg)

theorem taylor (t : K) (a : MvPolynomial (Fin 3) K) :
    a - C (eval (![t, 0, 0] : Fin 3 → K) a) ∈ pt K t := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    have e : p + q - C (eval (![t, 0, 0] : Fin 3 → K) (p + q)) =
        (p - C (eval (![t, 0, 0] : Fin 3 → K) p)) + (q - C (eval (![t, 0, 0] : Fin 3 → K) q)) := by
      rw [map_add, C_add]
      ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : (X i : MvPolynomial (Fin 3) K) - C ((![t, 0, 0] : Fin 3 → K) i) ∈ pt K t := by
      match i with
      | 0 => exact xt_mem_pt t
      | 1 =>
        have h : (X 1 : MvPolynomial (Fin 3) K) - C (0 : K) ∈ pt K t := by
          rw [C_0, sub_zero]
          exact y_mem_pt t
        exact h
      | 2 =>
        have h : (X 2 : MvPolynomial (Fin 3) K) - C (0 : K) ∈ pt K t := by
          rw [C_0, sub_zero]
          exact z_mem_pt t
        exact h
    have e : p * X i - C (eval (![t, 0, 0] : Fin 3 → K) (p * X i)) =
        (p - C (eval (![t, 0, 0] : Fin 3 → K) p)) * X i +
          C (eval (![t, 0, 0] : Fin 3 → K) p) * (X i - C ((![t, 0, 0] : Fin 3 → K) i)) := by
      rw [map_mul, eval_X, C_mul]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

theorem le_fam (t : K) (ht : t ≠ 0) : line K ⊓ pt K t ≤ fam K t := by
  intro f hf
  obtain ⟨hfl, hfp⟩ := Ideal.mem_inf.1 hf
  have hfl' : f ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 3) K)) := hfl
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hfl'
  have ha : a ∈ pt K t := by
    have h1 : a * X 0 ∈ pt K t := by
      have h := Ideal.sub_mem _ hfp (Ideal.mul_mem_left _ b (y_mem_pt t))
      have e : a * X 0 + b * X 1 - b * X 1 = a * X 0 := by ring
      rw [e] at h
      exact h
    have h2 := eval_pt t _ h1
    rw [map_mul, eval_X] at h2
    have h3 : eval (![t, 0, 0] : Fin 3 → K) a = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h ht
    have h4 := taylor t a
    rw [h3, C_0, sub_zero] at h4
    exact h4
  have ha' : a ∈ Ideal.span (insert (X 0 - C t)
      ({X 1, X 2} : Set (MvPolynomial (Fin 3) K))) := ha
  obtain ⟨c1, r, hr, rfl⟩ := Ideal.mem_span_insert.1 ha'
  obtain ⟨c2, c3, rfl⟩ := Ideal.mem_span_pair.1 hr
  have e : (c1 * (X 0 - C t) + (c2 * X 1 + c3 * X 2)) * X 0 + b * X 1 =
      c1 * (X 0 * (X 0 - C t)) + (c2 * X 0 + b) * X 1 + c3 * (X 0 * X 2) := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (xxt_mem_fam t))
    (Ideal.mul_mem_left _ _ (y_mem_fam t))) (Ideal.mul_mem_left _ _ (xz_mem_fam t))

theorem sup_top (t : K) (ht : t ≠ 0) : line K ⊔ pt K t = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (X 0 : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t := Ideal.mem_sup_left x_mem_line
  have h2 : (X 0 - C t : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t :=
    Ideal.mem_sup_right (xt_mem_pt t)
  have h3 := Ideal.mul_mem_left _ (C t⁻¹) (Ideal.sub_mem _ h1 h2)
  have e : (C t⁻¹ : MvPolynomial (Fin 3) K) * (X 0 - (X 0 - C t)) = 1 := by
    have h : (C t⁻¹ : MvPolynomial (Fin 3) K) * C t = 1 := by
      rw [← C_mul, inv_mul_cancel₀ ht, C_1]
    linear_combination h
  rw [e] at h3
  exact h3

theorem line_eq : line K = fam K 0 ⊔ Ideal.span {(X 0 : MvPolynomial (Fin 3) K)} := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    intro g hg
    rcases hg with rfl | rfl
    · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mem_sup_left (y_mem_fam 0)
  · refine sup_le (le_trans (fam_le 0) inf_le_left) (Ideal.span_le.2 ?_)
    intro g hg
    rcases hg with rfl
    exact x_mem_line

theorem x_not_mem : (X 0 : MvPolynomial (Fin 3) K) ∉ fam K 0 := by
  intro h
  have hle : fam K 0 ≤ RingHom.ker
      (aeval (![DualNumber.eps, 0, 0] : Fin 3 → DualNumber K) :
        MvPolynomial (Fin 3) K →ₐ[K] DualNumber K) := by
    refine Ideal.span_le.2 ?_
    intro g hg
    rcases hg with rfl | rfl | rfl
    · refine RingHom.mem_ker.2 ?_
      rw [aeval_X]
      rfl
    · refine RingHom.mem_ker.2 ?_
      rw [map_mul, map_sub, aeval_X, C_0, map_zero, sub_zero]
      exact DualNumber.eps_mul_eps
    · refine RingHom.mem_ker.2 ?_
      rw [map_mul, aeval_X, aeval_X]
      exact mul_zero _
  have h1 := RingHom.mem_ker.1 (hle h)
  rw [aeval_X] at h1
  have h2 : (DualNumber.eps : DualNumber K) = 0 := h1
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h3
  exact one_ne_zero h3

theorem mul_mem_fam (f g : MvPolynomial (Fin 3) K) (hf : f ∈ line K) (hg : g ∈ pt K 0) :
    f * g ∈ fam K 0 := by
  have hf' : f ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 3) K)) := hf
  have hg' : g ∈ Ideal.span (insert (X 0 - C 0)
      ({X 1, X 2} : Set (MvPolynomial (Fin 3) K))) := hg
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hf'
  obtain ⟨c1, r, hr, rfl⟩ := Ideal.mem_span_insert.1 hg'
  obtain ⟨c2, c3, rfl⟩ := Ideal.mem_span_pair.1 hr
  have e : (a * X 0 + b * X 1) * (c1 * (X 0 - C 0) + (c2 * X 1 + c3 * X 2)) =
      (a * c1) * (X 0 * (X 0 - C 0)) +
        (a * c2 * X 0 + b * (c1 * (X 0 - C 0) + (c2 * X 1 + c3 * X 2))) * X 1 +
        (a * c3) * (X 0 * X 2) := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (xxt_mem_fam 0))
    (Ideal.mul_mem_left _ _ (y_mem_fam 0))) (Ideal.mul_mem_left _ _ (xz_mem_fam 0))

end OMA.P165960

theorem OMA.solution : type_of% @OMA.S_mo_165960.main := by
  intro K _
  refine ⟨fun t ht => ⟨le_antisymm (OMA.P165960.fam_le t) (OMA.P165960.le_fam t ht),
    OMA.P165960.sup_top t ht⟩, le_trans (OMA.P165960.fam_le 0) inf_le_left,
    OMA.P165960.line_eq, OMA.P165960.x_not_mem, fun f hf g hg => OMA.P165960.mul_mem_fam f g hf hg⟩
