import OMAStatements.S_mo_187431
import Mathlib
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_187431.main := by
  constructor
  · intro d
    dsimp only
    set η : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.diagonal (fun i ↦ if i.val < d then 1 else -1)
    have htr : η.transpose = η := Matrix.diagonal_transpose _
    have hsq : η * η = 1 := by
      simp only [η, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> norm_num
      · simp [hij]
    have hdet : η.det = -1 := by
      simp only [η, Matrix.det_diagonal]
      rw [Fin.prod_univ_castSucc]
      have h1 : ∏ x : Fin d, (if x.castSucc.val < d then (1 : ℝ) else -1) = 1 :=
        Finset.prod_eq_one fun x _ ↦ if_pos x.isLt
      have h2 : (if (Fin.last d).val < d then (1 : ℝ) else -1) = -1 := by
        simp [Fin.val_last]
      rw [h1, h2, one_mul]
    refine ⟨htr, hsq, hdet, fun g hg ↦ ⟨?_, ?_⟩⟩
    · have hd := congrArg Matrix.det hg
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet] at hd
      have : g.det ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp this
    · intro x
      calc dotProduct (g *ᵥ x) (η *ᵥ (g *ᵥ x))
          = dotProduct (x ᵥ* g.transpose) (η *ᵥ (g *ᵥ x)) := by
            rw [Matrix.vecMul_transpose]
        _ = dotProduct x (g.transpose *ᵥ (η *ᵥ (g *ᵥ x))) :=
            (Matrix.dotProduct_mulVec x g.transpose _).symm
        _ = dotProduct x ((g.transpose * η * g) *ᵥ x) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct x (η *ᵥ x) := by rw [hg]
  · intro n α x hα hx
    have hdiag : ∀ i : Fin n, 1 - α i * star (α i) * (x : ℂ) = ((1 - x : ℝ) : ℂ) := by
      intro i
      have hn : α i * star (α i) = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα i]; norm_num
      rw [hn, one_mul]; push_cast; rfl
    let P : ℂ := ∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * (x : ℂ))
    have hpair_pos : ∀ i j : Fin n,
        (1 - α i * star (α j) * (x : ℂ)) * (1 - α j * star (α i) * (x : ℂ)) =
          ((Complex.normSq (1 - α i * star (α j) * (x : ℂ)) : ℝ) : ℂ) := by
      intro i j
      have hc : star (1 - α i * star (α j) * (x : ℂ)) = 1 - α j * star (α i) * (x : ℂ) := by
        simp [mul_comm, mul_left_comm, mul_assoc]
      rw [← hc, RCLike.star_def, Complex.mul_conj]
    have hne : ∀ i j : Fin n, 1 - α i * star (α j) * (x : ℂ) ≠ 0 := by
      intro i j heq
      have h1 : α i * star (α j) * (x : ℂ) = 1 := (sub_eq_zero.mp heq).symm
      have hn := congrArg norm h1
      simp only [norm_mul, norm_star, hα i, hα j, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_one] at hn
      linarith
    have hPeq : P * P = ∏ i : Fin n, ∏ j : Fin n,
        ((Complex.normSq (1 - α i * star (α j) * (x : ℂ)) : ℝ) : ℂ) := by
      have hPswap : P = ∏ i : Fin n, ∏ j : Fin n, (1 - α j * star (α i) * (x : ℂ)) :=
        Finset.prod_comm
      calc P * P = (∏ i, ∏ j, (1 - α i * star (α j) * (x : ℂ))) *
            (∏ i, ∏ j, (1 - α j * star (α i) * (x : ℂ))) := by rw [← hPswap]
        _ = ∏ i, ∏ j, ((1 - α i * star (α j) * (x : ℂ)) * (1 - α j * star (α i) * (x : ℂ))) := by
            simp_rw [Finset.prod_mul_distrib]
        _ = _ := by simp_rw [hpair_pos]
    have hconj : star P = P := by
      calc star P = ∏ i : Fin n, ∏ j : Fin n, star (1 - α i * star (α j) * (x : ℂ)) := by
            simp [P]
        _ = ∏ i : Fin n, ∏ j : Fin n, (1 - α j * star (α i) * (x : ℂ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            simp [mul_comm, mul_left_comm, mul_assoc]
        _ = P := Finset.prod_comm
    have him : P.im = 0 := by
      have := congrArg Complex.im hconj
      simp [RCLike.star_def] at this
      linarith
    -- Show P.re > 0 by pairing i = j (gives 1 - x > 0) and i < j (gives normSq > 0)
    have hPre : P = (((∏ i : Fin n, (1 - x)) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          Complex.normSq (1 - α p.1 * star (α p.2) * (x : ℂ)) : ℝ) : ℂ) := by
      have hprod : P = ∏ p : Fin n × Fin n, (1 - α p.1 * star (α p.2) * (x : ℂ)) := by
        simp [P, Fintype.prod_prod_type]
      let Sd := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
      let Slt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
      let Sgt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
      have hpart : (Finset.univ : Finset (Fin n × Fin n)) = Sd ∪ (Slt ∪ Sgt) := by
        ext ⟨i, j⟩
        simp only [Sd, Slt, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          true_iff]
        exact lt_trichotomy i j |>.elim (fun h ↦ Or.inr (Or.inl h))
          (fun h ↦ h.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h)))
      have hd1 : Disjoint Sd (Slt ∪ Sgt) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [Sd, Slt, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h2 with h2 | h2 <;> [exact ne_of_lt h2.2 h1.2; exact ne_of_gt h2.2 h1.2]
      have hd2 : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
        exact lt_asymm h1.2 h2.2
      have hprod' : P = ∏ p ∈ Sd ∪ (Slt ∪ Sgt), (1 - α p.1 * star (α p.2) * (x : ℂ)) := by
        rw [← hpart]; exact hprod
      rw [hprod', Finset.prod_union hd1, Finset.prod_union hd2]
      have hSd : ∏ p ∈ Sd, (1 - α p.1 * star (α p.2) * (x : ℂ)) =
          ((∏ i : Fin n, (1 - x) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
          simp only [Sd, Finset.mem_filter] at ha hb
          exact Prod.ext heq (ha.2.symm.trans (heq.trans hb.2))
        · intro i _; exact ⟨(i, i), by simp [Sd], rfl⟩
        · intro ⟨i, j⟩ hij
          simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          dsimp only; rw [hij]; simpa using hdiag j
      have hSgt : ∏ p ∈ Sgt, (1 - α p.1 * star (α p.2) * (x : ℂ)) =
          ∏ p ∈ Slt, (1 - α p.2 * star (α p.1) * (x : ℂ)) := by
        refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
        · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ h; exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩
        · intro ⟨i, j⟩ _; rfl
      rw [hSd, hSgt, ← Finset.prod_mul_distrib]
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ hpair_pos p.1 p.2
    refine ⟨hdiag, him, ?_⟩
    change 0 < P.re
    rw [hPre, Complex.ofReal_re]
    apply mul_pos
    · exact Finset.prod_pos fun i _ ↦ by linarith [(abs_lt.mp hx).2]
    · exact Finset.prod_pos fun p _ ↦ Complex.normSq_pos.mpr (hne p.1 p.2)
