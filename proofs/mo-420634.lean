import OMAStatements.S_mo_420634
open OMA.S_mo_420634
open MvPolynomial

lemma oma_eval_sum (f : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℂ) :
    MvPolynomial.eval p f =
      ∑ m ∈ f.support, MvPolynomial.eval p (MvPolynomial.monomial m (f.coeff m)) := by
  calc
    _ = MvPolynomial.eval p (∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m)) :=
      congrArg (MvPolynomial.eval p) (MvPolynomial.as_sum f)
    _ = _ := map_sum _ _ _

lemma oma_eval_smul (f : MvPolynomial (Fin 4) ℂ) (d : ℕ)
    (hf : f.IsHomogeneous d) (a : ℂ) (p : Fin 4 → ℂ) :
    MvPolynomial.eval (a • p) f = a ^ d * MvPolynomial.eval p f := by
  rw [oma_eval_sum f (a • p), oma_eval_sum f p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdegree : m.sum (fun _ e => e) = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply] using hf (MvPolynomial.mem_support_iff.mp hm)
  rw [← hdegree]
  simp [MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]

lemma oma_eval_add (f : MvPolynomial (Fin 4) ℂ)
    (hf : f.IsHomogeneous 1) (p q : Fin 4 → ℂ) :
    MvPolynomial.eval (p + q) f = MvPolynomial.eval p f + MvPolynomial.eval q f := by
  rw [oma_eval_sum f (p + q), oma_eval_sum f p, oma_eval_sum f q, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdegree : m.sum (fun _ e => e) = 1 := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply] using hf (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hdegree
  simp [MvPolynomial.eval_monomial, Finsupp.prod_single_index, mul_add]

lemma oma_eval_polynomial (f : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → Polynomial ℂ) (s : ℂ) :
    Polynomial.eval s (MvPolynomial.eval₂ Polynomial.C p f) =
      MvPolynomial.eval (fun i => Polynomial.eval s (p i)) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma oma_constant_polynomial (P : Polynomial ℂ) (h : ∀ a : ℂ, P.eval a ≠ 0)
    (s t : ℂ) : P.eval s = P.eval t := by
  have hd : P.natDegree = 0 := by
    by_contra hn
    have hr : ∃ a : ℂ, Polynomial.IsRoot P a := by
      apply IsAlgClosed.exists_root
      intro hdeg
      apply hn
      exact congrArg (WithBot.unbotD 0) hdeg
    obtain ⟨a, ha⟩ := hr
    exact h a ha
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  simp

lemma oma_constant_line (f : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → Polynomial ℂ)
    (h : ∀ a : ℂ, MvPolynomial.eval (fun i => Polynomial.eval a (p i)) f ≠ 0)
    (s t : ℂ) :
    MvPolynomial.eval (fun i => Polynomial.eval s (p i)) f =
      MvPolynomial.eval (fun i => Polynomial.eval t (p i)) f := by
  rw [← oma_eval_polynomial f p s, ← oma_eval_polynomial f p t]
  apply oma_constant_polynomial
  intro a
  simpa only [oma_eval_polynomial] using h a

lemma oma_plane (f : MvPolynomial (Fin 4) ℂ) (d : ℕ) (hd : 0 < d)
    (hf : f.IsHomogeneous d)
    (havoid : ∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0) (x z t : ℂ) :
    value f x 0 z t = x ^ d * value f 1 0 0 0 := by
  have hunit (z t : ℂ) : value f 1 0 z t = value f 1 0 0 0 := by
    let p : Fin 4 → Polynomial ℂ :=
      ![1, 0, Polynomial.C z * Polynomial.X, Polynomial.C t * Polynomial.X]
    have hp (s : ℂ) :
        (fun i => Polynomial.eval s (p i)) = ![1, 0, z * s, t * s] := by
      funext i
      fin_cases i <;> simp [p]
    have he := oma_constant_line f p (fun s => by
      rw [hp s]
      exact havoid 1 (z * s) (t * s) one_ne_zero) 1 0
    rw [hp 1, hp 0] at he
    simpa [value] using he
  have hnonzero (x z t : ℂ) (hx : x ≠ 0) :
      value f x 0 z t = x ^ d * value f 1 0 0 0 := by
    have hp : x • (![1, 0, z / x, t / x] : Fin 4 → ℂ) = ![x, 0, z, t] := by
      funext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀, hx]
    have he := oma_eval_smul f d hf x (![1, 0, z / x, t / x] : Fin 4 → ℂ)
    rw [hp] at he
    change value f x 0 z t = x ^ d * value f 1 0 (z / x) (t / x) at he
    simpa only [hunit (z / x) (t / x)] using he
  by_cases hx : x = 0
  · subst x
    suffices h : value f 0 0 z t = 0 by simp [h, zero_pow hd.ne']
    by_contra h
    let p : Fin 4 → Polynomial ℂ := ![Polynomial.X, 0, Polynomial.C z, Polynomial.C t]
    have hp (s : ℂ) : (fun i => Polynomial.eval s (p i)) = ![s, 0, z, t] := by
      funext i
      fin_cases i <;> simp [p]
    have he := oma_constant_line f p (fun s => by
      rw [hp s]
      by_cases hs : s = 0
      · subst s
        exact h
      · exact havoid s z t hs) 2 1
    rw [hp 2, hp 1] at he
    change value f 2 0 z t = value f 1 0 z t at he
    rw [hnonzero 2 z t (by norm_num), hunit z t] at he
    have hpow : (2 : ℂ) ^ d = 1 :=
      mul_right_cancel₀ (havoid 1 0 0 one_ne_zero) (he.trans (one_mul _).symm)
    have hreal : (2 : ℝ) ^ d = 1 := by
      simpa [norm_pow] using congrArg (fun a : ℂ => ‖a‖) hpow
    exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hd.ne')) hreal
  · exact hnonzero x z t hx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨d, f, hd, hf, hline, havoid, ⟨y, z, t, hmeet⟩, hsmooth⟩
  have hplane := oma_plane f d hd hf havoid
  have hzero (z t : ℂ) : value f 0 0 z t = 0 := by
    simpa only [zero_pow hd.ne', zero_mul] using hplane 0 z t
  by_cases hd1 : d = 1
  · subst d
    apply hmeet
    have hsum : (![0, y, 0, t] : Fin 4 → ℂ) + ![0, 0, z, 0] = ![0, y, z, t] := by
      funext i
      fin_cases i <;> simp
    unfold value
    rw [← hsum, oma_eval_add f hf]
    change value f 0 y 0 t + value f 0 0 z 0 = 0
    rw [hline, hzero, add_zero]
  · let p : Fin 4 → ℂ := ![0, 0, 0, 1]
    have hp : p ≠ 0 := by
      intro h
      have he := congrFun h (3 : Fin 4)
      simp [p] at he
    obtain ⟨i, hi⟩ := hsmooth p hp (hline 0 1)
    apply hi
    have hpath (j : Fin 4) (s : ℂ) :
        p + s • Pi.single j 1 =
          ![if j = 0 then s else 0, if j = 1 then s else 0, if j = 2 then s else 0,
            1 + (if j = 3 then s else 0)] := by
      funext k
      fin_cases j <;> fin_cases k <;> simp [p, Pi.smul_apply, smul_eq_mul]
    have hgrad :
        (fun s : ℂ => MvPolynomial.eval (p + s • Pi.single i 1) f) =
          fun s => if i = 0 then s ^ d * value f 1 0 0 0 else 0 := by
      funext s
      rw [hpath]
      fin_cases i
      · simpa [value] using hplane s 0 1
      · simpa [value] using hline s 1
      · simpa [value] using hzero s 1
      · simpa [value] using hline 0 (1 + s)
    rw [hgrad]
    by_cases hi0 : i = 0
    · simp only [hi0, if_true]
      simp [zero_pow (by omega : d - 1 ≠ 0)]
    · simp [hi0]
