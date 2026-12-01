import OMAStatements.S_mo_38698

open scoped Matrix.Norms.Frobenius
open OMA.S_mo_38698
open Finset Equiv

namespace OMA.StandardCancellation

private noncomputable def energy {I : Type*} [Fintype I] (f : I → ℂ) : ℝ :=
  ∑ i, ‖f i‖ ^ 2

private lemma norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp_rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

private lemma energy_matrix {n : ℕ} (A : Mat n) :
    energy (fun x : Fin n × Fin n => A x.1 x.2) = ‖A‖ ^ 2 := by
  rw [norm_sq, energy, Fintype.sum_prod_type]

private lemma energy_prod {k : ℕ} {I : Type*} [Fintype I] (f : Fin k → I → ℂ) :
    energy (fun x : Fin k → I => ∏ i, f i (x i)) = ∏ i, energy (f i) := by
  unfold energy
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun (i : Fin k) (j : I) => ‖f i j‖ ^ 2)).symm

-- adapted from `OMAMV.hadamard` in MeanValueProblem.mean_value_problem_of_roots_same_norm.lean
private lemma hadamard {n : ℕ} (M : Mat n) :
    ‖M.det‖ ≤ ∏ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℂ (Fin n))‖ := by
  classical
  set f : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (M i) with hf
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  have h1 : e.toBasis.det f = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have h2 : e.toBasis.det f = e.toBasis.det b * b.toBasis.det f := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      ← OrthonormalBasis.coe_toBasis b, Module.Basis.toMatrix_mul_toMatrix]
  rw [← h1, h2, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis, one_mul,
    InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  exact (norm_inner_le_norm _ _).trans (by simp [hf])

/-- Alternation in the selected factors gives a determinant for each tuple of matrix entries. -/
private noncomputable def detTensor {k n : ℕ} (X : Fin k → Mat n)
    (x : Fin k → Fin n × Fin n) : ℂ :=
  (Matrix.of fun i j => X i (x j).1 (x j).2).det

private lemma detTensor_energy {k n : ℕ} (X : Fin k → Mat n)
    (hX : ∀ i, ‖X i‖ ≤ 1) : energy (detTensor X) ≤ (k : ℝ) ^ k := by
  classical
  have hpoint (x : Fin k → Fin n × Fin n) :
      ‖detTensor X x‖ ^ 2 ≤ ∏ j : Fin k, ∑ i : Fin k, ‖X i (x j).1 (x j).2‖ ^ 2 := by
    have h := hadamard (Matrix.of fun i j => X i (x j).1 (x j).2).transpose
    rw [Matrix.det_transpose] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa (disch := positivity) only [detTensor, ← Finset.prod_pow, EuclideanSpace.norm_eq,
      WithLp.ofLp_toLp, Matrix.transpose_apply, Matrix.of_apply, Real.sq_sqrt] using hsq
  calc
    energy (detTensor X) ≤ ∑ x : Fin k → Fin n × Fin n,
        ∏ j : Fin k, ∑ i : Fin k, ‖X i (x j).1 (x j).2‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = (∑ i : Fin k, ‖X i‖ ^ 2) ^ k := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin n × Fin n) =>
        ∑ i : Fin k, ‖X i a.1 a.2‖ ^ 2)]
      have hsum : (∑ a : Fin n × Fin n, ∑ i : Fin k, ‖X i a.1 a.2‖ ^ 2) =
          ∑ i : Fin k, ‖X i‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => energy_matrix (X i)
      simp [hsum]
    _ ≤ (k : ℝ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        ∑ i : Fin k, ‖X i‖ ^ 2 ≤ ∑ _ : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hX i) 2
        _ = k := by simp

private def weave {I : Type*} (k : ℕ) (p q : I) (z : Fin k → I × I)
    (i : Fin (k + 1)) : I × I :=
  (Fin.cases p (fun j => (z j).2) i, Fin.lastCases q (fun j => (z j).1) i)

private def weaveEquiv (I : Type*) (k : ℕ) :
    (I × I) × (Fin k → I × I) ≃ (Fin (k + 1) → I × I) where
  toFun x := weave k x.1.1 x.1.2 x.2
  invFun x := (((x 0).1, (x (Fin.last k)).2),
    fun j => ((x j.castSucc).2, (x j.succ).1))
  left_inv := by
    rintro ⟨⟨p,q⟩,z⟩
    simp [weave]
  right_inv := by
    intro x
    funext i
    apply Prod.ext
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [weave]
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [weave]

/-- Contract the entry tensor against the intervening factors. -/
private noncomputable def contract {k n : ℕ} (B : Fin k → Mat n)
    (T : (Fin (k + 1) → Fin n × Fin n) → ℂ) : Mat n :=
  Matrix.of fun p q => ∑ z : Fin k → Fin n × Fin n,
    (∏ i, B i (z i).1 (z i).2) * T (weave k p q z)

private lemma contract_bound {k n : ℕ} (B : Fin k → Mat n) (hB : ∀ i, ‖B i‖ ≤ 1)
    (T : (Fin (k + 1) → Fin n × Fin n) → ℂ) :
    ‖contract B T‖ ^ 2 ≤ energy T := by
  let f (z : Fin k → Fin n × Fin n) := ∏ i, B i (z i).1 (z i).2
  have hf : energy f ≤ 1 := by
    dsimp only [f]
    rw [energy_prod (fun (i : Fin k) (a : Fin n × Fin n) => B i a.1 a.2)]
    simp_rw [energy_matrix]
    calc
      _ ≤ ∏ _ : Fin k, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => sq_nonneg _)
        (fun i _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)
      _ = _ := by simp
  have hc (p q : Fin n) :
      ‖contract B T p q‖ ^ 2 ≤ ∑ z : Fin k → Fin n × Fin n, ‖T (weave k p q z)‖ ^ 2 := by
    change ‖∑ z, f z * T (weave k p q z)‖ ^ 2 ≤ _
    calc
      _ ≤ (∑ z, ‖f z‖ * ‖T (weave k p q z)‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_mul] using norm_sum_le univ (fun z => f z * T (weave k p q z))
      _ ≤ energy f * ∑ z, ‖T (weave k p q z)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq univ _ _
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hf
  rw [norm_sq]
  refine (Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hc p q))).trans_eq ?_
  rw [energy, ← (weaveEquiv (Fin n) k).sum_comp (fun x => ‖T x‖ ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private lemma sum_cons {I : Type*} [Fintype I] {R : Type*} [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k + 1) → I) → R) :
    (∑ z, f z) = ∑ a : I, ∑ z : Fin k → I, f (Fin.cons a z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => I)).sum_comp f, Fintype.sum_prod_type]
  rfl

private lemma weave_zero {I : Type*} (p q : I) (z : Fin 0 → I × I) :
    weave 0 p q z 0 = (p, q) := by
  have h : (0 : Fin 1) = Fin.last 0 := rfl
  apply Prod.ext
  · simp only [weave, Fin.cases_zero]
  · change Fin.lastCases q (fun j => (z j).1) 0 = q
    rw [h, Fin.lastCases_last]

private lemma weave_cons {I : Type*} (k : ℕ) (p q : I) (a : I × I) (z : Fin k → I × I) :
    weave (k + 1) p q (Fin.cons a z) = Fin.cons (p, a.1) (weave k a.2 q z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    apply Prod.ext
    · simp [weave]
    · simp only [weave, Fin.cons_zero]
      rw [h, Fin.lastCases_castSucc, Fin.cons_zero]
  · rw [Fin.cons_succ]
    apply Prod.ext
    · refine Fin.cases ?_ (fun l => ?_) j <;>
        simp only [weave, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [weave, Fin.succ_last]
      · simp only [weave, Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.cons_succ]

private noncomputable def interleave {n : ℕ} :
    (k : ℕ) → (Fin (k + 1) → Mat n) → (Fin k → Mat n) → Mat n
  | 0, X, _ => X 0
  | k + 1, X, B => X 0 * (B 0 * interleave k (X ∘ Fin.succ) (B ∘ Fin.succ))

private lemma contract_prod {n : ℕ} (k : ℕ) (X : Fin (k + 1) → Mat n) (B : Fin k → Mat n) :
    contract B (fun x => ∏ i, X i (x i).1 (x i).2) = interleave k X B := by
  induction k with
  | zero =>
    ext p q
    simp [interleave, contract, weave_zero]
  | succ k ih =>
    ext p q
    simp only [contract, Matrix.of_apply, interleave, Matrix.mul_apply, Finset.mul_sum]
    rw [sum_cons, Fintype.sum_prod_type]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, weave_cons]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have he := congrArg (fun M : Mat n => M l q) (ih (X ∘ Fin.succ) (B ∘ Fin.succ))
    simp only [contract, Matrix.of_apply, Function.comp_apply] at he
    rw [← he, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fin.prod_univ_succ (fun i : Fin (k + 1) =>
      X i.succ (weave k l q z i).1 (weave k l q z i).2)]
    ring

private def permSign {r : ℕ} (σ : Equiv.Perm (Fin r)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

private lemma permSign_mul {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    permSign (σ * τ) = permSign σ * permSign τ := by
  simp [permSign, Equiv.Perm.sign_mul]

private lemma norm_permSign {r : ℕ} (σ : Equiv.Perm (Fin r)) : ‖permSign σ‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]

private lemma contract_det {k n : ℕ} (X : Fin (k + 1) → Mat n) (B : Fin k → Mat n) :
    contract B (detTensor X) =
    ∑ τ : Equiv.Perm (Fin (k + 1)), permSign τ • interleave k (X ∘ τ) B := by
  classical
  simp_rw [← contract_prod]
  ext p q
  simp only [contract, Matrix.of_apply, detTensor, Matrix.det_apply', Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Function.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun z _ => ?_
  unfold permSign
  ring

private def evenSlot {k : ℕ} (i : Fin (k + 1)) : Fin (2 * k + 1) :=
  ⟨2 * i.val, by omega⟩

private def oddSlot {k : ℕ} (i : Fin k) : Fin (2 * k + 1) :=
  ⟨2 * i.val + 1, by omega⟩

private lemma evenSlot_injective (k : ℕ) : Function.Injective (evenSlot (k := k)) := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  simp only [evenSlot] at hv
  omega

private lemma interleave_eq_prod {n : ℕ} (k : ℕ) (F : Fin (2 * k + 1) → Mat n) :
    interleave k (F ∘ evenSlot) (F ∘ oddSlot) = (List.ofFn F).prod := by
  induction k with
  | zero =>
    simp [interleave, List.ofFn_succ, evenSlot]
  | succ k ih =>
    rw [interleave, List.ofFn_succ, List.ofFn_succ]
    simp only [List.prod_cons, Function.comp_apply]
    have he (i : Fin (k + 1)) : evenSlot i.succ = (evenSlot i).succ.succ := by
      apply Fin.ext
      simp [evenSlot, Fin.val_succ]
      omega
    have ho (i : Fin k) : oddSlot i.succ = (oddSlot i).succ.succ := by
      apply Fin.ext
      simp [oddSlot, Fin.val_succ]
      omega
    have he0 : evenSlot (0 : Fin (k + 2)) = 0 := rfl
    have ho0 : oddSlot (0 : Fin (k + 1)) = (0 : Fin (2 * k + 2)).succ := rfl
    simp only [he0, ho0]
    congr 1
    congr 1
    refine Eq.trans ?_ (ih (fun (i : Fin (2 * k + 1)) => F i.succ.succ))
    simp only [Function.comp_def, he, ho]

private def selected (k l : ℕ) (i : Fin (k + 1)) : Fin (2 * k + 1 + l) :=
  (evenSlot i).castAdd l

private lemma selected_injective (k l : ℕ) : Function.Injective (selected k l) := by
  intro i j h
  apply evenSlot_injective k
  apply Fin.ext
  exact congrArg (fun x : Fin (2 * k + 1 + l) => x.val) h

private noncomputable def extendEven {k l : ℕ} (τ : Perm (Fin (k + 1))) :
    Perm (Fin (2 * k + 1 + l)) :=
  τ.extendDomain (Equiv.ofInjective (selected k l) (selected_injective k l))

private lemma sign_extendEven {k l : ℕ} (τ : Perm (Fin (k + 1))) :
    permSign (extendEven (l := l) τ) = permSign τ := by
  simp [extendEven, permSign, Equiv.Perm.sign_extendDomain]

private lemma extendEven_selected {k l : ℕ} (τ : Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    extendEven (l := l) τ (selected k l i) = selected k l (τ i) := by
  let e := Equiv.ofInjective (selected k l) (selected_injective k l)
  change τ.extendDomain e (e i).val = (e (τ i)).val
  rw [Equiv.Perm.extendDomain_apply_subtype τ e (e i).property]
  exact congrArg (fun j => (e (τ j)).val) (e.symm_apply_apply i)

private lemma extendEven_odd {k l : ℕ} (τ : Perm (Fin (k + 1))) (i : Fin k) :
    extendEven (l := l) τ ((oddSlot i).castAdd l) = (oddSlot i).castAdd l := by
  unfold extendEven
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨j, h⟩
  have hv := congrArg Fin.val h
  change 2 * j.val = 2 * i.val + 1 at hv
  omega

private lemma extendEven_tail {k l : ℕ} (τ : Perm (Fin (k + 1))) (i : Fin l) :
    extendEven (l := l) τ (Fin.natAdd (2 * k + 1) i) = Fin.natAdd (2 * k + 1) i := by
  unfold extendEven
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨j, h⟩
  have hv := congrArg Fin.val h
  change 2 * j.val = 2 * k + 1 + i.val at hv
  have hj := j.isLt
  omega

private noncomputable def word {r n : ℕ} (A : Fin r → Mat n) (σ : Perm (Fin r)) : Mat n :=
  (List.ofFn fun i => A (σ i)).prod

private lemma word_extendEven {k l n : ℕ} (A : Fin (2 * k + 1 + l) → Mat n)
    (σ : Perm (Fin (2 * k + 1 + l))) (τ : Perm (Fin (k + 1))) :
    word A (σ * extendEven τ) =
      interleave k (fun i => A (σ (selected k l (τ i))))
        (fun i => A (σ ((oddSlot i).castAdd l))) *
      (List.ofFn fun i : Fin l => A (σ (Fin.natAdd (2 * k + 1) i))).prod := by
  rw [word, List.ofFn_add, List.prod_append]
  simp only [Equiv.Perm.mul_apply, extendEven_tail]
  congr 1
  let F : Fin (2 * k + 1) → Mat n := fun i => A (σ (extendEven τ (i.castAdd l)))
  change (List.ofFn F).prod = _
  rw [← interleave_eq_prod k F]
  congr 1
  · funext i
    exact congrArg (fun j => A (σ j)) (extendEven_selected τ i)
  · funext i
    exact congrArg (fun j => A (σ j)) (extendEven_odd τ i)

private lemma norm_mul_list_prod_le {n : ℕ} (L : List (Mat n))
    (hL : ∀ X ∈ L, ‖X‖ ≤ 1) (M : Mat n) : ‖M * L.prod‖ ≤ ‖M‖ := by
  induction L generalizing M with
  | nil => simp
  | cons X L ih =>
    rw [List.prod_cons, ← mul_assoc]
    refine (ih (fun Y hy => hL Y (List.mem_cons_of_mem X hy)) (M * X)).trans ?_
    exact (Matrix.frobenius_norm_mul M X).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hL X List.mem_cons_self))

private lemma local_average {k l n : ℕ} (A : Fin (2 * k + 1 + l) → Mat n)
    (hA : ∀ i, ‖A i‖ ≤ 1) (σ : Perm (Fin (2 * k + 1 + l))) :
    ‖∑ τ : Perm (Fin (k + 1)), permSign τ • word A (σ * extendEven τ)‖ ≤
      Real.sqrt ((k + 1 : ℝ) ^ (k + 1)) := by
  let X : Fin (k + 1) → Mat n := fun i => A (σ (selected k l i))
  let B : Fin k → Mat n := fun i => A (σ ((oddSlot i).castAdd l))
  let L := List.ofFn fun i : Fin l => A (σ (Fin.natAdd (2 * k + 1) i))
  have hL : ∀ M ∈ L, ‖M‖ ≤ 1 := by
    intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact hA _
  have he (τ : Perm (Fin (k + 1))) : word A (σ * extendEven τ) =
      interleave k (X ∘ τ) B * L.prod := word_extendEven A σ τ
  simp_rw [he, ← smul_mul_assoc, ← Finset.sum_mul, ← contract_det]
  refine (norm_mul_list_prod_le L hL _).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  apply (contract_bound B (fun i => hA _) (detTensor X)).trans
  simpa only [Nat.cast_succ] using detTensor_energy X (fun i => hA _)

/-- Averaging over permutations of the selected positions preserves the full signed average. -/
private lemma norm_of_average {r m n : ℕ} (A : Fin r → Mat n)
    (g : Perm (Fin m) → Perm (Fin r)) (hg : ∀ τ, permSign (g τ) = permSign τ) (K : ℝ)
    (h : ∀ σ : Perm (Fin r), ‖∑ τ : Perm (Fin m), permSign τ • word A (σ * g τ)‖ ≤ K) :
    ‖normalizedStandard A‖ ≤ K / (m.factorial : ℝ) := by
  let S : Mat n := ∑ σ : Perm (Fin r), permSign σ • word A σ
  have hsum :
      (∑ σ : Perm (Fin r), permSign σ •
        ∑ τ : Perm (Fin m), permSign τ • word A (σ * g τ)) = (m.factorial : ℂ) • S := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner (τ : Perm (Fin m)) :
        (∑ σ : Perm (Fin r), (permSign σ * permSign τ) • word A (σ * g τ)) = S := by
      have he := Equiv.sum_comp (Equiv.mulRight (g τ)) (fun σ => permSign σ • word A σ)
      change (∑ σ : Perm (Fin r), permSign (σ * g τ) • word A (σ * g τ)) = S at he
      simpa only [permSign_mul, hg] using he
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hnorm : (m.factorial : ℝ) * ‖S‖ ≤ (r.factorial : ℝ) * K := by
    calc
      _ = ‖(m.factorial : ℂ) • S‖ := by rw [norm_smul, Complex.norm_natCast]
      _ ≤ ∑ σ : Perm (Fin r), ‖permSign σ •
          ∑ τ : Perm (Fin m), permSign τ • word A (σ * g τ)‖ := by
        rw [← hsum]
        exact norm_sum_le _ _
      _ ≤ ∑ _ : Perm (Fin r), K := by
        refine Finset.sum_le_sum fun σ _ => ?_
        simpa only [norm_smul, norm_permSign, one_mul] using h σ
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  calc
    ‖normalizedStandard A‖ = ‖S‖ / (r.factorial : ℝ) := by
      change ‖(r.factorial : ℂ)⁻¹ • S‖ = _
      rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
      simpa only [mul_comm ‖S‖, mul_comm K] using hnorm)

private lemma standard_bound {k l n : ℕ} (A : Fin (2 * k + 1 + l) → Mat n)
    (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖normalizedStandard A‖ ≤ Real.sqrt ((k + 1 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) :=
  norm_of_average A extendEven sign_extendEven _ (local_average A hA)

private lemma eventually_factorial (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Real.sqrt ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ δ ^ (2 * m) := by
  have ht := (Real.summable_pow_div_factorial (Real.exp 1 / δ ^ 4)).tendsto_atTop_zero
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  refine ⟨m₀, fun m hm => ?_⟩
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  have hq : Real.exp (m : ℝ) / (m.factorial : ℝ) ≤ (δ ^ 4) ^ m := by
    have h := (div_le_iff₀ hf).1 (hm₀ m hm).le
    rw [div_pow, ← hexp, one_mul] at h
    apply (div_le_iff₀ hf).2
    exact ((div_le_iff₀ (by positivity : 0 < (δ ^ 4) ^ m)).1 h).trans_eq (mul_comm _ _)
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, show 2 * m * 2 = 4 * m by omega, pow_mul]
  calc
    _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) / (m.factorial : ℝ) := by
      rw [div_div, pow_two]
    _ ≤ Real.exp (m : ℝ) / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) _) hf.le
    _ ≤ _ := hq

end OMA.StandardCancellation

open OMA.StandardCancellation in
theorem OMA.solution : type_of% @OMA.S_mo_38698.main := by
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨m₀, hm₀⟩ := eventually_factorial δ hδ
  refine ⟨2 * max m₀ 1, fun r hr => ?_⟩
  have hrpos : 0 < r := by omega
  obtain ⟨k, l, hl, hr'⟩ : ∃ k l : ℕ, l < 2 ∧ r = 2 * k + 1 + l := by
    refine ⟨(r - 1) / 2, (r - 1) % 2, Nat.mod_lt _ (by decide), ?_⟩
    have := Nat.div_add_mod (r - 1) 2
    omega
  subst r
  intro n A hA
  calc
    ‖normalizedStandard A‖ ≤
        Real.sqrt ((k + 1 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) := standard_bound A hA
    _ ≤ δ ^ (2 * (k + 1)) := by
      simpa only [Nat.cast_succ] using hm₀ (k + 1) (by omega)
    _ ≤ δ ^ (2 * k + 1 + l) := pow_le_pow_of_le_one hδ.le hδ₁ (by omega)
    _ ≤ ε ^ (2 * k + 1 + l) := pow_le_pow_left₀ hδ.le hδε _
