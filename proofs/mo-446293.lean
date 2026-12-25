import OMAStatements.S_mo_446293

namespace OMA.P_mo_446293

open OMA.S_mo_446293 Matrix

section general
variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

/-- Open chains of matrices. -/
lemma chain {S : Type} [Fintype S] [DecidableEq S] (m : ℕ) (A : Fin m → Matrix S S K) (g : S → K) (a : S) :
    ∑ v : Fin m → S, (∏ i : Fin m, A i ((Fin.cons a v : Fin (m + 1) → S) i.castSucc)
      ((Fin.cons a v : Fin (m + 1) → S) i.succ)) * g ((Fin.cons a v : Fin (m + 1) → S) (Fin.last m)) =
      ((List.ofFn A).prod *ᵥ g) a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => S).sum_comp, Fintype.sum_prod_type, List.ofFn_succ,
      List.prod_cons, ← mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ih (fun i => A i.succ) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fin.prod_univ_succ, mul_assoc]
    rfl

/-- Closed chains of matrices are traces. -/
lemma closed {S : Type} [Fintype S] [DecidableEq S] (m : ℕ) (A : Fin (m + 1) → Matrix S S K) :
    ∑ v : Fin (m + 1) → S, ∏ i, A i (v i) (v (i + 1)) = (List.ofFn A).prod.trace := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => S).sum_comp, Fintype.sum_prod_type]
  have h : (List.ofFn A).prod = (List.ofFn fun i : Fin m => A i.castSucc).prod * A (Fin.last m) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rw [h, trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, mul_apply]
  refine Eq.trans ?_ (chain m (fun i => A i.castSucc) (fun x => A (Fin.last m) x a) a)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.coeSucc_eq_succ]; rfl
  · rw [Fin.last_add_one]; rfl

lemma conj_prod {S : Type} [Fintype S] [DecidableEq S] {X : Matrix S S K} {n : ℕ} {A B : Fin n → Matrix S S K}
    (h : ∀ i, A i * X = X * B i) : (List.ofFn A).prod * X = X * (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc,
      ih (fun i => h i.succ), ← mul_assoc, h 0, mul_assoc]

/-- The row-to-row transfer matrix, from the labels s below to the labels t above. -/
def tr (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z : K) :
    Matrix (Fin (n + 1) → V) (Fin (n + 1) → V) K :=
  fun s t => ∑ h : Fin (n + 1) → V, ∏ j, R (z / w j) (h (j + 1), t j) (h j, s j)

lemma torus_eq (R : K → Matrix (V × V) (V × V) K) {m n : ℕ} (z : Fin (m + 1) → K) (w : Fin (n + 1) → K) :
    torus R z w = (List.ofFn fun i => tr R w (z i)).prod.trace := by
  rw [← closed, torus, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [tr]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Two rows, as one closed chain of matrices on V x V. -/
def bb (R : K → Matrix (V × V) (V × V) K) (u u' : K) (s t : V) : Matrix (V × V) (V × V) K :=
  fun a b => ∑ x, R u (b.1, t) (a.1, x) * R u' (b.2, x) (a.2, s)
def cc (R : K → Matrix (V × V) (V × V) K) (u u' : K) (s t : V) : Matrix (V × V) (V × V) K :=
  fun a b => ∑ x, R u' (b.2, t) (a.2, x) * R u (b.1, x) (a.1, s)

lemma two (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z z' : K) (s t : Fin (n + 1) → V) :
    (tr R w z' * tr R w z) s t =
      (List.ofFn fun j => bb R (z / w j) (z' / w j) (s j) (t j)).prod.trace := by
  rw [← closed, ← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => V) (fun _ => V)).symm.sum_comp]
  simp only [bb, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm, mul_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [tr, Finset.sum_mul_sum, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm]; rfl

lemma two' (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z z' : K) (s t : Fin (n + 1) → V) :
    (tr R w z * tr R w z') s t =
      (List.ofFn fun j => cc R (z / w j) (z' / w j) (s j) (t j)).prod.trace := by
  rw [← closed, ← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => V) (fun _ => V)).symm.sum_comp]
  simp only [cc, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm, mul_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [tr, Finset.sum_mul_sum, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm]; rfl

lemma lhs1 (A B : Matrix (V × V) (V × V) K) (c c' t a b' x : V) :
    (r12 A * r13 B) (c, c', t) (a, b', x) = ∑ b, A (c, c') (b, b') * B (b, t) (a, x) := by
  rw [mul_apply]
  simp only [r12, r13, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b' (fun d _ hd => by simp [hd]) (by simp), Finset.sum_eq_single t
    (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp

lemma lhs (A B C : Matrix (V × V) (V × V) K) (c c' t a a' s : V) :
    (r12 A * r13 B * r23 C) (c, c', t) (a, a', s) =
      ∑ b', ∑ x, (∑ b, A (c, c') (b, b') * B (b, t) (a, x)) * C (b', x) (a', s) := by
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a
    (fun d _ hd => Finset.sum_eq_zero fun p _ => by simp [r23, hd]) (by simp), Fintype.sum_prod_type]
  simp only [lhs1, r23, if_true]

lemma rhs1 (B C : Matrix (V × V) (V × V) K) (c c' t b b' s : V) :
    (r23 C * r13 B) (c, c', t) (b, b', s) = ∑ x, C (c', t) (b', x) * B (c, x) (b, s) := by
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c
    (fun d _ hd => Finset.sum_eq_zero fun p _ => by simp [r23, Ne.symm hd]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single b' (fun d _ hd => Finset.sum_eq_zero fun p _ => by simp [r13, hd]) (by simp)]
  simp only [r13, r23, if_true]

lemma rhs (A B C : Matrix (V × V) (V × V) K) (c c' t a a' s : V) :
    (r23 C * r13 B * r12 A) (c, c', t) (a, a', s) =
      ∑ b, ∑ b', (∑ x, C (c', t) (b', x) * B (c, x) (b, s)) * A (b, b') (a, a') := by
  rw [mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single s (fun d _ hd => by simp [r12, hd]) (by simp), rhs1]
  simp only [r12, if_true]

lemma ybe_comp {R : K → Matrix (V × V) (V × V) K} (h : YangBaxter R) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (s t : V) : bb R (u * v) v s t * (R u)ᵀ = (R u)ᵀ * cc R (u * v) v s t := by
  ext ⟨a, a'⟩ ⟨c, c'⟩
  have := congrFun (congrFun (h u v hu hv) (c, c', t)) (a, a', s)
  rw [lhs, rhs] at this
  simp only [mul_apply, transpose_apply, bb, cc, Fintype.sum_prod_type]
  refine Eq.trans ?_ (this.trans ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [mul_comm]

lemma comm {R : K → Matrix (V × V) (V × V) K} (h : YangBaxter R) {n : ℕ} {w : Fin (n + 1) → K} (hw : ∀ j, w j ≠ 0)
    {z z' : K} (hz : z ≠ 0) (hz' : z' ≠ 0) (hu : IsUnit (R (z / z'))) :
    tr R w z' * tr R w z = tr R w z * tr R w z' := by
  ext s t
  rw [two, two']
  obtain ⟨X, hX⟩ := (isUnit_transpose _).2 hu
  have key := conj_prod (X := (R (z / z'))ᵀ)
    (A := fun j => bb R (z / w j) (z' / w j) (s j) (t j))
    (B := fun j => cc R (z / w j) (z' / w j) (s j) (t j)) (by
      intro j
      have := ybe_comp h (div_ne_zero hz hz') (div_ne_zero hz' (hw j)) (s j) (t j)
      rwa [div_mul_div_cancel₀ hz'] at this)
  rw [← hX] at key
  have key' := congrArg (· * ((X⁻¹ : (Matrix (V × V) (V × V) K)ˣ) : Matrix (V × V) (V × V) K)) key
  simp only [Units.mul_inv_cancel_right] at key'
  rw [key', Matrix.trace_units_conj]

lemma row {R : K → Matrix (V × V) (V × V) K} (h : YangBaxter R) {m n : ℕ} {z : Fin (m + 1) → K}
    {w : Fin (n + 1) → K} (hz : ∀ i, z i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hu : ∀ i i', i ≠ i' → IsUnit (R (z i / z i'))) (π : Equiv.Perm (Fin (m + 1))) :
    torus R (z ∘ π) w = torus R z w := by
  rw [torus_eq, torus_eq]
  congr 1
  refine List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm π fun i => tr R w (z i)) ?_
  rw [List.pairwise_ofFn]
  intro i j _
  by_cases hij : π i = π j
  · simp only [Function.comp, hij]; exact Commute.refl _
  · exact comm h hw (hz _) (hz _) (hu _ _ (Ne.symm hij))

/-- The R-matrix seen after exchanging horizontal and vertical lines. -/
def dual (R : K → Matrix (V × V) (V × V) K) (u : K) : Matrix (V × V) (V × V) K :=
  (R u⁻¹).submatrix Prod.swap Prod.swap

lemma torus_dual (R : K → Matrix (V × V) (V × V) K) {m n : ℕ} (z : Fin (m + 1) → K) (w : Fin (n + 1) → K) :
    torus R z w = torus (dual R) w z := by
  have e : ∀ F : (Fin (m + 1) → Fin (n + 1) → V) → K, ∑ h, F h = ∑ h : Fin (n + 1) → Fin (m + 1) → V, F fun i j => h j i :=
    fun F => ((Equiv.piComm fun (_ : Fin (n + 1)) (_ : Fin (m + 1)) => V).sum_comp F).symm
  rw [torus, e]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  simp [dual]

lemma ybe_dual {R : K → Matrix (V × V) (V × V) K} (h : YangBaxter R) : YangBaxter (dual R) := by
  intro z w hz hw
  have := h w⁻¹ z⁻¹ (inv_ne_zero hw) (inv_ne_zero hz)
  let f : V × V × V ≃ V × V × V :=
    ⟨fun s => (s.2.2, s.2.1, s.1), fun s => (s.2.2, s.2.1, s.1), fun _ => rfl, fun _ => rfl⟩
  have h12 : ∀ A : Matrix (V × V) (V × V) K, r12 (A.submatrix Prod.swap Prod.swap) = (r23 A).submatrix f f := fun _ => by
    ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩; simp [r12, r23, f]
  have h13 : ∀ A : Matrix (V × V) (V × V) K, r13 (A.submatrix Prod.swap Prod.swap) = (r13 A).submatrix f f := fun _ => by
    ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩; simp [r13, f]
  have h23 : ∀ A : Matrix (V × V) (V × V) K, r23 (A.submatrix Prod.swap Prod.swap) = (r12 A).submatrix f f := fun _ => by
    ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩; simp [r12, r23, f]
  simp only [dual, h12, h13, h23]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, _root_.mul_inv_rev, ← this]
end general

section sixv
variable {K : Type} [Field K]

set_option maxHeartbeats 1000000 in
lemma six_ybe (q : K) : YangBaxter (six q) := by
  intro z w _ _
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [lhs, rhs]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [Fin.sum_univ_two, six] <;> ring

lemma six_det (q z : K) : (six q z).det = (1 - q ^ 2 * z) ^ 3 * (q ^ 2 - z) := by
  rw [← det_submatrix_equiv_self (finProdFinEquiv (m := 2) (n := 2)).symm]
  have : (six q z).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm =
      !![1 - q ^ 2 * z, 0, 0, 0; 0, q * (1 - z), 1 - q ^ 2, 0; 0, z * (1 - q ^ 2), q * (1 - z), 0;
        0, 0, 0, 1 - q ^ 2 * z] := by
    ext i j
    change Fin 4 at i
    change Fin 4 at j
    fin_cases i <;> fin_cases j <;> simp [six, finProdFinEquiv, Fin.divNat, Fin.modNat]
  rw [this]
  change Matrix.det (n := Fin 4) _ = _
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma six_unit (q z : K) : IsUnit (six q z) ↔ z ≠ q ^ 2 ∧ q ^ 2 * z ≠ 1 := by
  rw [isUnit_iff_isUnit_det, six_det, isUnit_iff_ne_zero, mul_ne_zero_iff, pow_ne_zero_iff (by norm_num),
    sub_ne_zero, sub_ne_zero, and_comm, ne_comm, ne_comm (a := (1 : K))]

lemma six_one (q z w : K) : torus (six q) (fun _ : Fin (0 + 1) => z) (fun _ : Fin (0 + 1) => w) =
    2 * (1 + q) * (1 - q * (z / w)) := by
  have e : ∀ F : (Fin 1 → Fin 1 → Fin 2) → K, ∑ h, F h = ∑ a, F fun _ _ => a := by
    intro F
    rw [← (Equiv.funUnique (Fin 1) (Fin 1 → Fin 2)).symm.sum_comp,
      ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    rfl
  simp only [torus]
  rw [e]
  simp only [e]
  simp [six]
  ring
end sixv

theorem solution : type_of% @OMA.S_mo_446293.main := by
  refine ⟨?_, fun K _ q => ⟨six_ybe q, six_unit q⟩, fun K _ q z w => six_one q z w⟩
  intro K V _ _ _ R h m n z w hz hw hzz hww π ρ
  rw [row (w := w ∘ ρ) h hz (fun j => hw (ρ j)) hzz, torus_dual, row (ybe_dual h) hw hz ?_, ← torus_dual]
  intro j j' hj
  have := hww j' j (Ne.symm hj)
  rw [dual, inv_div]
  obtain ⟨X, hX⟩ := this
  rw [isUnit_iff_isUnit_det]
  change IsUnit ((R (w j' / w j)).submatrix (Equiv.prodComm V V) (Equiv.prodComm V V)).det
  rw [det_submatrix_equiv_self, ← isUnit_iff_isUnit_det, ← hX]
  exact X.isUnit

end OMA.P_mo_446293

theorem OMA.solution : type_of% @OMA.S_mo_446293.main := OMA.P_mo_446293.solution
