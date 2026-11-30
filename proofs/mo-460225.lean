import OMAStatements.S_mo_460225
import Mathlib

/-!
Proof of mo-460225 (solution: the universal claim is false).

Counterexample: k = 4, n = 9, U = R^3 ⊗ R^3 (indexed by Fin 3 × Fin 3, reindexed to Fin 9) with
g ∈ SO(4) acting by A(g) ⊗ B(g), where A(g), B(g) are the matrices of X ↦ g X gᵀ on self-dual and
anti-self-dual skew 4 × 4 matrices (SO(4) → SO(3) × SO(3)). Its complexification is the (1,1)
representation, irreducible. σ = e0 ⊗ span(e0, e1), τ = (e1 ⊗ e2, e2 ⊗ e2)^⊥ (coordinatewise).
For each g pick c with B(g)_{2,0} c0 + B(g)_{2,1} c1 = 0, c ≠ 0, and v = e0 ⊗ (c0 e0 + c1 e1):
then (A ⊗ B) v = A e0 ⊗ B(c0 e0 + c1 e1) has zero coordinates at (1,2) and (2,2).

Parts: the geometry (for ANY 3 × 3 matrices A, B), finrank σ = 2, finrank τ = 7, σ ≤ τ, the
monoid homomorphisms (multiplicativity `act_mul` from `pres`), continuity, and the assembly.
`pres` (X ↦ h X hᵀ preserves the self-dual and the anti-self-dual skew matrices for h ∈ SO(4)):
K = h E hᵀ is skew, K Kᵀ = 1 and its Pfaffian is det h times that of E, which forces the same
duality type. `rho_irreducible`: the basis matrices themselves lie in SO(4) and act by sign
changes on one tensor factor, so an invariant subspace contains the coordinate projections of
its vectors; left and right multiplication by the quaternion (1 + i + j + k) / 2 permute the
coordinates of one factor cyclically.
-/

namespace OMA.P_mo_460225

open Matrix

noncomputable section

abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

/-- Self-dual skew matrices e12 + e34, e13 + e42, e14 + e23. -/
def Sd : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]]

/-- Anti-self-dual skew matrices e12 - e34, e13 - e42, e14 - e23. -/
def Ad : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

/-- Matrix of `X ↦ g X gᵀ` in the basis `E` (coefficients via the trace form; `|E a|^2 = 4`). -/
def act (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => (∑ i, ∑ j, E a i j * (g * E b * gᵀ) i j) / 4

lemma act_one (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) :
    act E 1 = 1 := by
  rcases hE with rfl | rfl <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [act, Sd, Ad, Fin.sum_univ_four] <;> norm_num

/-- Pfaffian of a 4 × 4 matrix (used for skew matrices). -/
def pf (K : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2

set_option maxHeartbeats 1000000 in
lemma pf_conj (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) (b : Fin 3)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : pf (M * E b * Mᵀ) = M.det * pf (E b) := by
  rcases hE with rfl | rfl <;> fin_cases b <;>
  · simp only [pf, Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_four,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    simp [Sd, Ad, Fin.succAbove, Fin.lt_def, Fin.sum_univ_succ]
    ring

/-- A skew matrix with `K Kᵀ = 1` and Pfaffian `ε = ±1` is self-dual or anti-self-dual. -/
lemma selfdual_of (K : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hsk : Kᵀ = -K) (hKK : K * Kᵀ = 1) (hpf : pf K = ε) :
    (∀ i, K i i = 0) ∧ (∀ i j, K j i = -K i j) ∧
      K 0 1 = ε * K 2 3 ∧ K 0 2 = -ε * K 1 3 ∧ K 0 3 = ε * K 1 2 := by
  have hs : ∀ i j, K j i = -K i j := fun i j => by
    have := congrFun (congrFun hsk i) j
    simpa using this
  have hd : ∀ i, K i i = 0 := fun i => by have := hs i i; linarith
  have r : ∀ i, ∑ j, K i j * K i j = 1 := fun i => by
    have := congrFun (congrFun hKK i) i
    simpa [Matrix.mul_apply] using this
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have r3 := r 3
  rw [Fin.sum_univ_four] at r0 r1 r2 r3
  rw [hd 0] at r0
  rw [hs 0 1, hd 1] at r1
  rw [hs 0 2, hs 1 2, hd 2] at r2
  rw [hs 0 3, hs 1 3, hs 2 3, hd 3] at r3
  simp only [pf] at hpf
  have hsum : (K 0 1 - ε * K 2 3) ^ 2 + (K 0 2 + ε * K 1 3) ^ 2 + (K 0 3 - ε * K 1 2) ^ 2 = 0 := by
    rcases hε with rfl | rfl
    · linear_combination (1 / 2) * (r0 + r1 + r2 + r3) - 2 * hpf
    · linear_combination (1 / 2) * (r0 + r1 + r2 + r3) + 2 * hpf
  have q1 := sq_nonneg (K 0 1 - ε * K 2 3)
  have q2 := sq_nonneg (K 0 2 + ε * K 1 3)
  have q3 := sq_nonneg (K 0 3 - ε * K 1 2)
  have z1 : K 0 1 - ε * K 2 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have z2 : K 0 2 + ε * K 1 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have z3 : K 0 3 - ε * K 1 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  exact ⟨hd, hs, by linarith, by linarith, by linarith⟩

lemma expand (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (hE : (E = Sd ∧ ε = 1) ∨ (E = Ad ∧ ε = -1)) (K : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ i, K i i = 0) (hs : ∀ i j, K j i = -K i j)
    (h1 : K 0 1 = ε * K 2 3) (h2 : K 0 2 = -ε * K 1 3) (h3 : K 0 3 = ε * K 1 2) :
    K = ∑ c, ((∑ i, ∑ j, E c i j * K i j) / 4) • E c := by
  have a0 := hd 0
  have a1 := hd 1
  have a2 := hd 2
  have a3 := hd 3
  have b01 := hs 0 1
  have b02 := hs 0 2
  have b03 := hs 0 3
  have b12 := hs 1 2
  have b13 := hs 1 3
  have b23 := hs 2 3
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Sd, Ad, Fin.sum_univ_four, Fin.sum_univ_three] <;> linarith

lemma basis_facts (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) (b : Fin 3) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ((E = Sd ∧ ε = 1) ∨ (E = Ad ∧ ε = -1)) ∧
      (E b)ᵀ = -(E b) ∧ E b * (E b)ᵀ = 1 ∧ pf (E b) = ε := by
  rcases hE with rfl | rfl
  · refine ⟨1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Sd]
    · fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Sd, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases b <;> simp [pf, Sd]
  · refine ⟨-1, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Ad]
    · fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Ad, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases b <;> simp [pf, Ad]

/-- `X ↦ h X hᵀ` maps the span of `E` (self-dual or anti-self-dual skew matrices) into itself
for `h ∈ SO(4)`: `K = h (E b) hᵀ` is skew with `K Kᵀ = 1` and Pfaffian `det h * pf (E b)`,
hence of the same duality type, and such matrices are expanded in the basis `E`. -/
lemma pres (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) (h : SO4) (b : Fin 3) :
    (h : Matrix (Fin 4) (Fin 4) ℝ) * E b * (h : Matrix (Fin 4) (Fin 4) ℝ)ᵀ =
      ∑ c, act E h c b • E c := by
  have hmem := h.2
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hmem
  have hHH : (h : Matrix (Fin 4) (Fin 4) ℝ) * (h : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hmem.1
  have hHH' : (h : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * (h : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
    mul_eq_one_comm.mp hHH
  have hdet : (h : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := hmem.2
  obtain ⟨ε, hε, hEε, hsk, hEE, hpfE⟩ := basis_facts E hE b
  generalize (h : Matrix (Fin 4) (Fin 4) ℝ) = H at hHH hHH' hdet ⊢
  have hsk' : (H * E b * Hᵀ)ᵀ = -(H * E b * Hᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsk, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hKK : (H * E b * Hᵀ) * (H * E b * Hᵀ)ᵀ = 1 := by
    calc (H * E b * Hᵀ) * (H * E b * Hᵀ)ᵀ = H * (E b * (Hᵀ * H) * (E b)ᵀ) * Hᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hHH', Matrix.mul_one, hEE, Matrix.mul_one, hHH]
  have hpf : pf (H * E b * Hᵀ) = ε := by rw [pf_conj E hE b H, hdet, one_mul, hpfE]
  obtain ⟨hd, hs, h1, h2, h3⟩ := selfdual_of _ ε hε hsk' hKK hpf
  exact expand E ε hEε _ hd hs h1 h2 h3

/-- Multiplicativity from `pres` (proved). -/
lemma act_mul (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) (g h : SO4) :
    act E ((g : Matrix (Fin 4) (Fin 4) ℝ) * (h : Matrix (Fin 4) (Fin 4) ℝ)) =
      act E g * act E h := by
  set G : Matrix (Fin 4) (Fin 4) ℝ := (g : Matrix (Fin 4) (Fin 4) ℝ) with hG
  set H : Matrix (Fin 4) (Fin 4) ℝ := (h : Matrix (Fin 4) (Fin 4) ℝ) with hH
  ext a b
  have key : (G * H) * E b * (G * H)ᵀ = ∑ c, act E H c b • (G * E c * Gᵀ) := by
    rw [Matrix.transpose_mul]
    have e1 : (G * H) * E b * (Hᵀ * Gᵀ) = G * (H * E b * Hᵀ) * Gᵀ := by
      simp only [Matrix.mul_assoc]
    rw [e1, pres E hE h b, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_apply]
  generalize act E H = X at key ⊢
  unfold act
  rw [key]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div,
    Finset.sum_mul]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl
    (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  ring

lemma selfDual_mul (g h : SO4) :
    act Sd ((g : Matrix (Fin 4) (Fin 4) ℝ) * h) = act Sd g * act Sd h :=
  act_mul Sd (Or.inl rfl) g h

lemma antiSelfDual_mul (g h : SO4) :
    act Ad ((g : Matrix (Fin 4) (Fin 4) ℝ) * h) = act Ad g * act Ad h :=
  act_mul Ad (Or.inr rfl) g h

def Ahom : SO4 →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun g := act Sd g
  map_one' := by simpa using act_one Sd (Or.inl rfl)
  map_mul' g h := by simpa using selfDual_mul g h

def Bhom : SO4 →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun g := act Ad g
  map_one' := by simpa using act_one Ad (Or.inr rfl)
  map_mul' g h := by simpa using antiSelfDual_mul g h

/-- The index equivalence. -/
abbrev e : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

/-- Tensor product of two 3 × 3 matrices, as a 9 × 9 matrix. -/
def tens (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.reindex e e (Matrix.kroneckerMap (· * ·) A B)

def rho : SO4 →* Matrix (Fin 9) (Fin 9) ℝ where
  toFun g := tens (Ahom g) (Bhom g)
  map_one' := by
    simp only [map_one, tens, Matrix.one_kronecker_one]
    simp
  map_mul' g h := by
    simp only [map_mul, tens]
    rw [Matrix.mul_kronecker_mul]
    exact map_mul (Matrix.reindexAlgEquiv ℝ ℝ e) _ _

lemma act_cont (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) : Continuous (act E) := by
  refine continuous_pi (fun a => continuous_pi (fun b => ?_))
  unfold act
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul continuous_const
  exact ((continuous_id.matrix_mul continuous_const).matrix_mul
    continuous_id.matrix_transpose).matrix_elem i j

lemma rho_continuous : Continuous rho := by
  show Continuous (fun g : SO4 => tens (act Sd (g : Matrix (Fin 4) (Fin 4) ℝ)) (act Ad g))
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  simp only [tens, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact (((act_cont Sd).comp continuous_subtype_val).matrix_elem _ _).mul
    (((act_cont Ad).comp continuous_subtype_val).matrix_elem _ _)

/-- The basis matrices are themselves elements of SO(4). -/
lemma E_mem (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hE : E = Sd ∨ E = Ad) (b : Fin 3) :
    E b ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨ε, hε, -, -, hEE, hpfE⟩ := basis_facts E hE b
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr hEE, ?_⟩
  have h := pf_conj E hE b (E b)
  rw [Matrix.mul_assoc, hEE, Matrix.mul_one, hpfE] at h
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h' : (E b).det * ε = 1 * ε := by linarith
  exact mul_right_cancel₀ hε0 h'

def sdEl (a : Fin 3) : SO4 := ⟨Sd a, E_mem Sd (Or.inl rfl) a⟩
def adEl (a : Fin 3) : SO4 := ⟨Ad a, E_mem Ad (Or.inr rfl) a⟩

/-- Left multiplication by the unit quaternion (1 + i + j + k) / 2. -/
def LcM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, -1/2, -1/2, -1/2; 1/2, 1/2, -1/2, 1/2; 1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, 1/2]

/-- Right multiplication by the unit quaternion (1 + i + j + k) / 2. -/
def RcM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, -1/2, -1/2, -1/2; 1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, 1/2; 1/2, 1/2, -1/2, 1/2]

lemma LcM_mem : LcM ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · have h := pf_conj Sd (Or.inl rfl) 0 LcM
    rw [show pf (Sd 0) = 1 by simp [pf, Sd], mul_one] at h
    rw [← h]
    simp [pf, Sd, LcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma RcM_mem : RcM ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · have h := pf_conj Sd (Or.inl rfl) 0 RcM
    rw [show pf (Sd 0) = 1 by simp [pf, Sd], mul_one] at h
    rw [← h]
    simp [pf, Sd, RcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

def LcEl : SO4 := ⟨LcM, LcM_mem⟩
def RcEl : SO4 := ⟨RcM, RcM_mem⟩

lemma act_Sd_Sd (a x x' : Fin 3) :
    act Sd (Sd a) x x' = if x' = x then (if x = a then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases x' <;>
    simp [act, Sd, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Ad_Sd (a x x' : Fin 3) : act Ad (Sd a) x x' = if x' = x then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases x' <;>
    simp [act, Sd, Ad, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Sd_Ad (a x x' : Fin 3) : act Sd (Ad a) x x' = if x' = x then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases x' <;>
    simp [act, Sd, Ad, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Ad_Ad (a x x' : Fin 3) :
    act Ad (Ad a) x x' = if x' = x then (if x = a then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases x' <;>
    simp [act, Ad, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Sd_Lc (x x' : Fin 3) : act Sd LcM x x' = if x' = ![2, 0, 1] x then 1 else 0 := by
  fin_cases x <;> fin_cases x' <;>
    simp [act, Sd, LcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Ad_Lc (x x' : Fin 3) : act Ad LcM x x' = if x' = x then 1 else 0 := by
  fin_cases x <;> fin_cases x' <;>
    simp [act, Ad, LcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Sd_Rc (x x' : Fin 3) : act Sd RcM x x' = if x' = x then 1 else 0 := by
  fin_cases x <;> fin_cases x' <;>
    simp [act, Sd, RcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma act_Ad_Rc (x x' : Fin 3) : act Ad RcM x x' = if x' = ![1, 2, 0] x then 1 else 0 := by
  fin_cases x <;> fin_cases x' <;>
    simp [act, Ad, RcM, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The complexified matrix of `rho g` in product coordinates. -/
lemma cplx_apply (g : SO4) (v : Fin 9 → ℂ) (x y : Fin 3) :
    Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v (e (x, y)) =
      ∑ x', ∑ y', ((act Sd (g : Matrix (Fin 4) (Fin 4) ℝ) x x' : ℝ) : ℂ) *
        ((act Ad (g : Matrix (Fin 4) (Fin 4) ℝ) y y' : ℝ) : ℂ) * v (e (x', y')) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  simp [rho, tens, Ahom, Bhom, Matrix.kroneckerMap_apply]

/-- Elements acting by monomial matrices on both factors. -/
lemma mono (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W)
    (g : SO4) (π ψ : Fin 3 → Fin 3) (s t : Fin 3 → ℝ)
    (hP : ∀ x x', act Sd (g : Matrix (Fin 4) (Fin 4) ℝ) x x' = if x' = π x then s x else 0)
    (hQ : ∀ y y', act Ad (g : Matrix (Fin 4) (Fin 4) ℝ) y y' = if y' = ψ y then t y else 0)
    (v : Fin 9 → ℂ) (hv : v ∈ W) :
    (fun i => ((s (e.symm i).1 : ℝ) : ℂ) * ((t (e.symm i).2 : ℝ) : ℂ) *
      v (e (π (e.symm i).1, ψ (e.symm i).2))) ∈ W := by
  have h := hW g v hv
  convert h using 1
  ext i
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  rw [cplx_apply]
  simp only [Equiv.symm_apply_apply, hP, hQ]
  rw [Finset.sum_eq_single (π x), Finset.sum_eq_single (ψ y)]
  all_goals first
    | (intro b _ hb; simp [hb])
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | simp

def D (x0 y0 : Fin 3) : Fin 9 → ℂ := fun j => if e.symm j = (x0, y0) then 1 else 0

lemma restr1 (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W)
    (a : Fin 3) (v : Fin 9 → ℂ) (hv : v ∈ W) :
    (fun i => if (e.symm i).1 = a then v i else 0) ∈ W := by
  have h := mono W hW (sdEl a) id id (fun x => if x = a then 1 else -1) (fun _ => 1)
    (fun x x' => act_Sd_Sd a x x') (fun y y' => act_Ad_Sd a y y') v hv
  have h2 := W.smul_mem (1 / 2 : ℂ) (W.add_mem hv h)
  convert h2 using 1
  ext i
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  by_cases hx : x = a
  · simp [hx]; ring
  · simp [hx]

lemma restr2 (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W)
    (b : Fin 3) (v : Fin 9 → ℂ) (hv : v ∈ W) :
    (fun i => if (e.symm i).2 = b then v i else 0) ∈ W := by
  have h := mono W hW (adEl b) id id (fun _ => 1) (fun y => if y = b then 1 else -1)
    (fun x x' => act_Sd_Ad b x x') (fun y y' => act_Ad_Ad b y y') v hv
  have h2 := W.smul_mem (1 / 2 : ℂ) (W.add_mem hv h)
  convert h2 using 1
  ext i
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  by_cases hy : y = b
  · simp [hy]; ring
  · simp [hy]

lemma shift1 (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W)
    (x0 y0 : Fin 3) (hD : D x0 y0 ∈ W) : D (x0 + 1) y0 ∈ W := by
  have h := mono W hW LcEl ![2, 0, 1] id (fun _ => 1) (fun _ => 1)
    (fun x x' => act_Sd_Lc x x') (fun y y' => act_Ad_Lc y y') (D x0 y0) hD
  convert h using 1
  ext i
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  have key : (x = x0 + 1) ↔ (![2, 0, 1] x = x0) :=
    (by decide : ∀ x x0 : Fin 3, (x = x0 + 1) ↔ (![2, 0, 1] x = x0)) x x0
  simp [D, key]

lemma shift2 (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W)
    (x0 y0 : Fin 3) (hD : D x0 y0 ∈ W) : D x0 (y0 + 2) ∈ W := by
  have h := mono W hW RcEl id ![1, 2, 0] (fun _ => 1) (fun _ => 1)
    (fun x x' => act_Sd_Rc x x') (fun y y' => act_Ad_Rc y y') (D x0 y0) hD
  convert h using 1
  ext i
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  have key : (y = y0 + 2) ↔ (![1, 2, 0] y = y0) :=
    (by decide : ∀ y y0 : Fin 3, (y = y0 + 2) ↔ (![1, 2, 0] y = y0)) y y0
  simp [D, key]

/-- The complexification of `rho` is irreducible. The basis matrices `Sd a`, `Ad b` lie in SO(4)
and act by sign changes on one tensor factor, so an invariant subspace contains the coordinate
projections of its vectors; two elements acting by cyclic permutations of one factor move one
basis vector to all the others. -/
lemma rho_irreducible : ∀ W : Submodule ℂ (Fin 9 → ℂ),
    (∀ (g : SO4) (v : Fin 9 → ℂ),
      v ∈ W → Matrix.mulVec (fun i j : Fin 9 => ((rho g i j : ℝ) : ℂ)) v ∈ W) →
    W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i0
  have h1 := restr1 W hW a v hv
  have h2 := restr2 W hW b _ h1
  have hD : D a b ∈ W := by
    have h3 := W.smul_mem (v (e (a, b)))⁻¹ h2
    convert h3 using 1
    ext i
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
    by_cases hx : x = a <;> by_cases hy : y = b <;> simp [D, hx, hy, hi0]
  have hall : ∀ x y, D x y ∈ W := by
    intro x y
    have hx := (by decide : ∀ x a : Fin 3, x = a ∨ x = a + 1 ∨ x = a + 1 + 1) x a
    have hy := (by decide : ∀ y b : Fin 3, y = b ∨ y = b + 2 ∨ y = b + 2 + 2) y b
    have hxb : D x b ∈ W := by
      rcases hx with h | h | h <;> rw [h]
      · exact hD
      · exact shift1 W hW _ _ hD
      · exact shift1 W hW _ _ (shift1 W hW _ _ hD)
    rcases hy with h | h | h <;> rw [h]
    · exact hxb
    · exact shift2 W hW _ _ hxb
    · exact shift2 W hW _ _ (shift2 W hW _ _ hxb)
  rw [eq_top_iff]
  intro u _
  rw [pi_eq_sum_univ u]
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective i
  convert hall x y using 1
  ext j
  have hiff : e (x, y) = j ↔ e.symm j = (x, y) := by
    rw [Equiv.symm_apply_eq]; exact eq_comm
  simp only [D, hiff]

/-- σ: coordinates supported on (0,0), (0,1). -/
def sigmaMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun c i := if i = e (0, 0) then c 0 else if i = e (0, 1) then c 1 else 0
  map_add' c d := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r c := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- τ: coordinates (1,2) and (2,2) vanish. -/
def tauMap : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := ![u (e (1, 2)), u (e (2, 2))]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

def sigma : Submodule ℝ (Fin 9 → ℝ) := LinearMap.range sigmaMap
def tau : Submodule ℝ (Fin 9 → ℝ) := LinearMap.ker tauMap

lemma sigmaMap_inj : Function.Injective sigmaMap := by
  intro c d h
  have h0 := congrFun h (e (0, 0))
  have h1 := congrFun h (e (0, 1))
  simp [sigmaMap] at h0 h1
  ext i; fin_cases i
  · exact h0
  · simpa using h1

lemma finrank_sigma : Module.finrank ℝ sigma = 2 := by
  unfold sigma
  rw [LinearMap.finrank_range_of_inj sigmaMap_inj]
  simp

lemma tauMap_surj : Function.Surjective tauMap := by
  intro c
  refine ⟨fun i => if i = e (1, 2) then c 0 else if i = e (2, 2) then c 1 else 0, ?_⟩
  ext i; fin_cases i <;> simp [tauMap]

lemma finrank_tau : Module.finrank ℝ tau = 9 - 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker tauMap
  rw [LinearMap.range_eq_top.2 tauMap_surj, finrank_top] at h
  simp at h
  unfold tau
  omega

lemma sigma_le_tau : sigma ≤ tau := by
  rintro u ⟨c, rfl⟩
  show tauMap (sigmaMap c) = 0
  ext i; fin_cases i <;> simp [tauMap, sigmaMap]

lemma tens_sigma_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 2 → ℝ) (x y : Fin 3) :
    Matrix.mulVec (tens A B) (sigmaMap c) (e (x, y)) =
      A x 0 * (B y 0 * c 0 + B y 1 * c 1) := by
  unfold tens
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.kroneckerMap_apply, sigmaMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp
  ring

/-- The geometry, for arbitrary `A`, `B`. -/
lemma geometry (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ v : Fin 9 → ℝ, v ∈ sigma ∧ v ≠ 0 ∧ Matrix.mulVec (tens A B) v ∈ tau := by
  by_cases hz : B 2 0 = 0 ∧ B 2 1 = 0
  · refine ⟨sigmaMap ![1, 0], ⟨_, rfl⟩, ?_, ?_⟩
    · intro h
      have := congrFun h (e (0, 0))
      simp [sigmaMap] at this
    · show tauMap _ = 0
      ext i; fin_cases i <;>
        simp [tauMap, tens_sigma_apply, hz.1, hz.2]
  · refine ⟨sigmaMap ![B 2 1, -B 2 0], ⟨_, rfl⟩, ?_, ?_⟩
    · intro h
      have h0 := congrFun h (e (0, 0))
      have h1 := congrFun h (e (0, 1))
      simp [sigmaMap] at h0 h1
      exact hz ⟨h1, h0⟩
    · show tauMap _ = 0
      ext i; fin_cases i <;>
        simp [tauMap, tens_sigma_apply] <;> ring_nf <;> simp

end

end OMA.P_mo_460225

theorem OMA.solution : type_of% @OMA.S_mo_460225.main := by
  intro h
  refine h 4 9 (by norm_num) (by norm_num) OMA.P_mo_460225.rho OMA.P_mo_460225.rho_continuous
    OMA.P_mo_460225.rho_irreducible
    ⟨OMA.P_mo_460225.sigma, OMA.P_mo_460225.tau, OMA.P_mo_460225.finrank_sigma,
      OMA.P_mo_460225.finrank_tau, OMA.P_mo_460225.sigma_le_tau, fun g => ?_⟩
  exact OMA.P_mo_460225.geometry _ _
