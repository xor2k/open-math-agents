import OMAStatements.S_mo_361073
import Mathlib

namespace OMA.P_mo_361073

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_361073

variable {n : ℕ}

lemma signAt_sq (p b : Bool) : signAt p b * signAt p b = 1 := by
  unfold signAt; split_ifs <;> norm_num

lemma signAt_norm (p b : Bool) : ‖signAt p b‖ ≤ 1 := by
  unfold signAt; split_ifs <;> simp

lemma obs_mul_apply (p : Bool) (i : Fin n) (A : Op n) (x y : Bits n) :
    (obs p i * A) x y = signAt p (x i) * A x y := by
  simp [obs, Matrix.diagonal_mul]

lemma mul_obs_apply (p : Bool) (i : Fin n) (A : Op n) (x y : Bits n) :
    (A * obs p i) x y = A x y * signAt p (y i) := by
  simp [obs, Matrix.mul_diagonal]

lemma diag_norm_le (v : Bits n → ℂ) (h : ∀ x, ‖v x‖ ≤ 1) :
    ‖(Matrix.diagonal v : Op n)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr h

lemma obs_norm (p : Bool) (i : Fin n) : ‖obs p i‖ ≤ 1 :=
  diag_norm_le _ (fun x => signAt_norm p (x i))

lemma unit_norm (U : Op n) (hU : U.conjTranspose = U) (h2 : U * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : Op n)‖ * ‖(1 : Op n)‖ = ‖(1 : Op n)‖ := by
    have h := CStarRing.norm_star_mul_self (x := (1 : Op n))
    rw [star_one, mul_one] at h
    exact h.symm
  have hUU : ‖U‖ * ‖U‖ = ‖(1 : Op n)‖ := by
    have h := CStarRing.norm_star_mul_self (x := U)
    rw [Matrix.star_eq_conjTranspose, hU, h2] at h
    exact h.symm
  have ha := norm_nonneg (1 : Op n)
  have hu := norm_nonneg U
  have ha1 : ‖(1 : Op n)‖ ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  by_contra hc
  push_neg at hc
  nlinarith

/-- the step of the pinching -/
noncomputable def pinch (p : Bool) (k : Fin n) (A : Op n) : Op n :=
  (1 / 2 : ℂ) • (A + obs p k * A * obs p k)

lemma pinch_apply (p : Bool) (k : Fin n) (A : Op n) (x y : Bits n) :
    pinch p k A x y = 1 / 2 * (A x y + signAt p (x k) * A x y * signAt p (y k)) := by
  simp [pinch, Matrix.smul_apply, Matrix.add_apply, mul_obs_apply, obs_mul_apply]

lemma half_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp

lemma pinch_dist (p : Bool) (k : Fin n) (A : Op n) (h : ‖A * obs p k - obs p k * A‖ ≤ 1) :
    ‖A - pinch p k A‖ ≤ 1 / 2 := by
  have e : A - pinch p k A = (1 / 2 : ℂ) • ((A * obs p k - obs p k * A) * obs p k) := by
    ext x y
    simp only [Matrix.sub_apply, pinch_apply, Matrix.smul_apply, mul_obs_apply, obs_mul_apply,
      smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * A x y) * signAt_sq p (y k)
  rw [e, norm_smul, half_norm]
  have h3 := norm_mul_le (A * obs p k - obs p k * A) (obs p k)
  have h4 := obs_norm p k
  have h5 := norm_nonneg (A * obs p k - obs p k * A)
  nlinarith

lemma pinch_comm (p : Bool) (k j : Fin n) (A : Op n) :
    pinch p k A * obs p j - obs p j * pinch p k A =
      (1 / 2 : ℂ) • ((A * obs p j - obs p j * A) +
        obs p k * (A * obs p j - obs p j * A) * obs p k) := by
  ext x y
  simp only [Matrix.sub_apply, pinch_apply, Matrix.smul_apply, mul_obs_apply, obs_mul_apply,
    smul_eq_mul, Matrix.add_apply]
  ring

lemma pinch_comm_norm (p : Bool) (k j : Fin n) (A : Op n) (h : ‖A * obs p j - obs p j * A‖ ≤ 1) :
    ‖pinch p k A * obs p j - obs p j * pinch p k A‖ ≤ 1 := by
  rw [pinch_comm, norm_smul, half_norm]
  set C := A * obs p j - obs p j * A
  have h1 := norm_add_le C (obs p k * C * obs p k)
  have h2 := norm_mul_le (obs p k * C) (obs p k)
  have h3 := norm_mul_le (obs p k) C
  have h4 := obs_norm p k
  have h5 := norm_nonneg C
  have h6 := norm_nonneg (obs p k * C)
  have h7 : ‖obs p k * C‖ ≤ ‖C‖ := by nlinarith
  have h8 : ‖obs p k * C * obs p k‖ ≤ ‖C‖ := by nlinarith
  linarith

lemma pinch_comm_self (p : Bool) (k : Fin n) (A : Op n) :
    pinch p k A * obs p k - obs p k * pinch p k A = 0 := by
  ext x y
  simp only [Matrix.sub_apply, pinch_apply, mul_obs_apply, obs_mul_apply, Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * signAt p (x k) * A x y * signAt_sq p (y k)
    - (1 / 2 : ℂ) * A x y * signAt p (y k) * signAt_sq p (x k)

lemma pinch_all (p : Bool) (M : Op n) (hM : ∀ i, ‖M * obs p i - obs p i * M‖ ≤ 1) :
    ∀ k : ℕ, k ≤ n → ∃ A : Op n, ‖M - A‖ ≤ (k : ℝ) / 2 ∧
      (∀ j, ‖A * obs p j - obs p j * A‖ ≤ 1) ∧
      ∀ j : Fin n, (j : ℕ) < k → A * obs p j - obs p j * A = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨M, by simp, hM, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨A, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨pinch p ⟨k, hk⟩ A, ?_, fun j => pinch_comm_norm p _ j A (h2 j), ?_⟩
    · have e : M - pinch p ⟨k, hk⟩ A = (M - A) + (A - pinch p ⟨k, hk⟩ A) := by abel
      rw [e]
      have h4 := norm_add_le (M - A) (A - pinch p ⟨k, hk⟩ A)
      have h5 := pinch_dist p ⟨k, hk⟩ A (h2 _)
      push_cast
      linarith
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · rw [pinch_comm, h3 j h]; simp
      · have : j = ⟨k, hk⟩ := Fin.ext h
        rw [this]
        exact pinch_comm_self p _ A

/-- the coordinate sign functions -/
def sgn (p : Bool) (i : Fin n) : Bits n → ℂ := fun x => signAt p (x i)

lemma delta_prod (p : Bool) (x y : Bits n) :
    (∏ i, (1 / 2 : ℂ) * (1 + signAt p (x i) * signAt p (y i))) = if y = x then 1 else 0 := by
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one
    intro i _
    rw [signAt_sq]; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold signAt
    cases hx : x i <;> cases hy : y i <;> cases p <;> simp_all <;> norm_num

lemma diag_mem (p : Bool) (f : Bits n → ℂ) :
    (Matrix.diagonal f : Op n) ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p)) := by
  set T := (Algebra.adjoin ℂ (Set.range (obs (n := n) p))).comap (Matrix.diagonalAlgHom ℂ) with hT
  have hs : ∀ i, sgn p i ∈ T := by
    intro i
    show Matrix.diagonalAlgHom ℂ (sgn p i) ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p))
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hf : f = ∑ x, f x • ∏ i, ((1 / 2 : ℂ) • (1 + signAt p (x i) • sgn p i)) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Finset.prod_apply, Pi.add_apply, Pi.one_apply, sgn, smul_eq_mul]
    simp_rw [delta_prod]
    simp
  have hmem : f ∈ T := by
    rw [hf]
    refine Subalgebra.sum_mem _ fun x _ => Subalgebra.smul_mem _ ?_ _
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.smul_mem _ (hs i) _)
  exact hmem

lemma mem_diag (p : Bool) (D : Op n) (hD : D ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p))) :
    ∃ d : Bits n → ℂ, D = Matrix.diagonal d := by
  have hle : Algebra.adjoin ℂ (Set.range (obs (n := n) p)) ≤ (Matrix.diagonalAlgHom ℂ).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨fun x => signAt p (x i), rfl⟩
  obtain ⟨d, hd⟩ := hle hD
  exact ⟨d, hd.symm⟩

lemma upper (p : Bool) (M : Op n) (hM : ∀ i, ‖M * obs p i - obs p i * M‖ ≤ 1) :
    Metric.infDist M (Algebra.adjoin ℂ (Set.range (obs (n := n) p)) : Set (Op n)) ≤ (n : ℝ) / 2 := by
  obtain ⟨A, h1, _, h3⟩ := pinch_all p M hM n le_rfl
  have hA : A = Matrix.diagonal (fun x => A x x) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Matrix.diagonal_apply_ne _ hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      have h := congrFun (congrFun (h3 i i.2) x) y
      simp only [Matrix.sub_apply, mul_obs_apply, obs_mul_apply, Matrix.zero_apply] at h
      have hne : signAt p (y i) - signAt p (x i) ≠ 0 := by
        unfold signAt
        cases hx : x i <;> cases hy : y i <;> cases p <;> simp_all <;> norm_num
      have h' : A x y * (signAt p (y i) - signAt p (x i)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact h0
      · exact absurd h0 hne
  have hmem : A ∈ (Algebra.adjoin ℂ (Set.range (obs (n := n) p)) : Set (Op n)) := by
    rw [hA]; exact diag_mem p _
  calc Metric.infDist M _ ≤ dist M A := Metric.infDist_le_dist_of_mem hmem
    _ = ‖M - A‖ := dist_eq_norm _ _
    _ ≤ (n : ℝ) / 2 := h1

/-- flip of one bit -/
def flip (j : Fin n) (x : Bits n) : Bits n := Function.update x j (!x j)

lemma flip_flip (j : Fin n) (x : Bits n) : flip j (flip j x) = x := by
  funext i
  unfold flip
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flip_symm (j : Fin n) (x y : Bits n) : y = flip j x ↔ x = flip j y := by
  constructor
  · rintro rfl; exact (flip_flip j x).symm
  · rintro rfl; exact (flip_flip j y).symm

/-- the bit flip matrices -/
def Xm (j : Fin n) : Op n := Matrix.of fun x y => if y = flip j x then 1 else 0

lemma Xm_apply (j : Fin n) (x y : Bits n) : Xm j x y = if y = flip j x then 1 else 0 := rfl

lemma Xm_herm (j : Fin n) : (Xm j).conjTranspose = Xm j := by
  ext x y
  rw [Matrix.conjTranspose_apply, Xm_apply, Xm_apply]
  by_cases h : y = flip j x
  · rw [if_pos h, if_pos ((flip_symm j x y).mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h ((flip_symm j x y).mpr h'))]; simp

lemma Xm_sq (j : Fin n) : Xm j * Xm j = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Xm_apply]
  rw [Finset.sum_eq_single (flip j x)]
  · rw [if_pos rfl, flip_flip, one_mul, Matrix.one_apply]
    by_cases h : x = y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · intro z _ hz
    rw [if_neg hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xm_norm (j : Fin n) : ‖Xm j‖ ≤ 1 := unit_norm _ (Xm_herm j) (Xm_sq j)

noncomputable def M0 (n : ℕ) : Op n := (1 / 2 : ℂ) • ∑ j, Xm j

lemma M0_apply (x y : Bits n) : M0 n x y = 1 / 2 * ∑ j, Xm j x y := by
  simp [M0, Matrix.smul_apply, Matrix.sum_apply]

lemma M0_herm : (M0 n).IsHermitian := by
  unfold Matrix.IsHermitian M0
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp [Xm_herm]

lemma signAt_not (p b : Bool) : signAt p (!b) = -signAt p b := by
  unfold signAt
  cases b <;> cases p <;> simp

lemma M0_comm (p : Bool) (i : Fin n) : M0 n * obs p i - obs p i * M0 n = -(obs p i * Xm i) := by
  ext x y
  simp only [Matrix.sub_apply, mul_obs_apply, obs_mul_apply, Matrix.neg_apply, M0_apply]
  have hs : ∑ j, Xm j x y * (signAt p (y i) - signAt p (x i)) =
      -(2 * (signAt p (x i) * Xm i x y)) := by
    rw [Finset.sum_eq_single i]
    · rw [Xm_apply]
      by_cases h : y = flip i x
      · rw [if_pos h, h]
        have : flip i x i = !x i := by simp [flip]
        rw [this, signAt_not]; ring
      · rw [if_neg h]; ring
    · intro j _ hj
      rw [Xm_apply]
      by_cases h : y = flip j x
      · have : y i = x i := by rw [h]; simp [flip, Function.update_of_ne (Ne.symm hj)]
        rw [this]; ring
      · rw [if_neg h]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : (∑ j, Xm j x y) * (signAt p (y i) - signAt p (x i)) =
      -(2 * (signAt p (x i) * Xm i x y)) := by
    rw [Finset.sum_mul]; exact hs
  linear_combination (1 / 2 : ℂ) * hs2

lemma M0_comm_norm (p : Bool) (i : Fin n) : ‖M0 n * obs p i - obs p i * M0 n‖ ≤ 1 := by
  rw [M0_comm, norm_neg]
  have h1 := norm_mul_le (obs p i) (Xm i)
  have h2 := obs_norm p i
  have h3 := Xm_norm i
  have h4 := norm_nonneg (obs p i)
  have h5 := norm_nonneg (Xm i)
  nlinarith

/-- parity sign -/
def eps (x : Bits n) : ℂ := ∏ i, (if x i then (-1 : ℂ) else 1)

lemma eps_sq (x : Bits n) : eps x * eps x = 1 := by
  unfold eps
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

lemma eps_flip (j : Fin n) (x : Bits n) : eps (flip j x) = -eps x := by
  unfold eps
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => if x i then (-1 : ℂ) else 1) (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if flip j x i then (-1 : ℂ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if x i then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have : flip j x i = x i := by simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this]
  rw [h1]
  have h2 : flip j x j = !x j := by simp [flip]
  rw [h2]
  cases x j <;> simp

lemma eps_norm (x : Bits n) : ‖eps x‖ ≤ 1 := by
  have h := congrArg norm (eps_sq x)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (eps x)]

lemma conj_apply (A : Op n) (x y : Bits n) :
    ((Matrix.diagonal eps : Op n) * A * (Matrix.diagonal eps : Op n)) x y =
      eps x * A x y * eps y := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma conj_eq (d : Bits n → ℂ) :
    (Matrix.diagonal eps : Op n) * (M0 n - Matrix.diagonal d) * (Matrix.diagonal eps : Op n) =
      -(M0 n + Matrix.diagonal d) := by
  ext x y
  rw [conj_apply]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, M0_apply]
  have h1 : ∀ j, eps x * Xm j x y * eps y = -Xm j x y := by
    intro j
    rw [Xm_apply]
    by_cases h : y = flip j x
    · rw [if_pos h, h, eps_flip]
      linear_combination -eps_sq x
    · rw [if_neg h]; ring
  have hs : eps x * (∑ j, Xm j x y) * eps y = -∑ j, Xm j x y := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => h1 j)
  have h2 : eps x * (Matrix.diagonal d : Op n) x y * eps y = (Matrix.diagonal d : Op n) x y := by
    by_cases hxy : x = y
    · subst hxy
      linear_combination ((Matrix.diagonal d : Op n) x x) * eps_sq x
    · rw [Matrix.diagonal_apply_ne _ hxy]; ring
  linear_combination (1 / 2 : ℂ) * hs - h2

/-- the matrix of ones -/
def JJ (n : ℕ) : Op n := Matrix.of fun _ _ => 1

lemma M0_JJ : M0 n * JJ n = ((n : ℂ) / 2) • JJ n := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [JJ, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, M0_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [Xm_apply]
  ring

lemma JJ_norm_pos : 0 < ‖JJ n‖ := by
  rw [norm_pos_iff]
  intro h
  have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp [JJ] at this

lemma lower (p : Bool) (D : Op n) (hD : D ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p))) :
    (n : ℝ) / 2 ≤ ‖M0 n - D‖ := by
  obtain ⟨d, rfl⟩ := mem_diag p D hD
  have hP : ‖(Matrix.diagonal eps : Op n)‖ ≤ 1 := diag_norm_le _ eps_norm
  have h1 : ‖M0 n + Matrix.diagonal d‖ ≤ ‖M0 n - Matrix.diagonal d‖ := by
    have e : M0 n + Matrix.diagonal d =
        -(Matrix.diagonal eps * (M0 n - Matrix.diagonal d) * Matrix.diagonal eps) := by
      rw [conj_eq, neg_neg]
    rw [e, norm_neg]
    have a1 := norm_mul_le (Matrix.diagonal eps * (M0 n - Matrix.diagonal d))
      (Matrix.diagonal eps : Op n)
    have a2 := norm_mul_le (Matrix.diagonal eps : Op n) (M0 n - Matrix.diagonal d)
    have a3 := norm_nonneg (M0 n - Matrix.diagonal d)
    have a4 := norm_nonneg (Matrix.diagonal eps * (M0 n - Matrix.diagonal d))
    have a5 : ‖Matrix.diagonal eps * (M0 n - Matrix.diagonal d)‖ ≤ ‖M0 n - Matrix.diagonal d‖ := by
      nlinarith
    nlinarith
  have h2 : (n : ℂ) • JJ n =
      (M0 n - Matrix.diagonal d) * JJ n + (M0 n + Matrix.diagonal d) * JJ n := by
    rw [← add_mul]
    have : M0 n - Matrix.diagonal d + (M0 n + Matrix.diagonal d) = (2 : ℂ) • M0 n := by
      rw [two_smul]; abel
    rw [this, smul_mul_assoc, M0_JJ, smul_smul]
    congr 1
    ring
  have h3 : ‖(n : ℂ) • JJ n‖ = (n : ℝ) * ‖JJ n‖ := by
    rw [norm_smul]; simp
  have h4 := norm_add_le ((M0 n - Matrix.diagonal d) * JJ n) ((M0 n + Matrix.diagonal d) * JJ n)
  rw [← h2, h3] at h4
  have h5 := norm_mul_le (M0 n - Matrix.diagonal d) (JJ n)
  have h6 := norm_mul_le (M0 n + Matrix.diagonal d) (JJ n)
  have hJ := JJ_norm_pos (n := n)
  have h7 : (n : ℝ) * ‖JJ n‖ ≤ 2 * ‖M0 n - Matrix.diagonal d‖ * ‖JJ n‖ := by nlinarith
  have h8 : (n : ℝ) ≤ 2 * ‖M0 n - Matrix.diagonal d‖ := le_of_mul_le_mul_right h7 hJ
  linarith

end OMA.P_mo_361073

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_361073.main := by
  intro n _ p
  constructor
  · refine ⟨OMA.P_mo_361073.M0 n, OMA.P_mo_361073.M0_herm, OMA.P_mo_361073.M0_comm_norm p, ?_⟩
    apply le_antisymm
    · have hne : (Algebra.adjoin ℂ (Set.range (OMA.S_mo_361073.obs (n := n) p)) :
          Set (OMA.S_mo_361073.Op n)).Nonempty := ⟨0, Subalgebra.zero_mem _⟩
      rw [Metric.le_infDist hne]
      intro D hD
      rw [dist_eq_norm]
      exact OMA.P_mo_361073.lower p D hD
    · exact OMA.P_mo_361073.upper p _ (OMA.P_mo_361073.M0_comm_norm p)
  · rintro d ⟨M, _, hM, rfl⟩
    exact OMA.P_mo_361073.upper p M hM
