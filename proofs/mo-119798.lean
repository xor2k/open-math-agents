import OMAStatements.S_mo_119798
open OMA.S_mo_119798
open Matrix Polynomial BigOperators

lemma oma_track_count {g s b f : ℕ} (τ : LargeTrainTrack g s b f) : s ≤ 12 * g - 12 := by
  classical
  have hb (j : Fin b) : Fintype.card {h : HalfBranch s // τ.branch h = j} = 2 := by
    obtain ⟨h, hh⟩ := τ.branch_surjective j
    let k : {x : HalfBranch s // τ.branch x = j} :=
      ⟨τ.opposite h, ((τ.branch_eq_iff h (τ.opposite h)).2 (Or.inr rfl)).symm.trans hh⟩
    let l : {x : HalfBranch s // τ.branch x = j} := ⟨h, hh⟩
    let e : Bool → {x : HalfBranch s // τ.branch x = j} := fun a => if a then k else l
    have hkl : k ≠ l := fun he => τ.opposite_ne h (congrArg Subtype.val he)
    have he : Function.Bijective e := by
      constructor
      · intro a c hac
        cases a <;> cases c <;> simp_all [e]
      · intro a
        rcases (τ.branch_eq_iff h a.val).1 (hh.trans a.property.symm) with ha | ha
        · exact ⟨false, Subtype.ext ha⟩
        · exact ⟨true, Subtype.ext ha⟩
    simpa using (Fintype.card_congr (Equiv.ofBijective e he)).symm
  have hbs : 2 * b = 3 * s := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv τ.branch)
    simpa [Fintype.card_sigma, hb, Nat.mul_comm] using h
  let C := {h : HalfBranch s // (τ.opposite h).2 = 1}
  let e : C ≃ Fin s :=
    { toFun := fun h => (τ.opposite h.val).1
      invFun := fun i => ⟨τ.opposite (i, 1), by rw [τ.opposite_involution]⟩
      left_inv := by
        intro h
        apply Subtype.ext
        change τ.opposite ((τ.opposite h.val).1, 1) = h.val
        have eh : ((τ.opposite h.val).1, (1 : Fin 3)) = τ.opposite h.val := Prod.ext rfl h.property.symm
        rw [eh, τ.opposite_involution]
      right_inv := by intro i; change (τ.opposite (τ.opposite (i, 1))).1 = i; rw [τ.opposite_involution] }
  have hc : Fintype.card C = s := by simpa using Fintype.card_congr e
  let F : C → Fin f := fun h => τ.face h.val
  have hf (j : Fin f) : 3 ≤ Fintype.card {h : C // F h = j} := by
    let E : {h : C // F h = j} ≃ {h : HalfBranch s // τ.face h = j ∧ (τ.opposite h).2 = 1} :=
      { toFun := fun h => ⟨h.val.val, h.property, h.val.property⟩
        invFun := fun h => ⟨⟨h.val, h.property.2⟩, h.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr E]
    rw [Fintype.card_subtype]
    exact τ.cusp_count j
  have hfs : 3 * f ≤ s := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv F)
    rw [Fintype.card_sigma, hc] at h
    rw [← h]
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin f))) => hf j))
  have hi : (2 : ℤ) * b = 3 * s := by exact_mod_cast hbs
  have hj : (3 : ℤ) * f ≤ s := by exact_mod_cast hfs
  have he := τ.euler
  omega
lemma oma_gram_entry {g s b f : ℕ} (τ : LargeTrainTrack g s b f) (i k : Fin s) :
    |(switchMatrix τ * (switchMatrix τ).transpose) i k| ≤ 9 := by
  classical
  let d (i : Fin s) (j : Fin b) : ℝ :=
    (if τ.branch (i, 1) = j then 1 else 0) +
    (if τ.branch (i, 2) = j then 1 else 0) +
    (if τ.branch (i, 0) = j then 1 else 0)
  have hd (i : Fin s) (j : Fin b) : |switchMatrix τ i j| ≤ d i j ∧ d i j ≤ 3 := by
    unfold switchMatrix d
    split_ifs <;> norm_num
  have hs : ∑ j : Fin b, d i j = 3 := by
    simp [d, Finset.sum_add_distrib, Finset.sum_ite_eq']
    <;> norm_num
  rw [Matrix.mul_apply]
  calc
    |∑ j : Fin b, switchMatrix τ i j * (switchMatrix τ).transpose j k|
        ≤ ∑ j : Fin b, |switchMatrix τ i j * (switchMatrix τ).transpose j k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin b, d i j * 3 := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hd i j).1 ((hd k j).1.trans (hd k j).2) (abs_nonneg _) ((abs_nonneg _).trans (hd i j).1)
    _ = 9 := by rw [← Finset.sum_mul, hs]; norm_num

lemma oma_eigen_bound {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (hA : ∀ i j, |A i j| ≤ 9) (x : Fin s → ℝ) (hx : x ≠ 0) (t : ℝ)
    (ht : A *ᵥ x = t • x) : |t| ≤ 9 * s := by
  classical
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin s))
      (fun i => |x i|) ⟨j, Finset.mem_univ _⟩
  have hxi : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hxi
  have he := congrFun ht i
  change (∑ j, A i j * x j) = t * x i at he
  rw [← abs_mul, ← he]
  calc
    |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin s, 9 * |x i| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hi j hj) (abs_nonneg _) (by norm_num)
    _ = (9 * s) * |x i| := by simp; ring
lemma oma_root {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ)
    (hx : x ≠ 0) (t : ℝ) (he : A *ᵥ x = t • x) : A.charpoly.IsRoot t := by
  apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
  intro hu
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply hx
  apply hi
  change (algebraMap ℝ (Matrix (Fin s) (Fin s) ℝ) t - A) *ᵥ x = _ *ᵥ 0
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]

lemma oma_integral_product {s : ℕ} (a : Fin s → ℝ) (P : Polynomial ℤ)
    (hP : P.map (Int.castRingHom ℝ) = ∏ j, (X - C (a j))) :
    1 ≤ ∏ j ∈ Finset.univ.filter (fun j => a j ≠ 0), |a j| := by
  classical
  let S := (Finset.univ : Finset (Fin s)).filter (fun j => a j ≠ 0)
  let T := (Finset.univ : Finset (Fin s)).filter (fun j => ¬ a j ≠ 0)
  have ht : ∏ j ∈ T, (X - C (a j)) = (X : Polynomial ℝ) ^ T.card := by
    calc
      ∏ j ∈ T, (X - C (a j)) = ∏ _j ∈ T, (X : Polynomial ℝ) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : a j = 0 := by simpa [T] using hj
        simp [hj']
      _ = _ := by simp
  have hs : P.map (Int.castRingHom ℝ) = (∏ j ∈ S, (X - C (a j))) * X ^ T.card := by
    rw [hP, ← ht]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => a j ≠ 0) _).symm
  have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff T.card) hs
  change (P.map (Int.castRingHom ℝ)).coeff T.card = _ at hc
  have hcoef := Polynomial.coeff_mul_X_pow (∏ j ∈ S, (X - C (a j))) T.card 0
  rw [zero_add] at hcoef
  rw [Polynomial.coeff_map, hcoef] at hc
  change ((P.coeff T.card : ℤ) : ℝ) = _ at hc
  have hh : ((P.coeff T.card : ℤ) : ℝ) = ∏ j ∈ S, -a j := by
    rw [hc]
    change Polynomial.constantCoeff (∏ j ∈ S, (X - C (a j))) = _
    simp
  have hn : (P.coeff T.card : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hh
    exact (Finset.prod_ne_zero_iff.mpr (by intro j hj; simpa [S] using hj)) hh.symm
  have hz : (1 : ℤ) ≤ |P.coeff T.card| := by
    have := abs_pos.mpr hn
    omega
  have hr : (1 : ℝ) ≤ |((P.coeff T.card : ℤ) : ℝ)| := by exact_mod_cast hz
  simpa [hh, Finset.abs_prod, S] using hr
theorem OMA.solution : type_of% @OMA.S_mo_119798.main := by
  classical
  intro g s b f hg τ t ht x hx he
  let W : Matrix (Fin s) (Fin b) ℤ := fun i j =>
    (if τ.branch (i, 1) = j then 1 else 0) +
    (if τ.branch (i, 2) = j then 1 else 0) -
    (if τ.branch (i, 0) = j then 1 else 0)
  let Z := W * W.transpose
  let A := switchMatrix τ * (switchMatrix τ).transpose
  have hW : W.map (Int.castRingHom ℝ) = switchMatrix τ := by
    ext i j
    change ((W i j : ℤ) : ℝ) = switchMatrix τ i j
    unfold W switchMatrix
    split_ifs <;> norm_num
  have hZ : Z.map (Int.castRingHom ℝ) = A := by
    ext i j
    change ((∑ k : Fin b, W i k * W j k : ℤ) : ℝ) =
      ∑ k : Fin b, switchMatrix τ i k * switchMatrix τ j k
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [show (W i k : ℝ) = switchMatrix τ i k from congrFun (congrFun hW i) k,
      show (W j k : ℝ) = switchMatrix τ j k from congrFun (congrFun hW j) k]
  have hA : A.IsHermitian := by
    show A.conjTranspose = A
    simp [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  let a := hA.eigenvalues
  have hfact : A.charpoly = ∏ j, (X - C (a j)) := hA.charpoly_eq
  have hp : Z.charpoly.map (Int.castRingHom ℝ) = ∏ j, (X - C (a j)) := by
    rw [← Matrix.charpoly_map, hZ, hfact]
  have hb (j : Fin s) : |a j| ≤ 9 * s := by
    apply oma_eigen_bound A (oma_gram_entry τ) (hA.eigenvectorBasis j).ofLp _ _
      (hA.mulVec_eigenvectorBasis j)
    intro hz
    have hh : hA.eigenvectorBasis j = 0 := PiLp.ext (congrFun hz)
    exact hA.eigenvectorBasis.toBasis.ne_zero j hh
  have hr : A.charpoly.IsRoot t := oma_root A x hx t he
  rw [hfact, Polynomial.IsRoot, Polynomial.eval_prod] at hr
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
  have hit : a i = t := (sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using hi : t - a i = 0)).symm
  let n := 12 * g - 12
  let B : ℝ := ((9 * n : ℕ) : ℝ)
  have hn : s ≤ n := oma_track_count τ
  have hB : 1 ≤ B := by
    have : 1 ≤ 9 * n := by dsimp [n]; omega
    change (1 : ℝ) ≤ ((9 * n : ℕ) : ℝ)
    exact_mod_cast this
  have hBa (j : Fin s) : |a j| ≤ B := by
    apply (hb j).trans
    dsimp [B]
    push_cast
    gcongr
  let S := (Finset.univ : Finset (Fin s)).filter (fun j => a j ≠ 0)
  have hiS : i ∈ S := by simp [S, hit, ht.ne']
  have hcard : (S.erase i).card ≤ 12 * g - 13 := by
    have hs : S.card ≤ s := by simpa using Finset.card_le_univ S
    rw [Finset.card_erase_of_mem hiS]
    dsimp [n] at hn
    omega
  have hprod : ∏ j ∈ S.erase i, |a j| ≤ B ^ (12 * g - 13) := by
    calc
      ∏ j ∈ S.erase i, |a j| ≤ ∏ _j ∈ S.erase i, B :=
        Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hBa j)
      _ = B ^ (S.erase i).card := by simp
      _ ≤ _ := pow_le_pow_right₀ hB hcard
  have hl := oma_integral_product a Z.charpoly hp
  change 1 ≤ ∏ j ∈ S, |a j| at hl
  rw [← Finset.prod_erase_mul _ _ hiS, hit, abs_of_pos ht] at hl
  apply (div_le_iff₀ (by positivity : 0 < B ^ (12 * g - 13))).2
  exact hl.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hprod ht.le)
