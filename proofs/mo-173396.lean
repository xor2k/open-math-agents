import OMAStatements.S_mo_173396

open scoped BigOperators Matrix
open Filter Set
open OMA.S_mo_173396

namespace Mo173396Counterexample

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ
private abbrev base : Matrix.GeneralLinearGroup (Fin 2) ℝ := 1

private def B (i : Fin 3) : Mat :=
  ![!![5, 0; 0, 5], !![3, -4; 4, 3], !![3, 4; -4, 3]] i

private lemma B_zero : B 0 = (5 : ℤ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.one_apply, Matrix.smul_apply]

private lemma B_det (i : Fin 3) : (B i).det = 25 := by
  fin_cases i <;> norm_num [B, Matrix.det_fin_two]

private lemma B_gram (i : Fin 3) : (B i).transpose * B i = (25 : ℤ) • (1 : Mat) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply]

private lemma B_cross (i j : Fin 3) (h : i ≠ j) :
    ¬ (25 : ℤ) ∣ ((B i).transpose * B j) 0 0 := by
  fin_cases i <;> fin_cases j <;> (first | contradiction | decide)

private def embed (x : Fin 3 × SL) : Mat := B x.1 * x.2.val

private lemma embed_det (x : Fin 3 × SL) : (embed x).det = 25 := by
  simp [embed, Matrix.det_mul, B_det]

private lemma embed_injective : Function.Injective embed := by
  rintro ⟨i,u⟩ ⟨j,v⟩ huv
  have hv : v.val * (v⁻¹).val = (1 : Mat) := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
      congrArg Subtype.val (mul_inv_cancel v)
  have hc : (B i).transpose * B j = (25 : ℤ) • (u.val * (v⁻¹).val) := by
    calc
      (B i).transpose * B j =
          (B i).transpose * (B j * v.val) * (v⁻¹).val := by
            simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
      _ = (B i).transpose * (B i * u.val) * (v⁻¹).val := by
            rw [show B i * u.val = B j * v.val from huv]
      _ = _ := by
            rw [← Matrix.mul_assoc ((B i).transpose) (B i), B_gram]
            simp only [Matrix.smul_mul, Matrix.one_mul]
  have hij : i = j := by
    by_contra h
    apply B_cross i j h
    refine ⟨(u.val * (v⁻¹).val) 0 0, ?_⟩
    rw [hc]
    rfl
  subst j
  have he : (25 : ℤ) • u.val = (25 : ℤ) • v.val := by
    have := congrArg (fun M => (B i).transpose * M) huv
    change (B i).transpose * (B i * u.val) = (B i).transpose * (B i * v.val) at this
    simpa only [← Matrix.mul_assoc, B_gram, Matrix.smul_mul, Matrix.one_mul] using this
  congr 1
  apply Subtype.ext
  ext k l
  have hkl := congrFun (congrFun he k) l
  change (25 : ℤ) * u.val k l = (25 : ℤ) * v.val k l at hkl
  omega

private def realMat (M : Mat) : Matrix (Fin 2) (Fin 2) ℝ := M.map (Int.cast : ℤ → ℝ)

private lemma realMat_gram (i : Fin 3) :
    (realMat (B i)).transpose * realMat (B i) =
      (25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [realMat, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply]

private lemma embed_gram (i : Fin 3) (u : SL) :
    (realMat (embed (i,u))).transpose * realMat (embed (i,u)) =
      (realMat u.val).transpose * ((25 : ℝ) • realMat u.val) := by
  change (realMat (B i * u.val)).transpose * realMat (B i * u.val) = _
  unfold realMat
  rw [Matrix.map_mul_intCast, Matrix.transpose_mul]
  change ((realMat u.val).transpose * (realMat (B i)).transpose) *
    (realMat (B i) * realMat u.val) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((realMat (B i)).transpose), realMat_gram]
  simp only [Matrix.smul_mul, Matrix.one_mul, realMat]

private lemma embed_dist (i : Fin 3) (u : SL) :
    symDistSq base (embed (i,u)) = symDistSq base (embed (0,u)) := by
  simp only [symDistSq, base, inv_one, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_mul, Matrix.mul_one, embed_det]
  change (1 / 4 : ℝ) * ∑ k : Fin 2, _ = _
  simp only [show ∀ M : Mat, M.map (Int.cast : ℤ → ℝ) = realMat M from fun _ => rfl,
    embed_gram]

private def a : Fin 2 → ℕ := fun _ => 1

private lemma diag_eq : diagPow 5 a = B 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagPow, a, B, Matrix.diagonal_apply]

private lemma scalar_image : doubleCoset 5 a = Set.range (fun u : SL => embed (0,u)) := by
  ext γ
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨u * v, ?_⟩
    simp only [diag_eq, embed, B_zero, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  · rintro ⟨u,rfl⟩
    exact ⟨1,u,by simp [embed, diag_eq, Matrix.SpecialLinearGroup.coe_one]⟩

private def b : Fin 2 → ℕ := ![2,0]

private lemma partitions :
    {x : Fin 2 → ℕ | Antitone x ∧ (∑ i, x i) = 2} = {a,b} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨hm,hs⟩
    have h := hm (show (0 : Fin 2) ≤ 1 by decide)
    by_cases h0 : x 1 = 0
    · right
      funext i
      fin_cases i <;> simp [b] <;> omega
    · left
      funext i
      fin_cases i <;> simp [a] <;> omega
  · rintro (rfl | rfl)
    · exact ⟨antitone_const, rfl⟩
    · constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          (first | decide | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim)
      · rfl

private lemma partition_count : partitionCount 2 2 = 2 := by
  unfold partitionCount
  rw [partitions]
  have h : a ≠ b := by
    intro he
    have := congrFun he 0
    norm_num [a,b] at this
  simp [h]

private def admissible (r : ℝ) : Set SL :=
  {u | symDistSq base (embed (0,u)) ≤ r ^ 2}

private def total (r : ℝ) : Set Mat :=
  {γ | γ ∈ gammaPm 2 5 2 ∧ symDistSq base γ ≤ r ^ 2}

private lemma double_count (r : ℝ) : doubleCosetBallCount base 5 a r = (admissible r).ncard := by
  unfold doubleCosetBallCount
  have he : {γ : Mat | γ ∈ doubleCoset 5 a ∧ symDistSq base γ ≤ r ^ 2} =
      (fun u : SL => embed (0,u)) '' admissible r := by
    ext γ
    simp only [scalar_image, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨u,rfl⟩,hu⟩
      exact ⟨u,hu,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,hu⟩
  rw [he]
  apply Set.ncard_image_of_injective
  intro u v huv
  exact congrArg Prod.snd (embed_injective huv)

private lemma embed_subset (r : ℝ) :
    embed '' ((Set.univ : Set (Fin 3)) ×ˢ admissible r) ⊆ total r := by
  rintro γ ⟨⟨i,u⟩,⟨_,hu⟩,rfl⟩
  change symDistSq base (embed (0,u)) ≤ r ^ 2 at hu
  refine ⟨?_, ?_⟩
  · change (embed (i,u)).det = (5 : ℤ) ^ 2
    exact embed_det (i,u)
  · simpa only [embed_dist i u] using hu

private lemma ratio_bound (r : ℝ) :
    (doubleCosetBallCount base 5 a r : ℝ) / (gammaPmBallCount base 5 2 r : ℝ) ≤ 1 / 3 := by
  change (doubleCosetBallCount base 5 a r : ℝ) / ((total r).ncard : ℝ) ≤ 1 / 3
  by_cases hz : (total r).ncard = 0
  · simp [hz]
  have hf : (total r).Finite := by
    by_contra h
    exact hz (Set.Infinite.ncard h)
  have hc := Set.ncard_le_ncard (embed_subset r) hf
  rw [Set.ncard_image_of_injective _ embed_injective, Set.ncard_prod] at hc
  have hthree : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  rw [hthree] at hc
  rw [double_count]
  have hpos : (0 : ℝ) < ((total r).ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hc' : (3 : ℝ) * ((admissible r).ncard : ℝ) ≤ ((total r).ncard : ℝ) := by
    exact_mod_cast hc
  apply (div_le_iff₀ hpos).2
  linarith

end Mo173396Counterexample

open Mo173396Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173396.main) := by
  intro h
  have ht := h 2 (by decide) 5 (by decide) 2 (by decide) base a antitone_const
    (by norm_num [a, Fin.sum_univ_two])
  rw [partition_count] at ht
  have hle := le_of_tendsto' ht ratio_bound
  norm_num at hle
