import OMAStatements.S_mo_432785

/-!
Averaging two orthogonal projections by taking the top `k` eigenvectors of their
weighted average. Using a sorted real spectral decomposition of `M = w • P + (1 - w) • Q`,
the weighted squared Frobenius distance reduces to a constant minus `2 * tr(M * S)`,
which is minimized over rank-`k` orthogonal projections by the Ky Fan maximum principle.
-/

namespace MO432785

open OMA.S_mo_432785
open Matrix

lemma exists_sorted_spectral_decomp {n : ℕ} (M : Mat n) (hMsym : M.transpose = M) :
    ∃ (U : Mat n) (ev : Fin n → ℝ),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ Antitone ev ∧
      U.transpose * M * U = Matrix.diagonal ev := by
  have hM : M.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMsym
  let U₀ : Mat n := (hM.eigenvectorUnitary : Mat n)
  have hU₀tU₀ : U₀.transpose * U₀ = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU₀U₀t : U₀ * U₀.transpose = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU₀diag : U₀.transpose * M * U₀ = Matrix.diagonal hM.eigenvalues := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.comp_def] using h
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let f : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let p : Fin n ≃ Fin n := f.trans e
  let U : Mat n := U₀.submatrix id p
  let ev : Fin n → ℝ := hM.eigenvalues ∘ p
  refine ⟨U, ev, ?_, ?_, ?_, ?_⟩
  · ext i j
    have h1 : (U.transpose * U) i j = (U₀.transpose * U₀) (p i) (p j) := by
      simp [U, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hU₀tU₀]
    simp [Matrix.one_apply, p.apply_eq_iff_eq]
  · ext i j
    have h1 : (U * U.transpose) i j = ∑ r : Fin n, U₀ i (p r) * U₀ j (p r) := by
      simp [U, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, Equiv.sum_comp p (fun r => U₀ i r * U₀ j r)]
    have h2 : (∑ r : Fin n, U₀ i r * U₀ j r) = (U₀ * U₀.transpose) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h2, hU₀U₀t]
  · intro i j hij
    dsimp [ev]
    rw [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues]
    have hpi : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm (p i) = f i := by
      dsimp [p, e]
      exact Equiv.symm_apply_apply _ _
    have hpj : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm (p j) = f j := by
      dsimp [p, e]
      exact Equiv.symm_apply_apply _ _
    rw [hpi, hpj]
    exact hM.eigenvalues₀_antitone (by simpa [f] using hij)
  · ext i j
    have h1 : (U.transpose * M * U) i j = (U₀.transpose * M * U₀) (p i) (p j) := by
      simp [U, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hU₀diag]
    simp [Matrix.diagonal_apply, p.apply_eq_iff_eq, ev]

lemma isProjection_topK {n k : ℕ} (U : Mat n) (hUtU : U.transpose * U = 1)
    (hk : k ≤ n) :
    IsProjection
      (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) * U.transpose) k := by
  classical
  let d : Fin n → ℝ := fun i => if i.val < k then (1 : ℝ) else 0
  let D : Mat n := Matrix.diagonal d
  let R : Mat n := U * D * U.transpose
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · have hDD : D * D = D := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      by_cases hi : i.val < k <;> simp [d, hi]
    calc
      R * R = U * D * (U.transpose * U) * D * U.transpose := by
        simp only [R, Matrix.mul_assoc]
      _ = U * (D * D) * U.transpose := by
        rw [hUtU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = R := by
        rw [hDD]
  · have hUdet : U.det ≠ 0 := by
      intro h0
      have hdet := congr_arg Matrix.det hUtU
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    have hUtdet : U.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hUdet
    have hr1 : R.rank = (U * D).rank :=
      Matrix.rank_mul_eq_left_of_det_ne_zero U.transpose (U * D) hUtdet
    have hr2 : (U * D).rank = D.rank :=
      Matrix.rank_mul_eq_right_of_det_ne_zero U D hUdet
    rw [hr1, hr2, Matrix.rank_diagonal]
    have eqv : Fin k ≃ {i : Fin n // d i ≠ 0} :=
      { toFun := fun m => ⟨⟨m.val, lt_of_lt_of_le m.isLt hk⟩, by simp [d, m.isLt]⟩
        invFun := fun i => ⟨i.1.val, by
          have hi := i.2
          by_contra hnot
          exact hi (if_neg hnot)⟩
        left_inv := fun m => by ext; rfl
        right_inv := fun i => by ext; rfl }
    rw [← Fintype.card_congr eqv, Fintype.card_fin]

lemma trace_eq_rank_of_isProjection {n k : ℕ} (S : Mat n) (hS : IsProjection S k) :
    S.trace = (k : ℝ) := by
  classical
  have hSherm : S.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1
  have heig01 : ∀ i : Fin n, hSherm.eigenvalues i = 0 ∨ hSherm.eigenvalues i = 1 := by
    intro i
    let v : Fin n → ℝ := ⇑(hSherm.eigenvectorBasis i)
    have hv : S *ᵥ v = (hSherm.eigenvalues i) • v := hSherm.mulVec_eigenvectorBasis i
    have hSSv : (S * S) *ᵥ v = (hSherm.eigenvalues i * hSherm.eigenvalues i) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [hS.2.1, hv] at hSSv
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hSherm.eigenvectorBasis.orthonormal.ne_zero i)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    have hcoord := congr_fun hSSv j
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hmul : hSherm.eigenvalues i * (hSherm.eigenvalues i - 1) * v j = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h01 | hv0
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact absurd hv0 hj
  have htr : S.trace = ∑ i : Fin n, hSherm.eigenvalues i := by
    simpa using hSherm.trace_eq_sum_eigenvalues
  rw [htr]
  have hsum : (∑ i : Fin n, hSherm.eigenvalues i) =
      ∑ i : Fin n, if hSherm.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases heig01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard : Fintype.card {i : Fin n // hSherm.eigenvalues i ≠ 0} = k := by
    rw [← hSherm.rank_eq_card_non_zero_eigs, hS.2.2]
  rw [hsum, Finset.sum_boole, ← Fintype.card_subtype, hcard]

lemma sqDistance_eq_of_isProjection {n k : ℕ} (A S : Mat n) (hS : IsProjection S k) :
    sqDistance A S = (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - 2 * (A * S).trace + (k : ℝ) := by
  have hAS : (∑ i : Fin n, ∑ j : Fin n, A i j * S i j) = (A * S).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : S j i = S i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS.1 i) j
    rw [hji]
  have hSS : (∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2) = (k : ℝ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2) = (S * S).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : S j i = S i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS.1 i) j
      rw [hji, sq]
    rw [h1, hS.2.1, trace_eq_rank_of_isProjection S hS]
  unfold sqDistance
  have hexp : (∑ i : Fin n, ∑ j : Fin n, (A i j - S i j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2)
        - 2 * (∑ i : Fin n, ∑ j : Fin n, A i j * S i j)
        + (∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  rw [hexp, hAS, hSS]

lemma cost_eq_sub_two_trace {n k : ℕ} (P Q S : Mat n) (w : ℝ) (hS : IsProjection S k) :
    cost P Q w S =
      (w * (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2)
        + (1 - w) * (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) + (k : ℝ))
      - 2 * ((w • P + (1 - w) • Q) * S).trace := by
  unfold cost
  rw [sqDistance_eq_of_isProjection P S hS, sqDistance_eq_of_isProjection Q S hS]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

lemma sum_mul_le_topK {n k : ℕ} (ev : Fin n → ℝ) (hAnti : Antitone ev) (hk : k ≤ n)
    (t : Fin n → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (htsum : (∑ i : Fin n, t i) = (k : ℝ)) :
    (∑ i : Fin n, ev i * t i) ≤ ∑ i : Fin n, ev i * (if i.val < k then (1 : ℝ) else 0) := by
  let d : Fin n → ℝ := fun i => if i.val < k then (1 : ℝ) else 0
  have hdsum : (∑ i : Fin n, d i) = (k : ℝ) := by
    have eqv : Fin k ≃ {i : Fin n // i.val < k} :=
      { toFun := fun m => ⟨⟨m.val, lt_of_lt_of_le m.isLt hk⟩, m.isLt⟩
        invFun := fun i => ⟨i.1.val, i.2⟩
        left_inv := fun m => by ext; rfl
        right_inv := fun i => by ext; rfl }
    have hcard : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
      rw [← Fintype.card_subtype, ← Fintype.card_congr eqv, Fintype.card_fin]
    simp [d, Finset.sum_boole, hcard]
  rcases hk.lt_or_eq with hk_lt | hkn
  · let c : ℝ := ev ⟨k, hk_lt⟩
    have hdiff : (∑ i : Fin n, ev i * d i) - (∑ i : Fin n, ev i * t i) =
        ∑ i : Fin n, (ev i - c) * (d i - t i) := by
      have hconst : (∑ i : Fin n, c * (d i - t i)) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hdsum, htsum, sub_self, mul_zero]
      have hterm : (∑ i : Fin n, (ev i - c) * (d i - t i)) =
          (∑ i : Fin n, (ev i * d i - ev i * t i)) - ∑ i : Fin n, c * (d i - t i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hterm, hconst, sub_zero, Finset.sum_sub_distrib]
    have hnonneg : 0 ≤ ∑ i : Fin n, (ev i - c) * (d i - t i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : i.val < k
      · have hle : i ≤ ⟨k, hk_lt⟩ := Nat.le_of_lt hi
        have hev : 0 ≤ ev i - c := sub_nonneg.mpr (hAnti hle)
        have hdt : 0 ≤ d i - t i := by
          simp only [d, hi, ↓reduceIte]
          exact sub_nonneg.mpr (ht1 i)
        exact mul_nonneg hev hdt
      · have hle : ⟨k, hk_lt⟩ ≤ i := Nat.le_of_not_lt hi
        have hev : ev i - c ≤ 0 := sub_nonpos.mpr (hAnti hle)
        have hdt : d i - t i ≤ 0 := by
          simp only [d, hi, ↓reduceIte, zero_sub]
          exact neg_nonpos.mpr (ht0 i)
        exact mul_nonneg_of_nonpos_of_nonpos hev hdt
    linarith
  · have hd1 : ∀ i : Fin n, d i = 1 := fun i => if_pos (hkn ▸ i.isLt)
    have hsum0 : (∑ i : Fin n, (1 - t i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, htsum, hkn, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - t i := fun i _ =>
      sub_nonneg.mpr (ht1 i)
    have hteq : ∀ i : Fin n, t i = d i := by
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
      rw [hd1 i]
      linarith
    refine le_of_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    change ev i * t i = ev i * d i
    rw [hteq i]

lemma trace_mul_le_of_isProjection {n k : ℕ} (U M S : Mat n) (ev : Fin n → ℝ)
    (hUtU : U.transpose * U = 1) (hUUt : U * U.transpose = 1) (hAnti : Antitone ev)
    (hDiag : U.transpose * M * U = Matrix.diagonal ev) (hk : k ≤ n)
    (hS : IsProjection S k) :
    (M * S).trace ≤
      (M * (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) * U.transpose)).trace := by
  let d : Fin n → ℝ := fun i => if i.val < k then (1 : ℝ) else 0
  let D : Mat n := Matrix.diagonal d
  let T : Mat n := U.transpose * S * U
  have hTsym : T.transpose = T := by
    simp [T, Matrix.transpose_mul, hS.1, Matrix.mul_assoc]
  have hTidem : T * T = T := by
    calc
      T * T = U.transpose * S * (U * U.transpose) * S * U := by
        simp only [T, Matrix.mul_assoc]
      _ = U.transpose * (S * S) * U := by
        rw [hUUt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = T := by
        rw [hS.2.1]
  have ht0 : ∀ i : Fin n, 0 ≤ T i i := by
    intro i
    have hdiag : T i i = (T * T) i i := by rw [hTidem]
    rw [hdiag, Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    have hji : T j i = T i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hTsym i) j
    rw [hji]
    exact mul_self_nonneg (T i j)
  have ht1 : ∀ i : Fin n, T i i ≤ 1 := by
    intro i
    let B : Mat n := 1 - T
    have hBsym : B.transpose = B := by
      simp [B, Matrix.transpose_sub, Matrix.transpose_one, hTsym]
    have hBidem : B * B = B := by
      simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hTidem]
      abel
    have hBnonneg : 0 ≤ B i i := by
      have hdiag : B i i = (B * B) i i := by rw [hBidem]
      rw [hdiag, Matrix.mul_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      have hji : B j i = B i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBsym i) j
      rw [hji]
      exact mul_self_nonneg (B i j)
    have hBi : B i i = 1 - T i i := by simp [B]
    linarith
  have htsum : (∑ i : Fin n, T i i) = (k : ℝ) := by
    have htr : (∑ i : Fin n, T i i) = T.trace := rfl
    rw [htr]
    have hcyc : T.trace = ((U * U.transpose) * S).trace := by
      dsimp [T]
      rw [Matrix.trace_mul_comm (U.transpose * S) U, ← Matrix.mul_assoc]
    rw [hcyc, hUUt, Matrix.one_mul, trace_eq_rank_of_isProjection S hS]
  have hMS : (M * S).trace = ∑ i : Fin n, ev i * T i i := by
    have hSrec : S = U * T * U.transpose := by
      calc
        S = (U * U.transpose) * S * (U * U.transpose) := by
          rw [hUUt, Matrix.one_mul, Matrix.mul_one]
        _ = U * T * U.transpose := by
          simp only [T, Matrix.mul_assoc]
    rw [hSrec]
    have hcyc : (M * (U * T * U.transpose)).trace = (U.transpose * M * U * T).trace := by
      calc
        (M * (U * T * U.transpose)).trace = (U.transpose * (M * (U * T))).trace := by
          rw [← Matrix.mul_assoc M (U * T) U.transpose, Matrix.trace_mul_comm]
        _ = (U.transpose * M * U * T).trace := by
          simp only [Matrix.mul_assoc]
    rw [hcyc, hDiag]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hMR : (M * (U * D * U.transpose)).trace = ∑ i : Fin n, ev i * d i := by
    have hcyc : (M * (U * D * U.transpose)).trace = (U.transpose * M * U * D).trace := by
      calc
        (M * (U * D * U.transpose)).trace = (U.transpose * (M * (U * D))).trace := by
          rw [← Matrix.mul_assoc M (U * D) U.transpose, Matrix.trace_mul_comm]
        _ = (U.transpose * M * U * D).trace := by
          simp only [Matrix.mul_assoc]
    rw [hcyc, hDiag]
    simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have _ := hUtU
  rw [hMS, hMR]
  exact sum_mul_le_topK ev hAnti hk (fun i => T i i) ht0 ht1 htsum

end MO432785

theorem OMA.solution : type_of% @OMA.S_mo_432785.main := by
  intro n k a b P Q w hk hw0 hw1 hP hQ
  let M : OMA.S_mo_432785.Mat n := w • P + (1 - w) • Q
  have hMsym : M.transpose = M := by
    simp [M, Matrix.transpose_add, Matrix.transpose_smul, hP.1, hQ.1]
  obtain ⟨U, ev, hUtU, hUUt, hAnti, hDiag⟩ := MO432785.exists_sorted_spectral_decomp M hMsym
  refine ⟨U, ev, hUtU, hUUt, hAnti, hDiag, ?_⟩
  let R : OMA.S_mo_432785.Mat n :=
    U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) * U.transpose
  have hRproj : OMA.S_mo_432785.IsProjection R k :=
    MO432785.isProjection_topK U hUtU hk
  refine ⟨hRproj, ?_⟩
  intro S hS
  rw [MO432785.cost_eq_sub_two_trace P Q R w hRproj,
    MO432785.cost_eq_sub_two_trace P Q S w hS]
  have htr : (M * S).trace ≤ (M * R).trace :=
    MO432785.trace_mul_le_of_isProjection U M S ev hUtU hUUt hAnti hDiag hk hS
  change _ - 2 * (M * R).trace ≤ _ - 2 * (M * S).trace
  linarith
