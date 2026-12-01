import OMAStatements.S_mo_234405

/-!
Sharp rank bounds between the two matricizations `M (i, j) (k, l)` and
`N (i, k) (j, l)` of a 4-tensor on `Fin n` over an `RCLike` field `K`.
Zero rank agrees; for every `1 ≤ R1 ≤ n^2`, a diagonal-plus-sparse
perturbation gives `rank M = R1` and diagonally dominant `N` of rank `n^2`;
rank-1 `N` corresponds via Kronecker-product rank to factorizations
`R1 = a * b` with `1 ≤ a, b ≤ n`; and in the non-product case `q * n + s`,
a sum of two rank-1 `N` terms yields `rank M = R1` and `rank N = 2`.
-/

open OMA.S_mo_234405

private lemma mat_rank_eq_zero_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    ext p q
    have hq : A.mulVecLin (Pi.single q 1) p = 0 := by
      rw [h]
      simp
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hq
  · rintro rfl
    exact Matrix.rank_zero

private lemma rank_le_card_of_range_le_span {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (T : Finset (ι → K))
    (h : LinearMap.range A.mulVecLin ≤ Submodule.span K (T : Set (ι → K))) :
    A.rank ≤ T.card := by
  rw [Matrix.rank]
  calc
    Module.finrank K (LinearMap.range A.mulVecLin)
        ≤ Module.finrank K (Submodule.span K (T : Set (ι → K))) := Submodule.finrank_mono h
    _ ≤ T.card := by simpa using (finrank_span_le_card (R := K) (s := (T : Set (ι → K))))

private lemma rank_eq_card_of_injective {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (hinj : Function.Injective A.mulVecLin) :
    A.rank = Fintype.card ι := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

private lemma rank_eq_one_exists_outer {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (hA : A.rank = 1) :
    ∃ u w : ι → K, A = fun p q => u p * w q := by
  rw [Matrix.rank, finrank_eq_one_iff'] at hA
  obtain ⟨v, _, hv⟩ := hA
  let u : ι → K := v.1
  have hcol : ∀ q : ι, ∃ c : K, c • u = A.mulVec (Pi.single q 1) := by
    intro q
    obtain ⟨c, hc⟩ := hv ⟨A.mulVec (Pi.single q 1), ⟨Pi.single q 1, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose w hw using hcol
  refine ⟨u, w, ?_⟩
  ext p q
  have hp := congrFun (hw q) p
  simpa [u, Matrix.mulVec_single, mul_comm] using hp.symm

private def kron {n : ℕ} {K : Type*} [Mul K] (A B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  fun p q => A p.1 q.1 * B p.2 q.2

private lemma kron_mul {n : ℕ} {K : Type*} [CommSemiring K]
    (A B C D : Matrix (Fin n) (Fin n) K) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma kron_one {n : ℕ} {K : Type*} [CommSemiring K] :
    kron (1 : Matrix (Fin n) (Fin n) K) 1 = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h1 : i = k <;> by_cases h2 : j = l <;>
    simp [kron, Matrix.one_apply, Prod.ext_iff, h1, h2]

private lemma kron_isUnit {n : ℕ} {K : Type*} [CommRing K]
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (kron A B) := by
  obtain ⟨uA, rfl⟩ := hA
  obtain ⟨uB, rfl⟩ := hB
  refine ⟨⟨kron uA.1 uB.1, kron uA⁻¹.1 uB⁻¹.1, ?_, ?_⟩, rfl⟩
  · rw [kron_mul, uA.mul_inv, uB.mul_inv, kron_one]
  · rw [kron_mul, uA.inv_mul, uB.inv_mul, kron_one]

private lemma kron_diagonal {n : ℕ} {K : Type*} [CommSemiring K]
    (d₁ d₂ : Fin n → K) :
    kron (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun p => d₁ p.1 * d₂ p.2) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h1 : i = k <;> by_cases h2 : j = l <;>
    simp [kron, Matrix.diagonal, Prod.ext_iff, h1, h2]

private lemma fromBlocks_submatrix_eq_diagonal {m : Type*} {r : ℕ} {K : Type*} [CommSemiring K]
    [Fintype m] [DecidableEq m] (e : m ≃ Fin r ⊕ Fin (Fintype.card m - r)) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0).submatrix e e =
      Matrix.diagonal (fun i => if (e i).isLeft then (1 : K) else 0) := by
  ext i j
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b =>
      have hab : a = b ↔ i = j := by
        rw [← Sum.inl.inj_iff, ← hi, ← hj, e.apply_eq_iff_eq]
      simp [Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal, hi, hj, hab]
    | inr b =>
      have hij : i ≠ j := by
        intro h
        rw [h, hj] at hi
        cases hi
      simp [Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.diagonal, hi, hj, hij]
  | inr a =>
    cases hj : e j with
    | inl b =>
      have hij : i ≠ j := by
        intro h
        rw [h, hj] at hi
        cases hi
      simp [Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.diagonal, hi, hj, hij]
    | inr b =>
      simp [Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.diagonal, hi, hj]

private lemma rank_kron_eq {n : ℕ} {K : Type*} [Field K]
    (U W : Matrix (Fin n) (Fin n) K) :
    (kron U W).rank = U.rank * W.rank := by
  classical
  obtain ⟨P₁, Q₁, e₁, hP₁, hQ₁, hU_nf⟩ := Matrix.exists_rank_normal_form U
  obtain ⟨P₂, Q₂, e₂, hP₂, hQ₂, hW_nf⟩ := Matrix.exists_rank_normal_form W
  have hP_det : IsUnit (kron P₁ P₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (kron_isUnit hP₁ hP₂)
  have hQ_det : IsUnit (kron Q₁ Q₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (kron_isUnit hQ₁ hQ₂)
  have h_rank_eq : (kron U W).rank = (kron (P₁ * U * Q₁) (P₂ * W * Q₂)).rank := by
    calc
      (kron U W).rank
          = (kron P₁ P₂ * kron U W).rank :=
            (Matrix.rank_mul_eq_right_of_isUnit_det (kron P₁ P₂) (kron U W) hP_det).symm
      _ = (kron P₁ P₂ * kron U W * kron Q₁ Q₂).rank :=
            (Matrix.rank_mul_eq_left_of_isUnit_det (kron Q₁ Q₂) (kron P₁ P₂ * kron U W) hQ_det).symm
      _ = (kron (P₁ * U * Q₁) (P₂ * W * Q₂)).rank := by
            rw [kron_mul, kron_mul]
  rw [h_rank_eq, hU_nf, hW_nf, fromBlocks_submatrix_eq_diagonal, fromBlocks_submatrix_eq_diagonal,
    kron_diagonal, Matrix.rank_diagonal]
  have h_card : Fintype.card {p : Fin n × Fin n //
      (if (e₁ p.1).isLeft then (1 : K) else 0) * (if (e₂ p.2).isLeft then (1 : K) else 0) ≠ 0} =
      U.rank * W.rank := by
    let eqv : {p : Fin n × Fin n //
        (if (e₁ p.1).isLeft then (1 : K) else 0) * (if (e₂ p.2).isLeft then (1 : K) else 0) ≠ 0} ≃
        Fin U.rank × Fin W.rank :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
          have hi : (e₁ i).isLeft = true := by
            by_contra h
            simp [h] at hij
          have hj : (e₂ j).isLeft = true := by
            by_contra h
            simp [h] at hij
          ((e₁ i).getLeft hi, (e₂ j).getLeft hj)
        invFun := fun ⟨a, b⟩ =>
          ⟨(e₁.symm (Sum.inl a), e₂.symm (Sum.inl b)), by simp⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
          ext <;> simp
        right_inv := fun ⟨a, b⟩ => by
          ext <;> simp }
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h_card

private lemma clause0 {K : Type*} [RCLike K] {n : ℕ}
    (t : Fin n → Fin n → Fin n → Fin n → K) :
    (matM t).rank = 0 ↔ (matN t).rank = 0 := by
  rw [mat_rank_eq_zero_iff, mat_rank_eq_zero_iff]
  constructor
  · intro h
    ext ⟨i, k⟩ ⟨j, l⟩
    have h0 := congrFun (congrFun h (i, j)) (k, l)
    simpa [matM, matN] using h0
  · intro h
    ext ⟨i, j⟩ ⟨k, l⟩
    have h0 := congrFun (congrFun h (i, k)) (j, l)
    simpa [matM, matN] using h0

private lemma clause1 {K : Type*} [RCLike K] {n : ℕ} (hn : 1 ≤ n)
    {R1 : ℕ} (hR1_lo : 1 ≤ R1) (hR1_hi : R1 ≤ n ^ 2) :
    IsGreatest {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 ∧ (matN t).rank = r} (n ^ 2) := by
  classical
  refine ⟨?_, ?_⟩
  · let p₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    have h_erase_card : R1 - 1 ≤ (Finset.univ.erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, ← sq]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h_erase_card
    have hp₀S : p₀ ∉ S := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
    let lam : K := ((n + 1 : ℕ) : K)⁻¹
    have hlam_ne : lam ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    let t : Fin n → Fin n → Fin n → Fin n → K := fun i j k l =>
      (if i = j ∧ k = l then (1 : K) else 0) +
        lam * (if (i, j) ∈ S ∧ i = k ∧ j = l then 1 else 0)
    refine ⟨t, ?_, ?_⟩
    · let v : Fin n × Fin n → K := fun p => if p.1 = p.2 then 1 else 0
      have hv_p₀ : v p₀ = 1 := by simp [v, p₀]
      have hM_le : (matM t).rank ≤ R1 := by
        let T : Finset (Fin n × Fin n → K) := insert v (S.image (fun p => Pi.single p (1 : K)))
        have h_span : LinearMap.range (matM t).mulVecLin ≤ Submodule.span K (T : Set (Fin n × Fin n → K)) := by
          rintro _ ⟨x, rfl⟩
          have h_vec : (matM t).mulVec x =
              (∑ q : Fin n × Fin n, v q * x q) • v +
                ∑ p ∈ S, (lam * x p) • Pi.single p (1 : K) := by
            ext ⟨i, j⟩
            simp only [Matrix.mulVec, dotProduct, matM, t, Pi.add_apply, Pi.smul_apply,
              Finset.sum_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ⟨k, l⟩ _ => ?_
              by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [v, hij, hkl]
            · trans ∑ p ∈ S, (if p = (i, j) then lam * x (i, j) else 0)
              · rw [Finset.sum_eq_single (i, j)]
                · by_cases hij : (i, j) ∈ S
                  · simp [hij]
                  · simp [hij]
                · intro ⟨k, l⟩ _ hne
                  have hne' : ¬ (i = k ∧ j = l) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
                  simp [hne']
                · intro hmem
                  exact absurd (Finset.mem_univ (i, j)) hmem
              · refine Finset.sum_congr rfl fun p _ => ?_
                by_cases hp : p = (i, j)
                · subst hp; simp
                · simp [Ne.symm hp, hp]
          rw [Matrix.mulVecLin_apply, h_vec]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))) ?_
          refine Submodule.sum_mem _ fun p hp => ?_
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))
        calc
          (matM t).rank ≤ T.card := rank_le_card_of_range_le_span (matM t) T h_span
          _ ≤ 1 + (S.image (fun p => Pi.single p (1 : K))).card := by
            simpa [add_comm] using Finset.card_insert_le v (S.image (fun p => Pi.single p (1 : K)))
          _ ≤ 1 + S.card := by gcongr; exact Finset.card_image_le
          _ = R1 := by omega
      have hM_ge : R1 ≤ (matM t).rank := by
        let W : Finset (Fin n × Fin n) := insert p₀ S
        have hW_card : W.card = R1 := by
          rw [Finset.card_insert_of_notMem hp₀S, hS_card]
          omega
        let A_sub : Matrix {p // p ∈ W} {p // p ∈ W} K :=
          (matM t).submatrix Subtype.val Subtype.val
        have hA_inj : Function.Injective A_sub.mulVecLin := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          let c : K := ∑ q : {p // p ∈ W}, v q.1 * x q
          have h_at : ∀ p : {p // p ∈ W}, v p.1 * c + (if p.1 ∈ S then lam * x p else 0) = 0 := by
            intro p
            have hp0 := congrFun hx p
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A_sub,
              Matrix.submatrix_apply, matM, t, add_mul, Finset.sum_add_distrib] at hp0
            have h1 : (∑ q : {p // p ∈ W}, (if p.1.1 = p.1.2 ∧ q.1.1 = q.1.2 then (1 : K) else 0) * x q) =
                v p.1 * c := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hp1 : p.1.1 = p.1.2 <;> by_cases hq1 : q.1.1 = q.1.2 <;> simp [v, hp1, hq1]
            have h2 : (∑ q : {p // p ∈ W}, (lam * if p.1 ∈ S ∧ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then (1 : K) else 0) * x q) =
                if p.1 ∈ S then lam * x p else 0 := by
              rw [Finset.sum_eq_single p]
              · simp
              · intro q _ hqne
                have hne' : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) :=
                  fun ⟨h1, h2⟩ => hqne (Subtype.ext (Prod.ext h1.symm h2.symm))
                simp [hne']
              · intro hmem
                exact absurd (Finset.mem_univ p) hmem
            rw [h1, h2] at hp0
            exact hp0
          have hc0 : c = 0 := by
            have h_p₀ := h_at ⟨p₀, Finset.mem_insert_self _ _⟩
            simpa [hv_p₀, hp₀S] using h_p₀
          have hxS : ∀ q : {p // p ∈ W}, q.1 ∈ S → x q = 0 := by
            intro q hqS
            have h_q := h_at q
            rw [hc0, mul_zero, zero_add, if_pos hqS] at h_q
            exact (mul_eq_zero.mp h_q).resolve_left hlam_ne
          have hxp₀ : x ⟨p₀, Finset.mem_insert_self _ _⟩ = 0 := by
            have h_sum : c = ∑ q : {p // p ∈ W}, v q.1 * x q := rfl
            rw [hc0] at h_sum
            have h_single : (∑ q : {p // p ∈ W}, v q.1 * x q) =
                v p₀ * x ⟨p₀, Finset.mem_insert_self _ _⟩ := by
              refine Finset.sum_eq_single (⟨p₀, Finset.mem_insert_self _ _⟩ : {p // p ∈ W}) ?_ ?_
              · intro q _ hqne
                have hqmem := q.2
                simp only [W, Finset.mem_insert] at hqmem
                rcases hqmem with hq0 | hqS
                · exact absurd (Subtype.ext hq0) hqne
                · rw [hxS q hqS, mul_zero]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            rw [h_single, hv_p₀, one_mul] at h_sum
            exact h_sum.symm
          ext q
          have hqmem := q.2
          simp only [W, Finset.mem_insert] at hqmem
          rcases hqmem with hq0 | hqS
          · have hq_eq : q = ⟨p₀, Finset.mem_insert_self _ _⟩ := Subtype.ext hq0
            simp [hq_eq, hxp₀]
          · simp [hxS q hqS]
        calc
          R1 = W.card := hW_card.symm
          _ = Fintype.card {p // p ∈ W} := (Fintype.card_coe W).symm
          _ = A_sub.rank := (rank_eq_card_of_injective A_sub hA_inj).symm
          _ ≤ (matM t).rank := Matrix.rank_submatrix_le (matM t) Subtype.val Subtype.val
      exact le_antisymm hM_le hM_ge
    · have hN_inj : Function.Injective (matN t).mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        by_contra hx_ne
        have h_ne : ∃ p : Fin n × Fin n, x p ≠ 0 := by
          by_contra h
          push Not at h
          exact hx_ne (funext h)
        let B : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
          fun p q => if p.1 = p.2 ∧ q.1 = q.2 ∧ (p.1, q.1) ∈ S then 1 else 0
        have h_eq : ∀ p : Fin n × Fin n, x p + lam * B.mulVec x p = 0 := by
          intro ⟨i, k⟩
          have hp0 := congrFun hx (i, k)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matN, t,
            add_mul, Finset.sum_add_distrib] at hp0
          have h1 : (∑ q : Fin n × Fin n, (if i = q.1 ∧ k = q.2 then (1 : K) else 0) * x q) = x (i, k) := by
            rw [Finset.sum_eq_single (i, k)]
            · simp
            · intro ⟨j, l⟩ _ hne
              have hne' : ¬ (i = j ∧ k = l) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
              simp [hne']
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          have h2 : (∑ q : Fin n × Fin n, (lam * if (i, q.1) ∈ S ∧ i = k ∧ q.1 = q.2 then (1 : K) else 0) * x q) =
              lam * B.mulVec x (i, k) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ⟨j, l⟩ _ => ?_
            simp only [B]
            by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hS : (i, j) ∈ S <;>
              simp [hik, hjl, hS]
          rw [h1, h2] at hp0
          exact hp0
        have : Nonempty (Fin n × Fin n) := ⟨p₀⟩
        obtain ⟨p₁, _, hp₁_max⟩ :=
          Finset.exists_max_image Finset.univ (fun p => ‖x p‖) Finset.univ_nonempty
        have hM_pos : 0 < ‖x p₁‖ := by
          obtain ⟨p', hp'⟩ := h_ne
          exact lt_of_lt_of_le (norm_pos_iff.mpr hp') (hp₁_max p' (Finset.mem_univ p'))
        have hB_row : (∑ q : Fin n × Fin n, ‖B p₁ q‖) ≤ (n : ℝ) := by
          calc
            ∑ q : Fin n × Fin n, ‖B p₁ q‖
                ≤ ∑ q : Fin n × Fin n, (if q.1 = q.2 then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun ⟨j, l⟩ _ => ?_
                  simp only [B]
                  split_ifs <;> simp_all
            _ = (n : ℝ) := by
                  rw [Fintype.sum_prod_type]
                  simp
        have hB_bound : ‖B.mulVec x p₁‖ ≤ (n : ℝ) * ‖x p₁‖ := by
          calc
            ‖B.mulVec x p₁‖
                = ‖∑ q : Fin n × Fin n, B p₁ q * x q‖ := rfl
            _ ≤ ∑ q : Fin n × Fin n, ‖B p₁ q * x q‖ := norm_sum_le _ _
            _ = ∑ q : Fin n × Fin n, ‖B p₁ q‖ * ‖x q‖ := by simp only [norm_mul]
            _ ≤ ∑ q : Fin n × Fin n, ‖B p₁ q‖ * ‖x p₁‖ := by
                  refine Finset.sum_le_sum fun q _ => ?_
                  exact mul_le_mul_of_nonneg_left (hp₁_max q (Finset.mem_univ q)) (norm_nonneg _)
            _ = (∑ q : Fin n × Fin n, ‖B p₁ q‖) * ‖x p₁‖ := (Finset.sum_mul _ _ _).symm
            _ ≤ (n : ℝ) * ‖x p₁‖ := mul_le_mul_of_nonneg_right hB_row (norm_nonneg _)
        have h_p₁ := h_eq p₁
        have h_neg : x p₁ = -(lam * B.mulVec x p₁) := eq_neg_of_add_eq_zero_left h_p₁
        have h_norm : ‖x p₁‖ = ‖lam‖ * ‖B.mulVec x p₁‖ := by
          rw [h_neg, norm_neg, norm_mul]
        have h_lam_norm : ‖lam‖ = ((n : ℝ) + 1)⁻¹ := by
          dsimp only [lam]
          rw [norm_inv, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
        rw [h_lam_norm] at h_norm
        have h_ineq : ‖x p₁‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * ‖x p₁‖) := by
          conv_lhs => rw [h_norm]
          exact mul_le_mul_of_nonneg_left hB_bound (by positivity)
        have h_den_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h_mul : ((n : ℝ) + 1) * ‖x p₁‖ ≤ (n : ℝ) * ‖x p₁‖ := by
          calc
            ((n : ℝ) + 1) * ‖x p₁‖
                ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) * ‖x p₁‖)) :=
                  mul_le_mul_of_nonneg_left h_ineq h_den_pos.le
            _ = (n : ℝ) * ‖x p₁‖ := by field_simp
        linarith
      rw [rank_eq_card_of_injective (matN t) hN_inj, Fintype.card_prod, Fintype.card_fin, ← sq]
  · rintro r ⟨t, _, rfl⟩
    calc
      (matN t).rank ≤ Fintype.card (Fin n × Fin n) := Matrix.rank_le_card_width (matN t)
      _ = n ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, ← sq]

private lemma clause2 {K : Type*} [RCLike K] {n : ℕ}
    {R1 : ℕ} (hR1_lo : 1 ≤ R1)
    (hprod : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) :
    IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 ∧ (matN t).rank = r} 1 := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, _, han, _, hbn, hab⟩ := hprod
    let u : Fin n × Fin n → K := fun p => if p.1 = p.2 ∧ p.1.val < a then 1 else 0
    let w : Fin n × Fin n → K := fun q => if q.1 = q.2 ∧ q.1.val < b then 1 else 0
    let t : Fin n → Fin n → Fin n → Fin n → K := fun i j k l => u (i, k) * w (j, l)
    have hM_eq : (matM t).rank = R1 := by
      have hM_diag : matM t = Matrix.diagonal (fun p : Fin n × Fin n =>
          if p.1.val < a ∧ p.2.val < b then (1 : K) else 0) := by
        ext ⟨i, j⟩ ⟨k, l⟩
        simp only [matM, t, u, w, Matrix.diagonal_apply, Prod.ext_iff]
        by_cases h1 : i = k
        · by_cases h2 : j = l
          · subst h1; subst h2
            by_cases ha : i.val < a <;> by_cases hb : j.val < b <;> simp [ha, hb]
          · simp [h1, h2]
        · simp [h1]
      rw [hM_diag, Matrix.rank_diagonal]
      let eqv : {p : Fin n × Fin n //
          (if p.1.val < a ∧ p.2.val < b then (1 : K) else 0) ≠ 0} ≃ Fin a × Fin b :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            have h' : i.val < a ∧ j.val < b := by
              by_contra h
              simp [h] at hij
            (⟨i.val, h'.1⟩, ⟨j.val, h'.2⟩)
          invFun := fun ⟨x, y⟩ =>
            ⟨(⟨x.val, lt_of_lt_of_le x.isLt han⟩, ⟨y.val, lt_of_lt_of_le y.isLt hbn⟩), by simp⟩
          left_inv := fun ⟨⟨i, j⟩, _⟩ => by ext <;> rfl
          right_inv := fun ⟨x, y⟩ => by ext <;> rfl }
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hab]
    refine ⟨t, hM_eq, ?_⟩
    have hN_le : (matN t).rank ≤ 1 := by
      have h_span : LinearMap.range (matN t).mulVecLin ≤
          Submodule.span K (({u} : Finset (Fin n × Fin n → K)) : Set (Fin n × Fin n → K)) := by
        rintro _ ⟨x, rfl⟩
        have h_vec : (matN t).mulVec x = (∑ q : Fin n × Fin n, w q * x q) • u := by
          ext ⟨i, k⟩
          simp only [Matrix.mulVec, dotProduct, matN, t, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
        rw [Matrix.mulVecLin_apply, h_vec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self u))
      simpa using rank_le_card_of_range_le_span (matN t) {u} h_span
    have hN_ne : (matN t).rank ≠ 0 := by
      rw [ne_eq, ← clause0 t, hM_eq]
      omega
    omega
  · rintro r ⟨t, hM, rfl⟩
    have hN_ne : (matN t).rank ≠ 0 := by
      rw [ne_eq, ← clause0 t, hM]
      omega
    omega

private lemma clause3 {K : Type*} [RCLike K] {n : ℕ} (hn : 1 ≤ n)
    {R1 : ℕ} (hR1_lo : 1 ≤ R1) (hR1_hi : R1 ≤ n ^ 2)
    (h_not_prod : ¬ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) :
    IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 ∧ (matN t).rank = r} 2 := by
  classical
  have h_ge_two : ∀ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 → 2 ≤ (matN t).rank := by
    intro t hM
    have hN_ne : (matN t).rank ≠ 0 := by
      rw [ne_eq, ← clause0 t, hM]
      omega
    have hN_ne1 : (matN t).rank ≠ 1 := by
      intro hN1
      obtain ⟨u, w, huw⟩ := rank_eq_one_exists_outer (matN t) hN1
      let U : Matrix (Fin n) (Fin n) K := fun i k => u (i, k)
      let W : Matrix (Fin n) (Fin n) K := fun j l => w (j, l)
      have hM_kron : matM t = kron U W := by
        ext ⟨i, j⟩ ⟨k, l⟩
        have h0 := congrFun (congrFun huw (i, k)) (j, l)
        simpa [matM, matN, kron, U, W] using h0
      rw [hM_kron, rank_kron_eq] at hM
      have hU_le : U.rank ≤ n := Matrix.rank_le_width U
      have hW_le : W.rank ≤ n := Matrix.rank_le_width W
      have hU_ge : 1 ≤ U.rank := by
        by_contra h0
        have : U.rank = 0 := by omega
        rw [this, zero_mul] at hM
        omega
      have hW_ge : 1 ≤ W.rank := by
        by_contra h0
        have : W.rank = 0 := by omega
        rw [this, mul_zero] at hM
        omega
      exact h_not_prod ⟨U.rank, W.rank, hU_ge, hU_le, hW_ge, hW_le, hM⟩
    omega
  refine ⟨?_, ?_⟩
  · let q := R1 / n
    let s := R1 % n
    have hqs : q * n + s = R1 := by
      simpa [q, s, Nat.mul_comm] using Nat.div_add_mod R1 n
    have hs_lt : s < n := Nat.mod_lt R1 hn
    have hq_ge : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hq0, zero_mul, zero_add] at hqs
      exact h_not_prod ⟨1, s, le_rfl, hn, by omega, hs_lt.le, by simpa using hqs⟩
    have hs_ge : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hs0, add_zero] at hqs
      have hq_le : q ≤ n := by
        rw [sq] at hR1_hi
        nlinarith
      exact h_not_prod ⟨q, n, hq_ge, hq_le, hn, le_rfl, hqs⟩
    have hq_lt : q < n := by
      rw [sq] at hR1_hi
      nlinarith
    let u₁ : Fin n × Fin n → K := fun p => if p.1 = p.2 ∧ p.1.val < q then 1 else 0
    let w₁ : Fin n × Fin n → K := fun r => if r.1 = r.2 then 1 else 0
    let u₂ : Fin n × Fin n → K := fun p => if p.1 = p.2 ∧ p.1.val = q then 1 else 0
    let w₂ : Fin n × Fin n → K := fun r => if r.1 = r.2 ∧ r.1.val < s then 1 else 0
    let t : Fin n → Fin n → Fin n → Fin n → K :=
      fun i j k l => u₁ (i, k) * w₁ (j, l) + u₂ (i, k) * w₂ (j, l)
    have hM_eq : (matM t).rank = R1 := by
      have hM_diag : matM t = Matrix.diagonal (fun p : Fin n × Fin n =>
          if p.1.val < q ∨ (p.1.val = q ∧ p.2.val < s) then (1 : K) else 0) := by
        ext ⟨i, j⟩ ⟨k, l⟩
        simp only [matM, t, u₁, w₁, u₂, w₂, Matrix.diagonal_apply, Prod.ext_iff]
        by_cases h1 : i = k
        · by_cases h2 : j = l
          · subst h1; subst h2
            by_cases hiq : i.val < q
            · have hne : i.val ≠ q := Nat.ne_of_lt hiq
              simp [hiq, hne]
            · by_cases heq : i.val = q <;> by_cases hjs : j.val < s <;> simp [hiq, heq, hjs]
          · simp [h1, h2]
        · simp [h1]
      rw [hM_diag, Matrix.rank_diagonal]
      let eqv : {p : Fin n × Fin n //
          (if p.1.val < q ∨ (p.1.val = q ∧ p.2.val < s) then (1 : K) else 0) ≠ 0} ≃
          (Fin q × Fin n) ⊕ Fin s :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            have h' : i.val < q ∨ (i.val = q ∧ j.val < s) := by
              by_contra h
              simp [h] at hij
            if hi : i.val < q then Sum.inl (⟨i.val, hi⟩, j)
            else
              have h2 : i.val = q ∧ j.val < s := h'.resolve_left hi
              Sum.inr ⟨j.val, h2.2⟩
          invFun := fun
            | Sum.inl (a, j) => ⟨(⟨a.val, lt_trans a.isLt hq_lt⟩, j), by simp⟩
            | Sum.inr b => ⟨(⟨q, hq_lt⟩, ⟨b.val, lt_trans b.isLt hs_lt⟩), by simp⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            have h' : i.val < q ∨ (i.val = q ∧ j.val < s) := by
              by_contra h
              simp [h] at hij
            by_cases hi : i.val < q
            · simp [hi]
            · have h2 : i.val = q ∧ j.val < s := h'.resolve_left hi
              simp [Fin.ext_iff, h2.1]
          right_inv := fun
            | Sum.inl (a, j) => by simp [a.isLt]
            | Sum.inr b => by simp }
      rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hqs]
    refine ⟨t, hM_eq, ?_⟩
    have hN_le : (matN t).rank ≤ 2 := by
      let T : Finset (Fin n × Fin n → K) := {u₁, u₂}
      have h_span : LinearMap.range (matN t).mulVecLin ≤ Submodule.span K (T : Set (Fin n × Fin n → K)) := by
        rintro _ ⟨x, rfl⟩
        have h_vec : (matN t).mulVec x =
            (∑ r : Fin n × Fin n, w₁ r * x r) • u₁ +
              (∑ r : Fin n × Fin n, w₂ r * x r) • u₂ := by
          ext ⟨i, k⟩
          simp only [Matrix.mulVec, dotProduct, matN, t, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;> ring
        rw [Matrix.mulVecLin_apply, h_vec]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [T])))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [T])))
      calc
        (matN t).rank ≤ T.card := rank_le_card_of_range_le_span (matN t) T h_span
        _ ≤ 1 + ({u₂} : Finset (Fin n × Fin n → K)).card := by
          simpa [T, add_comm] using Finset.card_insert_le u₁ ({u₂} : Finset (Fin n × Fin n → K))
        _ = 2 := by simp
    exact le_antisymm hN_le (h_ge_two t hM_eq)
  · rintro r ⟨t, hM, rfl⟩
    exact h_ge_two t hM

theorem OMA.solution : type_of% @OMA.S_mo_234405.main := by
  intro K _ n hn
  refine ⟨fun t => clause0 t, fun R1 hR1_lo hR1_hi => ?_⟩
  exact ⟨clause1 hn hR1_lo hR1_hi, fun hp => clause2 hR1_lo hp, fun hnp => clause3 hn hR1_lo hR1_hi hnp⟩
