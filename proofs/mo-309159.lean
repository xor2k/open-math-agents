import OMAStatements.S_mo_309159

/-!
Determinant of the block matrix `M_k` associated with a real symmetric matrix `Y`.

We identify `M_k` with the matrix, in the coordinate basis of pairs `(i, p)` with `i < p`,
of the linear operator `S ↦ Y * S + S * Y` acting on real `k × k` skew-symmetric matrices.
Using the spectral theorem `Y = U * D * Uᵀ` with `U` orthogonal and `D` diagonal,
conjugation `S ↦ U * S * Uᵀ` intertwines the operator for `Y` with that for `D`,
and the matrix of `S ↦ D * S + S * D` is diagonal with entries `λ_i + λ_p`.
-/

namespace MO309159Proof

open Matrix OMA.S_mo_309159

/-- Build a skew-symmetric `k × k` matrix from its upper-triangular entries `Pairs k → ℝ`. -/
def skewOfVec {k : ℕ} (v : Pairs k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => if h : a < b then v ⟨(a, b), h⟩ else if h' : b < a then -v ⟨(b, a), h'⟩ else 0

/-- Extract the upper-triangular entries `(i, p)` with `i < p` of a `k × k` matrix. -/
def vecOfSkew {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : Pairs k → ℝ :=
  fun s => S s.1.1 s.1.2

lemma skewOfVec_transpose {k : ℕ} (v : Pairs k → ℝ) :
    (skewOfVec v)ᵀ = -skewOfVec v := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOfVec]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [hab, hab.not_gt]
  · simp
  · simp [hba, hba.not_gt]

lemma vecOfSkew_skewOfVec {k : ℕ} (v : Pairs k → ℝ) :
    vecOfSkew (skewOfVec v) = v := by
  ext s
  simp [vecOfSkew, skewOfVec, s.2]

lemma skewOfVec_vecOfSkew {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : Sᵀ = -S) :
    skewOfVec (vecOfSkew S) = S := by
  have hS' : ∀ a b, S b a = -S a b := fun a b => by
    have := congr_fun (congr_fun hS a) b
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  ext a b
  simp only [skewOfVec, vecOfSkew]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [hab]
  · have haa := hS' a a
    simp only [lt_irrefl, ↓reduceDIte]
    linarith
  · simp [hba.not_gt, hba, hS' a b]

lemma skewOfVec_add {k : ℕ} (u v : Pairs k → ℝ) :
    skewOfVec (u + v) = skewOfVec u + skewOfVec v := by
  ext a b
  simp only [skewOfVec, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

lemma skewOfVec_smul {k : ℕ} (c : ℝ) (v : Pairs k → ℝ) :
    skewOfVec (c • v) = c • skewOfVec v := by
  ext a b
  simp only [skewOfVec, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  split_ifs <;> ring

lemma vecOfSkew_add {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    vecOfSkew (A + B) = vecOfSkew A + vecOfSkew B := by
  ext s
  simp [vecOfSkew]

lemma vecOfSkew_smul {k : ℕ} (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    vecOfSkew (c • A) = c • vecOfSkew A := by
  ext s
  simp [vecOfSkew]

/-- Linear operator `S ↦ Y * S + S * Y` in the `Pairs k` coordinates of skew-symmetric matrices. -/
def L_lin {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) : (Pairs k → ℝ) →ₗ[ℝ] (Pairs k → ℝ) where
  toFun v := vecOfSkew (Y * skewOfVec v + skewOfVec v * Y)
  map_add' u v := by
    rw [skewOfVec_add, Matrix.mul_add, Matrix.add_mul]
    have : Y * skewOfVec u + Y * skewOfVec v + (skewOfVec u * Y + skewOfVec v * Y) =
        (Y * skewOfVec u + skewOfVec u * Y) + (Y * skewOfVec v + skewOfVec v * Y) := by
      abel
    rw [this, vecOfSkew_add]
  map_smul' c v := by
    rw [skewOfVec_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, vecOfSkew_smul]
    rfl

/-- Conjugation `S ↦ U * S * Uᵀ` in the `Pairs k` coordinates of skew-symmetric matrices. -/
def conjLin {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) : (Pairs k → ℝ) →ₗ[ℝ] (Pairs k → ℝ) where
  toFun v := vecOfSkew (U * skewOfVec v * Uᵀ)
  map_add' u v := by
    rw [skewOfVec_add, Matrix.mul_add, Matrix.add_mul, vecOfSkew_add]
  map_smul' c v := by
    rw [skewOfVec_smul, Matrix.mul_smul, Matrix.smul_mul, vecOfSkew_smul]
    rfl

lemma skewOfVec_single {k : ℕ} (t : Pairs k) (a b : Fin k) :
    skewOfVec (Pi.single t (1 : ℝ)) a b =
      (if a = t.1.1 ∧ b = t.1.2 then 1 else 0) - (if a = t.1.2 ∧ b = t.1.1 then 1 else 0) := by
  have ht : t.1.1 < t.1.2 := t.2
  simp only [skewOfVec]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hnot : ¬ (a = t.1.2 ∧ b = t.1.1) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hab ht
    simp only [hab, ↓reduceDIte, hnot, ↓reduceIte, sub_zero]
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; subst h1; exact ⟨rfl, rfl⟩
    · exfalso; apply h1; exact Subtype.ext (Prod.ext h2.1 h2.2)
    · rfl
  · have h1 : ¬ (a = t.1.1 ∧ a = t.1.2) := by
      rintro ⟨rfl, h2⟩; exact absurd h2 ht.ne
    have h2 : ¬ (a = t.1.2 ∧ a = t.1.1) := by
      rintro ⟨rfl, h1'⟩; exact absurd h1' ht.ne'
    simp [h1, h2]
  · have hnot : ¬ (a = t.1.1 ∧ b = t.1.2) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hba ht
    simp only [hba.not_gt, ↓reduceDIte, hba, hnot, ↓reduceIte, zero_sub]
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; subst h1; exact ⟨rfl, rfl⟩
    · exfalso; apply h1; exact Subtype.ext (Prod.ext h2.2 h2.1)
    · rfl

lemma mul_skewOfVec_single {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (t : Pairs k) (i p : Fin k) :
    (Y * skewOfVec (Pi.single t (1 : ℝ))) i p =
      (if p = t.1.2 then Y i t.1.1 else 0) - (if p = t.1.1 then Y i t.1.2 else 0) := by
  simp only [Matrix.mul_apply, skewOfVec_single]
  have hsub : ∀ r : Fin k,
      Y i r * ((if r = t.1.1 ∧ p = t.1.2 then (1 : ℝ) else 0) -
        (if r = t.1.2 ∧ p = t.1.1 then 1 else 0)) =
      (if r = t.1.1 ∧ p = t.1.2 then Y i r else 0) -
        (if r = t.1.2 ∧ p = t.1.1 then Y i r else 0) := by
    intro r
    split_ifs <;> ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  have s1 : (∑ r : Fin k, if r = t.1.1 ∧ p = t.1.2 then Y i r else 0) =
      if p = t.1.2 then Y i t.1.1 else 0 := by
    by_cases hp : p = t.1.2 <;> simp [hp]
  have s2 : (∑ r : Fin k, if r = t.1.2 ∧ p = t.1.1 then Y i r else 0) =
      if p = t.1.1 then Y i t.1.2 else 0 := by
    by_cases hp : p = t.1.1 <;> simp [hp]
  rw [s1, s2]

lemma skewOfVec_single_mul {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (t : Pairs k) (i p : Fin k) :
    (skewOfVec (Pi.single t (1 : ℝ)) * Y) i p =
      (if i = t.1.1 then Y t.1.2 p else 0) - (if i = t.1.2 then Y t.1.1 p else 0) := by
  simp only [Matrix.mul_apply, skewOfVec_single]
  have hsub : ∀ r : Fin k,
      ((if i = t.1.1 ∧ r = t.1.2 then (1 : ℝ) else 0) -
        (if i = t.1.2 ∧ r = t.1.1 then 1 else 0)) * Y r p =
      (if r = t.1.2 ∧ i = t.1.1 then Y r p else 0) -
        (if r = t.1.1 ∧ i = t.1.2 then Y r p else 0) := by
    intro r
    by_cases hi1 : i = t.1.1 <;> by_cases hi2 : i = t.1.2 <;>
      by_cases hr1 : r = t.1.1 <;> by_cases hr2 : r = t.1.2 <;> simp_all
  simp_rw [hsub, Finset.sum_sub_distrib]
  have s1 : (∑ r : Fin k, if r = t.1.2 ∧ i = t.1.1 then Y r p else 0) =
      if i = t.1.1 then Y t.1.2 p else 0 := by
    by_cases hi : i = t.1.1 <;> simp [hi]
  have s2 : (∑ r : Fin k, if r = t.1.1 ∧ i = t.1.2 then Y r p else 0) =
      if i = t.1.2 then Y t.1.1 p else 0 := by
    by_cases hi : i = t.1.2 <;> simp [hi]
  rw [s1, s2]

lemma L_lin_single {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Yᵀ = Y) (t s : Pairs k) :
    L_lin Y (Pi.single t (1 : ℝ)) s = M Y s t := by
  rcases s with ⟨⟨i, p⟩, hip⟩
  rcases t with ⟨⟨j, q⟩, hjq⟩
  have hsymm : ∀ a b, Y b a = Y a b := fun a b => by
    have := congr_fun (congr_fun hY a) b
    simpa [Matrix.transpose_apply] using this
  simp only [L_lin, LinearMap.coe_mk, AddHom.coe_mk, vecOfSkew, Matrix.add_apply,
    mul_skewOfVec_single, skewOfVec_single_mul, M, entry]
  change (if p = q then Y i j else 0) - (if p = j then Y i q else 0) +
      ((if i = j then Y q p else 0) - (if i = q then Y j p else 0)) = _
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_ne : i ≠ j := hij.ne
    have hij_nlt : ¬ (j < i) := hij.not_gt
    have hpj_ne_iq : ¬ (i = q) := by
      intro h; subst h; exact lt_asymm hij hjq
    simp only [hij_ne, ↓reduceIte, hij_nlt, hpj_ne_iq, sub_zero]
    rcases lt_trichotomy p j with hpj | rfl | hjp
    · have hpq : p ≠ q := (hpj.trans hjq).ne
      simp [hpq, hpj, hpj.ne]
    · have hpq : p ≠ q := hjq.ne
      simp [hpq, hsymm q i]
    · simp only [hjp.not_gt, ↓reduceIte, hjp.ne']
      by_cases hpq : p = q
      · subst hpq; simp [hsymm j i]
      · simp [hpq, Ne.symm hpq]
  · have hiq_ne : i ≠ q := hjq.ne
    have hpi_ne : p ≠ i := hip.ne'
    simp only [↓reduceIte, hiq_ne, hpi_ne, sub_zero]
    rw [hsymm q p]
  · have hij_ne : i ≠ j := hji.ne'
    have hpi_ne : p ≠ j := (hji.trans hip).ne'
    simp only [hij_ne, ↓reduceIte, hji, hpi_ne, sub_zero]
    rcases lt_trichotomy q i with hqi | rfl | hiq
    · have hpiq : p ≠ q := (hqi.trans hip).ne'
      have hiq_ne : i ≠ q := hqi.ne'
      simp [hqi, hpiq, hiq_ne]
    · have hpq : p ≠ q := hip.ne'
      simp [hpq, hsymm p j]
    · simp only [hiq.not_gt, ↓reduceIte, hiq.ne', hiq.ne]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]

lemma toLin'_M_eq {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Yᵀ = Y) :
    Matrix.toLin' (M Y) = L_lin Y := by
  apply LinearMap.pi_ext'
  intro t
  ext s
  change (Matrix.toLin' (M Y)) (Pi.single t (1 : ℝ)) s = L_lin Y (Pi.single t (1 : ℝ)) s
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  exact (L_lin_single hY t s).symm

lemma skewOfVec_conjLin {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (v : Pairs k → ℝ) :
    skewOfVec (conjLin U v) = U * skewOfVec v * Uᵀ := by
  change skewOfVec (vecOfSkew (U * skewOfVec v * Uᵀ)) = U * skewOfVec v * Uᵀ
  apply skewOfVec_vecOfSkew
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, skewOfVec_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

lemma skewOfVec_L_lin {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : Dᵀ = D) (v : Pairs k → ℝ) :
    skewOfVec (L_lin D v) = D * skewOfVec v + skewOfVec v * D := by
  change skewOfVec (vecOfSkew (D * skewOfVec v + skewOfVec v * D)) = D * skewOfVec v + skewOfVec v * D
  apply skewOfVec_vecOfSkew
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hD, skewOfVec_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  abel

lemma conjLin_comp_transpose {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} (hU1 : U * Uᵀ = 1) :
    conjLin U ∘ₗ conjLin Uᵀ = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext s
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  change vecOfSkew (U * skewOfVec (conjLin Uᵀ v) * Uᵀ) s = v s
  rw [skewOfVec_conjLin, Matrix.transpose_transpose]
  have h : U * (Uᵀ * skewOfVec v * U) * Uᵀ = skewOfVec v := by
    calc U * (Uᵀ * skewOfVec v * U) * Uᵀ
        = (U * Uᵀ) * skewOfVec v * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * skewOfVec v * 1 := by rw [hU1]
      _ = skewOfVec v := by simp
  rw [h, vecOfSkew_skewOfVec]

lemma L_lin_conj {k : ℕ} {Y U D : Matrix (Fin k) (Fin k) ℝ}
    (hU1 : U * Uᵀ = 1) (hDT : Dᵀ = D) (hY_eq : Y = U * D * Uᵀ) :
    L_lin Y = conjLin U ∘ₗ L_lin D ∘ₗ conjLin Uᵀ := by
  apply LinearMap.ext
  intro v
  ext s
  simp only [LinearMap.comp_apply]
  change vecOfSkew (Y * skewOfVec v + skewOfVec v * Y) s =
      vecOfSkew (U * skewOfVec (L_lin D (conjLin Uᵀ v)) * Uᵀ) s
  rw [skewOfVec_L_lin hDT, skewOfVec_conjLin, Matrix.transpose_transpose]
  have h : U * (D * (Uᵀ * skewOfVec v * U) + Uᵀ * skewOfVec v * U * D) * Uᵀ =
      Y * skewOfVec v + skewOfVec v * Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
    have t1 : U * (D * (Uᵀ * skewOfVec v * U)) * Uᵀ = Y * skewOfVec v := by
      calc U * (D * (Uᵀ * skewOfVec v * U)) * Uᵀ
          = (U * D * Uᵀ) * skewOfVec v * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = Y * skewOfVec v * 1 := by rw [← hY_eq, hU1]
        _ = Y * skewOfVec v := by simp
    have t2 : U * (Uᵀ * skewOfVec v * U * D) * Uᵀ = skewOfVec v * Y := by
      calc U * (Uᵀ * skewOfVec v * U * D) * Uᵀ
          = (U * Uᵀ) * skewOfVec v * (U * D * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * skewOfVec v * Y := by rw [hU1, ← hY_eq]
        _ = skewOfVec v * Y := by simp
    rw [t1, t2]
  rw [h]

lemma M_diagonal {k : ℕ} (d : Fin k → ℝ) :
    M (Matrix.diagonal d) = Matrix.diagonal (fun s : Pairs k => d s.1.1 + d s.1.2) := by
  ext s t
  rcases s with ⟨⟨i, p⟩, hip⟩
  rcases t with ⟨⟨j, q⟩, hjq⟩
  simp only [M, entry, Matrix.diagonal_apply]
  by_cases hst : (⟨(i, p), hip⟩ : Pairs k) = ⟨(j, q), hjq⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.mk.inj hst)
    simp
  · have hij_or : i ≠ j ∨ p ≠ q := by
      by_contra h
      push Not at h
      apply hst
      exact Subtype.ext (Prod.ext h.1 h.2)
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hij_ne : i ≠ j := hij.ne
      have hij_nlt : ¬ (j < i) := hij.not_gt
      simp only [hij_ne, ↓reduceIte, hij_nlt, hst]
      rcases lt_trichotomy p j with hpj | rfl | hjp
      · simp [hpj]
      · have hqi : q ≠ i := (hij.trans hjq).ne'
        simp [hqi]
      · simp only [hjp.not_gt, ↓reduceIte, hjp.ne']
        by_cases hpq : q = p <;> simp [hpq, hij.ne']
    · have hpq : p ≠ q := hij_or.resolve_left (not_not.mpr rfl)
      simp [hpq, hst]
    · have hij_ne : i ≠ j := hji.ne'
      simp only [hij_ne, ↓reduceIte, hji, hst]
      rcases lt_trichotomy q i with hqi | rfl | hiq
      · simp [hqi]
      · have hpj : p ≠ j := (hji.trans hip).ne'
        simp [hpj]
      · simp only [hiq.not_gt, ↓reduceIte, hiq.ne']
        split_ifs with hpq
        · simp
        · rfl

end MO309159Proof

section
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_309159.main := by
  intro k Y hY
  have hYT : Yᵀ = Y := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hY.eq
  let U : Matrix (Fin k) (Fin k) ℝ := hY.eigenvectorUnitary
  let d : Fin k → ℝ := hY.eigenvalues
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU1 : U * Uᵀ = 1 := by
    rw [← hUstar]
    exact Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    rw [← hUstar]
    exact Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hspec : Y = U * Matrix.diagonal d * Uᵀ := by
    have h := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, d, hUstar, RCLike.ofReal_real_eq_id, Function.comp_id] using h
  have hDT : (Matrix.diagonal d)ᵀ = Matrix.diagonal d := Matrix.diagonal_transpose d
  let A : Matrix (OMA.S_mo_309159.Pairs k) (OMA.S_mo_309159.Pairs k) ℝ :=
    LinearMap.toMatrix' (MO309159Proof.conjLin U)
  let B : Matrix (OMA.S_mo_309159.Pairs k) (OMA.S_mo_309159.Pairs k) ℝ :=
    LinearMap.toMatrix' (MO309159Proof.conjLin Uᵀ)
  have hAB : A * B = 1 := by
    dsimp [A, B]
    rw [← LinearMap.toMatrix'_comp, MO309159Proof.conjLin_comp_transpose hU1, LinearMap.toMatrix'_id]
  have hMY : OMA.S_mo_309159.M Y = A * OMA.S_mo_309159.M (Matrix.diagonal d) * B := by
    have hlin := MO309159Proof.L_lin_conj hU1 hDT hspec
    rw [← MO309159Proof.toLin'_M_eq hYT, ← MO309159Proof.toLin'_M_eq hDT] at hlin
    have hmat := congr_arg LinearMap.toMatrix' hlin
    simpa [A, B, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_comp, Matrix.mul_assoc] using hmat
  rw [hMY, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hAB,
    Matrix.det_one, one_mul, MO309159Proof.M_diagonal, Matrix.det_diagonal]

end
