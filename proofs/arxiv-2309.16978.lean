import OMAStatements.S_arxiv_2309_16978
import Mathlib

-- Credit: @xor2k
-- Proof of Theorem 1.3 (exact count of ordered conic pairs carrying Poncelet triangles), arXiv:2309.16978.

open scoped BigOperators Classical
open OMA.S_arxiv_2309_16978

namespace OMA.P_arxiv_2309_16978

private def A0 (K : Type*) [CommRing K] : ConicMatrix K :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

private lemma A0_isSymm (K : Type*) [CommRing K] : (A0 K).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma A0_det (K : Type*) [CommRing K] : (A0 K).det = 1 := by
  simp [A0, Matrix.det_fin_three]

private lemma two_ne_zero_of_char_gt_three {K : Type*} [Field K] (hchar : 3 < ringChar K) :
    (2 : K) ≠ 0 := by
  intro h
  have h2 : ringChar K ∣ 2 := by
    have := (ringChar.spec K 2).mp (by simpa using h)
    exact this
  have hpos : 0 < ringChar K := by omega
  have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

private lemma three_ne_zero_of_char_gt_three {K : Type*} [Field K] (hchar : 3 < ringChar K) :
    (3 : K) ≠ 0 := by
  intro h
  have h3 : ringChar K ∣ 3 := by
    have := (ringChar.spec K 3).mp (by simpa using h)
    exact this
  have hle : ringChar K ≤ 3 := Nat.le_of_dvd (by decide) h3
  omega

-- Explicit symmetric 3x3 matrix from its 6 entries (a, b, c, d, e, f)
private def symMat {K : Type*} (a b c d e f : K) : ConicMatrix K :=
  !![a, b, c; b, d, e; c, e, f]

private lemma symMat_isSymm {K : Type*} (a b c d e f : K) :
    (symMat a b c d e f).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma eq_symMat_of_isSymm {K : Type*} {M : ConicMatrix K} (hM : M.IsSymm) :
    M = symMat (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMat]
  · exact hM.apply 0 1
  · exact hM.apply 0 2
  · exact hM.apply 1 2

private lemma symMat_det {K : Type*} [CommRing K] (a b c d e f : K) :
    (symMat a b c d e f).det = a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d := by
  simp [symMat, Matrix.det_fin_three]
  ring

private lemma pencilDet_eq_det3 {K : Type*} [Field K] (A B : ConicMatrix K) :
    PencilDet A B =
      (Polynomial.X * Polynomial.C (A 0 0) + Polynomial.C (B 0 0)) *
        ((Polynomial.X * Polynomial.C (A 1 1) + Polynomial.C (B 1 1)) *
          (Polynomial.X * Polynomial.C (A 2 2) + Polynomial.C (B 2 2)) -
        (Polynomial.X * Polynomial.C (A 1 2) + Polynomial.C (B 1 2)) *
          (Polynomial.X * Polynomial.C (A 2 1) + Polynomial.C (B 2 1))) -
      (Polynomial.X * Polynomial.C (A 0 1) + Polynomial.C (B 0 1)) *
        ((Polynomial.X * Polynomial.C (A 1 0) + Polynomial.C (B 1 0)) *
          (Polynomial.X * Polynomial.C (A 2 2) + Polynomial.C (B 2 2)) -
        (Polynomial.X * Polynomial.C (A 1 2) + Polynomial.C (B 1 2)) *
          (Polynomial.X * Polynomial.C (A 2 0) + Polynomial.C (B 2 0))) +
      (Polynomial.X * Polynomial.C (A 0 2) + Polynomial.C (B 0 2)) *
        ((Polynomial.X * Polynomial.C (A 1 0) + Polynomial.C (B 1 0)) *
          (Polynomial.X * Polynomial.C (A 2 1) + Polynomial.C (B 2 1)) -
        (Polynomial.X * Polynomial.C (A 1 1) + Polynomial.C (B 1 1)) *
          (Polynomial.X * Polynomial.C (A 2 0) + Polynomial.C (B 2 0))) := by
  have h := Matrix.det_fin_three (Matrix.of fun i j : Fin 3 =>
    Polynomial.X * Polynomial.C (A i j) + Polynomial.C (B i j))
  dsimp only [Matrix.of_apply] at h
  have hP : PencilDet A B = (Matrix.of fun i j : Fin 3 =>
    Polynomial.X * Polynomial.C (A i j) + Polynomial.C (B i j)).det := rfl
  rw [hP, h]
  ring

private lemma pencilDet_eval {L : Type*} [Field L] (A B : ConicMatrix L) (lam : L) :
    (PencilDet A B).eval lam = (lam • A + B).det := by
  rw [pencilDet_eq_det3, Matrix.det_fin_three]
  simp
  ring

private lemma pencilDet_coeff_explicit {K : Type*} [Field K] (A B : ConicMatrix K) :
    PencilDet A B = Polynomial.C A.det * Polynomial.X ^ 3 +
      Polynomial.C ((PencilDet A B).coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C ((PencilDet A B).coeff 1) * Polynomial.X +
      Polynomial.C B.det := by
  set D := PencilDet A B
  have hD := pencilDet_eq_det3 A B
  change D = _ at hD
  let c3 : K := A.det
  let c0 : K := B.det
  let c2 : K :=
    A 0 0 * (A 1 1 * B 2 2 + B 1 1 * A 2 2 - A 1 2 * B 2 1 - B 1 2 * A 2 1) +
    B 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
    (A 0 1 * (A 1 0 * B 2 2 + B 1 0 * A 2 2 - A 1 2 * B 2 0 - B 1 2 * A 2 0) +
     B 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
    (A 0 2 * (A 1 0 * B 2 1 + B 1 0 * A 2 1 - A 1 1 * B 2 0 - B 1 1 * A 2 0) +
     B 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))
  let c1 : K :=
    A 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) +
    B 0 0 * (A 1 1 * B 2 2 + B 1 1 * A 2 2 - A 1 2 * B 2 1 - B 1 2 * A 2 1) -
    (A 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
     B 0 1 * (A 1 0 * B 2 2 + B 1 0 * A 2 2 - A 1 2 * B 2 0 - B 1 2 * A 2 0)) +
    (A 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) +
     B 0 2 * (A 1 0 * B 2 1 + B 1 0 * A 2 1 - A 1 1 * B 2 0 - B 1 1 * A 2 0))
  have hpoly : D = Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    rw [hD]
    simp only [c3, c2, c1, c0, Matrix.det_fin_three, map_add, map_sub, map_mul]
    ring
  have hc2 : D.coeff 2 = c2 := by
    rw [hpoly]
    simp [Polynomial.coeff_X_pow]
  have hc1 : D.coeff 1 = c1 := by
    rw [hpoly]
    simp [Polynomial.coeff_X_pow]
  rw [hc2, hc1]
  exact hpoly

private lemma pencilDet_A0_symMat {K : Type*} [Field K] (a b c d e f : K) :
    PencilDet (A0 K) (symMat a b c d e f) =
      Polynomial.X ^ 3 +
      Polynomial.C (2 * c - d) * Polynomial.X ^ 2 +
      Polynomial.C (c ^ 2 - 2 * c * d + 2 * b * e - a * f) * Polynomial.X +
      Polynomial.C (a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d) := by
  rw [pencilDet_eq_det3]
  simp [A0, symMat, map_ofNat]
  ring

private lemma pencilDet_congruence {K : Type*} [Field K] (A B P : ConicMatrix K) (c : K) :
    PencilDet (c • (P.transpose * A * P)) (P.transpose * B * P) =
      Polynomial.C (P.det ^ 2) * (PencilDet A B).comp (Polynomial.C c * Polynomial.X) := by
  let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
    Matrix.of fun i j => (Polynomial.C c * Polynomial.X) * Polynomial.C (A i j) + Polynomial.C (B i j)
  have hmat : Matrix.of (fun i j : Fin 3 =>
      Polynomial.X * Polynomial.C ((c • (P.transpose * A * P)) i j) +
        Polynomial.C ((P.transpose * B * P) i j)) =
      P.transpose.map Polynomial.C * M * P.map Polynomial.C := by
    apply Matrix.ext; intro i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, map_add, map_mul]
    ring
  have hLHS : PencilDet (c • (P.transpose * A * P)) (P.transpose * B * P) =
      (Matrix.of (fun i j : Fin 3 =>
        Polynomial.X * Polynomial.C ((c • (P.transpose * A * P)) i j) +
          Polynomial.C ((P.transpose * B * P) i j))).det := rfl
  have hmap_tr : P.transpose.map Polynomial.C = (P.map Polynomial.C).transpose := by
    ext i j; rfl
  rw [hLHS, hmat, Matrix.det_mul, Matrix.det_mul, hmap_tr, Matrix.det_transpose,
      show P.map Polynomial.C = RingHom.mapMatrix Polynomial.C P from rfl,
      ← RingHom.map_det]
  have hcomp : M.det = (PencilDet A B).comp (Polynomial.C c * Polynomial.X) := by
    rw [pencilDet_eq_det3, Matrix.det_fin_three]
    simp [M, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    ring
  rw [hcomp]
  have hdet2 : Polynomial.C P.det * Polynomial.C P.det = Polynomial.C (P.det ^ 2) := by
    rw [← map_mul, sq]
  calc Polynomial.C P.det * (PencilDet A B).comp (Polynomial.C c * Polynomial.X) * Polynomial.C P.det
      = (Polynomial.C P.det * Polynomial.C P.det) * (PencilDet A B).comp (Polynomial.C c * Polynomial.X) := by ring
    _ = _ := by rw [hdet2]

private lemma pencilDet_smul_right {K : Type*} [Field K] (A B : ConicMatrix K) (s : K) (hs : s ≠ 0) :
    PencilDet A (s • B) =
      Polynomial.C (s ^ 3) * (PencilDet A B).comp (Polynomial.C s⁻¹ * Polynomial.X) := by
  let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
    Matrix.of fun i j => (Polynomial.C s⁻¹ * Polynomial.X) * Polynomial.C (A i j) + Polynomial.C (B i j)
  have hcomp : (PencilDet A B).comp (Polynomial.C s⁻¹ * Polynomial.X) = M.det := by
    rw [pencilDet_eq_det3, Matrix.det_fin_three]
    simp [M, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    ring
  rw [hcomp]
  have hsm : Matrix.of (fun i j : Fin 3 =>
      Polynomial.X * Polynomial.C (A i j) + Polynomial.C ((s • B) i j)) =
      Polynomial.C s • M := by
    apply Matrix.ext; intro i j
    simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    have hss : Polynomial.C s * Polynomial.C s⁻¹ = (1 : Polynomial K) := by
      rw [← map_mul, mul_inv_cancel₀ hs, map_one]
    calc Polynomial.X * Polynomial.C (A i j) + Polynomial.C s * Polynomial.C (B i j)
        = (Polynomial.C s * Polynomial.C s⁻¹) * Polynomial.X * Polynomial.C (A i j) +
            Polynomial.C s * Polynomial.C (B i j) := by rw [hss, one_mul]
      _ = Polynomial.C s * (Polynomial.C s⁻¹ * Polynomial.X * Polynomial.C (A i j) +
            Polynomial.C (B i j)) := by ring
  have hLHS : PencilDet A (s • B) =
      (Matrix.of (fun i j : Fin 3 =>
        Polynomial.X * Polynomial.C (A i j) + Polynomial.C ((s • B) i j))).det := rfl
  rw [hLHS, hsm, Matrix.det_smul, Fintype.card_fin, map_pow]

-- Normalization helper: every nonzero symmetric matrix has a unique nonzero scalar making it IsNormalized
private lemma existsUnique_smul_normalized {K : Type*} [Field K] {A : ConicMatrix K} (hA : A ≠ 0) :
    ∃! c : Kˣ, IsNormalized ((c : K) • A) := by
  classical
  -- Find lexicographically least (i, j) with A i j ≠ 0
  let idx : Fin 3 × Fin 3 → ℕ := fun p => 3 * p.1.val + p.2.val
  let nz : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => A p.1 p.2 ≠ 0
  have hnz : nz.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hA
    ext i j
    by_contra hne
    have hmem : (i, j) ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨⟨i₀, j₀⟩, hmem₀, hmin₀⟩ := Finset.exists_min_image nz idx hnz
  have hA0 : A i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  have hprev : ∀ k l : Fin 3, k < i₀ ∨ (k = i₀ ∧ l < j₀) → A k l = 0 := by
    intro k l hlt
    by_contra hne
    have hle := hmin₀ (k, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [idx] at hle
    rcases hlt with hk | ⟨rfl, hl⟩
    · have : k.val < i₀.val := hk
      have := l.isLt
      omega
    · have : l.val < j₀.val := hl
      omega
  refine ⟨Units.mk0 (A i₀ j₀)⁻¹ (inv_ne_zero hA0), ?_, ?_⟩
  · refine ⟨i₀, j₀, ?_, ?_⟩
    · simp [inv_mul_cancel₀ hA0]
    · intro k l hlt
      simp [hprev k l hlt]
  · rintro u ⟨i₁, j₁, hu1, huprev⟩
    have hi_eq : i₁ = i₀ ∧ j₁ = j₀ := by
      have hne1 : A i₁ j₁ ≠ 0 := by
        intro h0
        simp [h0] at hu1
      have h1 : ¬ (i₁ < i₀ ∨ (i₁ = i₀ ∧ j₁ < j₀)) := fun h => hne1 (hprev i₁ j₁ h)
      have h2 : ¬ (i₀ < i₁ ∨ (i₀ = i₁ ∧ j₀ < j₁)) := by
        intro h
        have := huprev i₀ j₀ h
        simp only [Matrix.smul_apply, smul_eq_mul] at this
        exact absurd (mul_eq_zero.mp this) (by push Not; exact ⟨u.ne_zero, hA0⟩)
      have hi1 : i₁.val = i₀.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact h1 (Or.inl h)
        · exact h2 (Or.inl h)
      have hi : i₁ = i₀ := Fin.ext hi1
      subst hi
      have hj1 : j₁.val = j₀.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact h1 (Or.inr ⟨rfl, h⟩)
        · exact h2 (Or.inr ⟨rfl, h⟩)
      exact ⟨rfl, Fin.ext hj1⟩
    rcases hi_eq with ⟨rfl, rfl⟩
    apply Units.ext
    simp only [Units.val_mk0]
    simp only [Matrix.smul_apply, smul_eq_mul] at hu1
    exact eq_inv_of_mul_eq_one_left hu1

-- Step 1: Cubic discriminant and MeetsTransversely equivalence
private def polyDisc3 {K : Type*} [CommRing K] (d0 d1 d2 d3 : K) : K :=
  d2 ^ 2 * d1 ^ 2 - 4 * d3 * d1 ^ 3 - 4 * d2 ^ 3 * d0 - 27 * d3 ^ 2 * d0 ^ 2 +
    18 * d3 * d2 * d1 * d0

private lemma polyDisc3_of_roots {L : Type*} [CommRing L] (d3 r1 r2 r3 : L) :
    polyDisc3 (-d3 * r1 * r2 * r3) (d3 * (r1 * r2 + r2 * r3 + r3 * r1))
      (-d3 * (r1 + r2 + r3)) d3 =
      d3 ^ 4 * (r1 - r2) ^ 2 * (r2 - r3) ^ 2 * (r3 - r1) ^ 2 := by
  unfold polyDisc3
  ring

private lemma polyDisc3_triangle {K : Type*} [Field K] (d0 d1 d2 d3 : K)
    (h4 : 4 * d0 * d2 = d1 ^ 2) :
    2 * d0 * polyDisc3 d0 d1 d2 d3 = d3 * d0 * (d1 ^ 3 - 54 * d3 * d0 ^ 2) := by
  unfold polyDisc3
  have h1 : 2 * d0 * (d2 ^ 2 * d1 ^ 2 - 4 * d3 * d1 ^ 3 - 4 * d2 ^ 3 * d0 -
      27 * d3 ^ 2 * d0 ^ 2 + 18 * d3 * d2 * d1 * d0) -
      d3 * d0 * (d1 ^ 3 - 54 * d3 * d0 ^ 2) =
      (4 * d0 * d2 - d1 ^ 2) * (9 * d3 * d0 * d1 - 2 * d2 ^ 2 * d0) := by ring
  rw [h4, sub_self, zero_mul] at h1
  exact sub_eq_zero.mp h1

-- Jacobi derivative of det(X A + B) at lam equals tr(adj(lam A + B) * A)
private lemma pencilDet_deriv_eval {L : Type*} [Field L] (A B : ConicMatrix L) (lam : L) :
    (PencilDet A B).derivative.eval lam =
      Matrix.trace (Matrix.adjugate (lam • A + B) * A) := by
  rw [pencilDet_eq_det3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.adjugate_fin_three, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul]
  ring

-- 2x2 minor identity for adjugate of a 3x3 matrix with det = 0
private lemma adjugate_minor_zero {L : Type*} [CommRing L] (M : ConicMatrix L)
    (hdet : M.det = 0) (i j k l : Fin 3) :
    M.adjugate i j * M.adjugate k l = M.adjugate i l * M.adjugate k j := by
  have hM : M.det = 0 := hdet
  simp only [Matrix.det_fin_three] at hM
  -- Reduce to i < k and j < l (only 9 cases!)
  suffices hlt : ∀ a b c d : Fin 3, a < c → b < d →
      M.adjugate a b * M.adjugate c d = M.adjugate a d * M.adjugate c b by
    rcases lt_trichotomy i k with hik | rfl | hki
    · rcases lt_trichotomy j l with hjl | rfl | hlj
      · exact hlt i j k l hik hjl
      · ring
      · exact (hlt i l k j hik hlj).symm
    · ring
    · rcases lt_trichotomy j l with hjl | rfl | hlj
      · have h := hlt k j i l hki hjl
        linear_combination -h
      · ring
      · have h := hlt k l i j hki hlj
        linear_combination h
  intro a b c d hac hbd
  fin_cases a <;> fin_cases c <;> try (exfalso; revert hac; decide)
  all_goals fin_cases b <;> fin_cases d <;> try (exfalso; revert hbd; decide)
  all_goals simp [Matrix.adjugate_fin_three]
  · linear_combination M 2 2 * hM
  · linear_combination -M 1 2 * hM
  · linear_combination M 0 2 * hM
  · linear_combination -M 2 1 * hM
  · linear_combination M 1 1 * hM
  · linear_combination -M 0 1 * hM
  · linear_combination M 2 0 * hM
  · linear_combination -M 1 0 * hM
  · linear_combination M 0 0 * hM

private lemma symm_adjugate_rank_one_or_zero {L : Type*} [Field L] (M : ConicMatrix L)
    (hMsym : M.IsSymm) (hdet : M.det = 0) (hanz : M.adjugate ≠ 0) :
    ∃ (x : Fin 3 → L) (c : L), x ≠ 0 ∧ c ≠ 0 ∧ M.mulVec x = 0 ∧
      (∀ i j, M.adjugate i j = c * x i * x j) ∧
      (∀ y : Fin 3 → L, M.mulVec y = 0 → ∃ t : L, y = t • x) := by
  have hadj_sym : M.adjugate.IsSymm := by
    calc M.adjugate.transpose = M.transpose.adjugate := Matrix.adjugate_transpose M
      _ = M.adjugate := by rw [hMsym.eq]
  have hex_diag : ∃ i₀ : Fin 3, M.adjugate i₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hanz
    ext i j
    have hsq : M.adjugate i j * M.adjugate j i = M.adjugate i i * M.adjugate j j :=
      adjugate_minor_zero M hdet i j j i
    have hji : M.adjugate j i = M.adjugate i j := hadj_sym.apply i j
    rw [hji, hall i, hall j, mul_zero] at hsq
    exact mul_self_eq_zero.mp hsq
  rcases hex_diag with ⟨i₀, hi₀⟩
  let x : Fin 3 → L := fun i => M.adjugate i i₀
  let c : L := (M.adjugate i₀ i₀)⁻¹
  have hxne : x ≠ 0 := fun h => hi₀ (congr_fun h i₀)
  have hcne : c ≠ 0 := inv_ne_zero hi₀
  have hMx : M.mulVec x = 0 := by
    have hmul := Matrix.mul_adjugate M
    rw [hdet, zero_smul] at hmul
    ext i
    have := congr_fun (congr_fun hmul i) i₀
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, x] using this
  have hadj_eq : ∀ i j, M.adjugate i j = c * x i * x j := by
    intro i j
    have h1 := adjugate_minor_zero M hdet i j i₀ i₀
    have hsym_j : M.adjugate i₀ j = M.adjugate j i₀ := hadj_sym.apply j i₀
    rw [hsym_j] at h1
    change M.adjugate i j = (M.adjugate i₀ i₀)⁻¹ * M.adjugate i i₀ * M.adjugate j i₀
    have h2 : M.adjugate i₀ i₀ * M.adjugate i j = M.adjugate i i₀ * M.adjugate j i₀ := by
      linear_combination h1
    rw [mul_assoc, ← h2, inv_mul_cancel_left₀ hi₀]
  refine ⟨x, c, hxne, hcne, hMx, hadj_eq, ?_⟩
  intro y hy
  refine ⟨y i₀ * c, ?_⟩
  ext k
  have hrow0 : M 0 0 * y 0 + M 0 1 * y 1 + M 0 2 * y 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hy 0
  have hrow1 : M 1 0 * y 0 + M 1 1 * y 1 + M 1 2 * y 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hy 1
  have hrow2 : M 2 0 * y 0 + M 2 1 * y 1 + M 2 2 * y 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hy 2
  have hkey : M.adjugate i₀ i₀ * y k = y i₀ * M.adjugate k i₀ := by
    fin_cases i₀ <;> fin_cases k <;> simp [Matrix.adjugate_fin_three]
    · ring
    · linear_combination M 2 2 * hrow1 - M 1 2 * hrow2
    · linear_combination -M 2 1 * hrow1 + M 1 1 * hrow2
    · linear_combination M 2 2 * hrow0 - M 0 2 * hrow2
    · ring
    · linear_combination -M 2 0 * hrow0 + M 0 0 * hrow2
    · linear_combination M 1 1 * hrow0 - M 0 1 * hrow1
    · linear_combination -M 1 0 * hrow0 + M 0 0 * hrow1
    · ring
  change y k = y i₀ * (M.adjugate i₀ i₀)⁻¹ * M.adjugate k i₀
  have : y i₀ * (M.adjugate i₀ i₀)⁻¹ * M.adjugate k i₀ =
      (M.adjugate i₀ i₀)⁻¹ * (y i₀ * M.adjugate k i₀) := by ring
  rw [this, ← hkey, inv_mul_cancel_left₀ hi₀]

-- If M.adjugate = 0 over alg closed field L, ker M has dimension >= 2, so Q(x) = x^T A x has a nonzero zero in ker M
private lemma exists_isotropic_in_ker_of_adjugate_zero {L : Type*} [Field L] [IsAlgClosed L]
    (M A : ConicMatrix L) (hMsym : M.IsSymm) (hanz : M.adjugate = 0) :
    ∃ x : Fin 3 → L, x ≠ 0 ∧ M.mulVec x = 0 ∧ dotProduct x (A.mulVec x) = 0 := by
  suffices h2 : ∃ u v : Fin 3 → L,
      M.mulVec u = 0 ∧ M.mulVec v = 0 ∧ (∀ s t : L, s • u + t • v = 0 → s = 0 ∧ t = 0) by
    rcases h2 with ⟨u, v, hMu, hMv, hind⟩
    let α : L := dotProduct u (A.mulVec u)
    let β : L := dotProduct u (A.mulVec v) + dotProduct v (A.mulVec u)
    let γ : L := dotProduct v (A.mulVec v)
    by_cases hα : α = 0
    · refine ⟨u, ?_, hMu, hα⟩
      intro hu0
      have := (hind 1 0 (by simp [hu0])).1
      exact one_ne_zero this
    · let p : Polynomial L := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
      have hdeg : p.degree ≠ 0 := by
        have hnd : p.natDegree = 2 := by
          have : p.coeff 2 = α := by simp [p, Polynomial.coeff_X_pow]
          have hle : p.natDegree ≤ 2 := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C]
            have h1 : k ≠ 2 := by omega
            have h2 : 1 ≠ k := by omega
            have h3 : k ≠ 0 := by omega
            simp [h1, h2, h3]
          have hge : 2 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [this]; exact hα)
          omega
        rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]
        decide
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hdeg
      refine ⟨s • u + v, ?_, ?_, ?_⟩
      · intro h0
        have := (hind s 1 (by simpa using h0)).2
        exact one_ne_zero this
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMu, hMv, smul_zero, add_zero]
      · have hval : α * s ^ 2 + β * s + γ = 0 := by
          simpa [p, Polynomial.IsRoot] using hs
        dsimp only [α, β, γ] at hval
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        linear_combination hval
  by_cases hM0 : M = 0
  · refine ⟨![1, 0, 0], ![0, 1, 0], by simp [hM0], by simp [hM0], ?_⟩
    intro s t h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · have hex_nz : ∃ i₀ j₀ : Fin 3, M i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hM0 (Matrix.ext fun i j => h i j)
    rcases hex_nz with ⟨i₀, j₀, hnz⟩
    have hprop : ∀ i j : Fin 3, M i j * M i₀ j₀ = M i j₀ * M i₀ j := by
      intro i j
      have hm : ∀ r c : Fin 3, M.adjugate r c = 0 := fun r c => congr_fun (congr_fun hanz r) c
      have h00 := hm 0 0; have h01 := hm 0 1; have h02 := hm 0 2
      have h10 := hm 1 0; have h11 := hm 1 1; have h12 := hm 1 2
      have h20 := hm 2 0; have h21 := hm 2 1; have h22 := hm 2 2
      simp [Matrix.adjugate_fin_three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
      fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | ring1 | (linear_combination h00; done) | (linear_combination -h00; done) |
          (linear_combination h01; done) | (linear_combination -h01; done) |
          (linear_combination h02; done) | (linear_combination -h02; done) |
          (linear_combination h10; done) | (linear_combination -h10; done) |
          (linear_combination h11; done) | (linear_combination -h11; done) |
          (linear_combination h12; done) | (linear_combination -h12; done) |
          (linear_combination h20; done) | (linear_combination -h20; done) |
          (linear_combination h21; done) | (linear_combination -h21; done) |
          (linear_combination h22; done) | (linear_combination -h22; done)
    -- Any vector x orthogonal to row i₀ satisfies M x = 0!
    have hker : ∀ x : Fin 3 → L, dotProduct (M i₀) x = 0 → M.mulVec x = 0 := by
      intro x hx
      ext i
      have hmul : M i₀ j₀ * (M.mulVec x i) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hx ⊢
        have h0 := hprop i 0
        have h1 := hprop i 1
        have h2 := hprop i 2
        linear_combination M i j₀ * hx + x 0 * h0 + x 1 * h1 + x 2 * h2
      exact (mul_eq_zero.mp hmul).resolve_left hnz
    -- Now pick the 2 obvious basis vectors of (row i₀)^⊥ depending on j₀!
    fin_cases j₀
    · let u : Fin 3 → L := ![-M i₀ 1, M i₀ 0, 0]
      let v : Fin 3 → L := ![-M i₀ 2, 0, M i₀ 0]
      refine ⟨u, v, hker u (by simp [u, dotProduct, Fin.sum_univ_three]; ring),
        hker v (by simp [v, dotProduct, Fin.sum_univ_three]; ring), ?_⟩
      intro s t h
      have h1 := congr_fun h 1
      have h2 := congr_fun h 2
      simp [u, v] at h1 h2
      exact ⟨h1.resolve_right hnz, h2.resolve_right hnz⟩
    · let u : Fin 3 → L := ![M i₀ 1, -M i₀ 0, 0]
      let v : Fin 3 → L := ![0, -M i₀ 2, M i₀ 1]
      refine ⟨u, v, hker u (by simp [u, dotProduct, Fin.sum_univ_three]; ring),
        hker v (by simp [v, dotProduct, Fin.sum_univ_three]; ring), ?_⟩
      intro s t h
      have h0 := congr_fun h 0
      have h2 := congr_fun h 2
      simp [u, v] at h0 h2
      exact ⟨h0.resolve_right hnz, h2.resolve_right hnz⟩
    · let u : Fin 3 → L := ![M i₀ 2, 0, -M i₀ 0]
      let v : Fin 3 → L := ![0, M i₀ 2, -M i₀ 1]
      refine ⟨u, v, hker u (by simp [u, dotProduct, Fin.sum_univ_three]; ring),
        hker v (by simp [v, dotProduct, Fin.sum_univ_three]; ring), ?_⟩
      intro s t h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp [u, v] at h0 h1
      exact ⟨h0.resolve_right hnz, h1.resolve_right hnz⟩

-- Equivalence: MeetsTransversely A B ↔ polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3) ≠ 0
private lemma meetsTransversely_iff_disc_ne_zero {K : Type*} [Field K]
    (A B : ConicMatrix K) (hAsym : A.IsSymm) (hBsym : B.IsSymm)
    (hAdet : A.det ≠ 0) :
    MeetsTransversely A B ↔
      polyDisc3 ((PencilDet A B).coeff 0) ((PencilDet A B).coeff 1)
        ((PencilDet A B).coeff 2) ((PencilDet A B).coeff 3) ≠ 0 := by
  set D := PencilDet A B
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let Abar : ConicMatrix L := A.map ι
  let Bbar : ConicMatrix L := B.map ι
  have hAbar_sym : Abar.IsSymm := by
    ext i j; simp [Abar, hAsym.apply i j]
  have hBbar_sym : Bbar.IsSymm := by
    ext i j; simp [Bbar, hBsym.apply i j]
  have hAbar_det : Abar.det ≠ 0 := by
    show (RingHom.mapMatrix ι A).det ≠ 0
    rw [← RingHom.map_det]; exact (map_ne_zero ι).mpr hAdet
  have hD_map : PencilDet Abar Bbar = D.map ι := by
    rw [pencilDet_eq_det3, show D = PencilDet A B from rfl, pencilDet_eq_det3]
    simp [Abar, Bbar, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
  have hD_form : D = Polynomial.C A.det * Polynomial.X ^ 3 +
      Polynomial.C (D.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (D.coeff 1) * Polynomial.X + Polynomial.C B.det :=
    pencilDet_coeff_explicit A B
  have hD3 : D.coeff 3 = A.det := by
    conv_lhs => rw [hD_form]
    simp [Polynomial.coeff_X_pow]
  have hD0 : D.coeff 0 = B.det := by
    conv_lhs => rw [hD_form]
    simp [Polynomial.coeff_X_pow]
  have hDmap_form : D.map ι =
      Polynomial.C (ι (D.coeff 3)) * Polynomial.X ^ 3 +
      Polynomial.C (ι (D.coeff 2)) * Polynomial.X ^ 2 +
      Polynomial.C (ι (D.coeff 1)) * Polynomial.X +
      Polynomial.C (ι (D.coeff 0)) := by
    conv_lhs => rw [hD_form]
    rw [← hD3, ← hD0]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
  have hdisc_iff : polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3) = 0 ↔
      ∃ lam : L, (PencilDet Abar Bbar).eval lam = 0 ∧ (PencilDet Abar Bbar).derivative.eval lam = 0 := by
    have hdeg3 : (D.map ι).natDegree = 3 := by
      have hne : ι (D.coeff 3) ≠ 0 := by rw [hD3]; exact (map_ne_zero ι).mpr hAdet
      have hle : (D.map ι).natDegree ≤ 3 := by
        rw [hDmap_form]
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        have h1 : k ≠ 3 := by omega
        have h2 : k ≠ 2 := by omega
        have h3 : 1 ≠ k := by omega
        have h4 : k ≠ 0 := by omega
        simp [h1, h2, h3, h4]
      have hc3 : (D.map ι).coeff 3 = ι (D.coeff 3) := by
        rw [hDmap_form]; simp [Polynomial.coeff_X_pow]
      have hge : 3 ≤ (D.map ι).natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc3]; exact hne)
      omega
    have hsplits : (D.map ι).Splits := IsAlgClosed.splits (D.map ι)
    have hcard : (D.map ι).roots.card = 3 := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hsplits] at hdeg3
      exact hdeg3
    obtain ⟨r1, r2, r3, hroots⟩ : ∃ r1 r2 r3 : L, (D.map ι).roots = {r1, r2, r3} := by
      rcases Multiset.card_eq_three.mp hcard with ⟨r1, r2, r3, h⟩
      exact ⟨r1, r2, r3, h⟩
    have hlc : (D.map ι).leadingCoeff = ι (D.coeff 3) := by
      rw [Polynomial.leadingCoeff, hdeg3, hDmap_form]
      simp [Polynomial.coeff_X_pow]
    have hfact : D.map ι = Polynomial.C (ι (D.coeff 3)) *
        ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
          (Polynomial.X - Polynomial.C r3)) := by
      have hp := hsplits.eq_prod_roots
      rw [hroots, hlc] at hp
      simpa [mul_assoc] using hp
    have hfact_exp : D.map ι =
        Polynomial.C (ι (D.coeff 3)) * Polynomial.X ^ 3 +
        Polynomial.C (-(ι (D.coeff 3)) * (r1 + r2 + r3)) * Polynomial.X ^ 2 +
        Polynomial.C (ι (D.coeff 3) * (r1 * r2 + r2 * r3 + r3 * r1)) * Polynomial.X +
        Polynomial.C (-(ι (D.coeff 3)) * r1 * r2 * r3) := by
      rw [hfact]
      simp only [map_add, map_mul, map_neg]
      ring
    have hcoeff0 : ι (D.coeff 0) = -(ι (D.coeff 3)) * r1 * r2 * r3 := by
      have := congr_arg (fun p => p.coeff 0) (hDmap_form.symm.trans hfact_exp)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
        ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one] at this
      exact this
    have hcoeff1 : ι (D.coeff 1) = ι (D.coeff 3) * (r1 * r2 + r2 * r3 + r3 * r1) := by
      have := congr_arg (fun p => p.coeff 1) (hDmap_form.symm.trans hfact_exp)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 3 by decide,
        show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
        ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one] at this
      exact this
    have hcoeff2 : ι (D.coeff 2) = -(ι (D.coeff 3)) * (r1 + r2 + r3) := by
      have := congr_arg (fun p => p.coeff 2) (hDmap_form.symm.trans hfact_exp)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (2 : ℕ) ≠ 3 by decide,
        show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
        ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one] at this
      exact this
    have hdisc_map : ι (polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3)) =
        (ι (D.coeff 3)) ^ 4 * (r1 - r2) ^ 2 * (r2 - r3) ^ 2 * (r3 - r1) ^ 2 := by
      have hmap : ι (polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3)) =
          polyDisc3 (ι (D.coeff 0)) (ι (D.coeff 1)) (ι (D.coeff 2)) (ι (D.coeff 3)) := by
        simp only [polyDisc3, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [hmap, hcoeff0, hcoeff1, hcoeff2]
      exact polyDisc3_of_roots (ι (D.coeff 3)) r1 r2 r3
    have hne3 : ι (D.coeff 3) ≠ 0 := by rw [hD3]; exact (map_ne_zero ι).mpr hAdet
    rw [hD_map]
    constructor
    · intro h0
      have h0' : (ι (D.coeff 3)) ^ 4 * (r1 - r2) ^ 2 * (r2 - r3) ^ 2 * (r3 - r1) ^ 2 = 0 := by
        rw [← hdisc_map, h0, map_zero]
      have hderiv : ∀ x : L, (D.map ι).derivative.eval x =
          ι (D.coeff 3) * ((x - r2) * (x - r3) + (x - r1) * (x - r3) + (x - r1) * (x - r2)) := by
        intro x
        rw [hfact]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one]
        ring
      rcases mul_eq_zero.mp h0' with h123 | h31
      · rcases mul_eq_zero.mp h123 with h12 | h23
        · rcases mul_eq_zero.mp h12 with h3pow | hr12
          · exact absurd (eq_zero_of_pow_eq_zero h3pow) hne3
          · have heq : r1 = r2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr12)
            refine ⟨r1, ?_, ?_⟩
            · rw [hfact]; simp
            · rw [hderiv r1, heq]; ring
        · have heq : r2 = r3 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h23)
          refine ⟨r2, ?_, ?_⟩
          · rw [hfact]; simp
          · rw [hderiv r2, heq]; ring
      · have heq : r3 = r1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h31)
        refine ⟨r1, ?_, ?_⟩
        · rw [hfact]; simp
        · rw [hderiv r1, heq]; ring
    · rintro ⟨lam, hlam, hlam'⟩
      have heval : ι (D.coeff 3) * ((lam - r1) * (lam - r2) * (lam - r3)) = 0 := by
        simpa [hfact] using hlam
      have hderiv : ι (D.coeff 3) *
          ((lam - r2) * (lam - r3) + (lam - r1) * (lam - r3) + (lam - r1) * (lam - r2)) = 0 := by
        rw [hfact] at hlam'
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one] at hlam'
        linear_combination hlam'
      have hprod0 := (mul_eq_zero.mp heval).resolve_left hne3
      have hsum0 := (mul_eq_zero.mp hderiv).resolve_left hne3
      have hmap0 : ι (polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3)) = 0 := by
        rw [hdisc_map]
        rcases mul_eq_zero.mp hprod0 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · have hr1 : lam = r1 := sub_eq_zero.mp h1
            subst hr1
            simp only [sub_self, zero_mul, add_zero] at hsum0
            rcases mul_eq_zero.mp hsum0 with h12' | h13'
            · rw [h12']; ring
            · have : r3 - lam = -(lam - r3) := by ring
              rw [this, h13']; ring
          · have hr2 : lam = r2 := sub_eq_zero.mp h2
            subst hr2
            simp only [sub_self, zero_mul, mul_zero, zero_add, add_zero] at hsum0
            rcases mul_eq_zero.mp hsum0 with h21' | h23'
            · have : r1 - lam = -(lam - r1) := by ring
              rw [this, h21']; ring
            · rw [h23']; ring
        · have hr3 : lam = r3 := sub_eq_zero.mp h3
          subst hr3
          simp only [sub_self, mul_zero, zero_add] at hsum0
          rcases mul_eq_zero.mp hsum0 with h31' | h32'
          · rw [h31']; ring
          · have : r2 - lam = -(lam - r2) := by ring
            rw [this, h32']; ring
      exact (map_eq_zero ι).mp hmap0
  -- Now prove ¬ MeetsTransversely A B ↔ ∃ lam, D(lam) = 0 ∧ D'(lam) = 0!
  rw [← not_iff_not, not_not, hdisc_iff]
  constructor
  · intro hnot
    unfold MeetsTransversely at hnot
    dsimp only at hnot
    push Not at hnot
    rcases hnot with ⟨x, hxne, hxA, hxB, hprop⟩
    have hAx_ne : Abar.mulVec x ≠ 0 := by
      intro h0
      have := congr_arg (Matrix.mulVec Abar.adjugate) h0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] at this
      apply hxne
      ext i
      have hi := congr_fun this i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hAbar_det
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, (Abar.mulVec x) i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hAx_ne (funext h)
    let lam : L := -((Bbar.mulVec x) i₀) / (Abar.mulVec x) i₀
    let M : ConicMatrix L := lam • Abar + Bbar
    have hMx : M.mulVec x = 0 := by
      ext j
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      have hp : (Abar.mulVec x) i₀ * (Bbar.mulVec x) j = (Abar.mulVec x) j * (Bbar.mulVec x) i₀ :=
        hprop i₀ j
      have hmul : (Abar.mulVec x) i₀ * (lam * (Abar.mulVec x) j + (Bbar.mulVec x) j) = 0 := by
        have hlam : (Abar.mulVec x) i₀ * lam = -((Bbar.mulVec x) i₀) := by
          dsimp only [lam]
          exact mul_div_cancel₀ _ hi₀
        linear_combination (Abar.mulVec x) j * hlam + hp
      exact (mul_eq_zero.mp hmul).resolve_left hi₀
    have hMdet : M.det = 0 := by
      by_contra hne
      have := congr_arg (Matrix.mulVec M.adjugate) hMx
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] at this
      apply hxne
      ext i
      have hi := congr_fun this i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hne
    have hEval : (PencilDet Abar Bbar).eval lam = 0 := by
      rw [pencilDet_eval, hMdet]
    have hDeriv : (PencilDet Abar Bbar).derivative.eval lam = 0 := by
      rw [pencilDet_deriv_eval]
      by_cases hadj : M.adjugate = 0
      · rw [hadj, Matrix.zero_mul, Matrix.trace_zero]
      · have hMsym : M.IsSymm := by
          simp only [M, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hAbar_sym.eq, hBbar_sym.eq]
        obtain ⟨x₀, c, _, _, _, hadj_eq, hker_uniq⟩ :=
          symm_adjugate_rank_one_or_zero M hMsym hMdet hadj
        obtain ⟨t, ht⟩ := hker_uniq x hMx
        have htne : t ≠ 0 := by
          intro ht0; subst ht0; simp at ht; exact hxne ht
        have hx0A : dotProduct x₀ (Abar.mulVec x₀) = 0 := by
          rw [ht, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hxA
          have h1 := (mul_eq_zero.mp hxA).resolve_left htne
          exact (mul_eq_zero.mp h1).resolve_left htne
        have htr : Matrix.trace (M.adjugate * Abar) = c * dotProduct x₀ (Abar.mulVec x₀) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hadj_eq,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        rw [htr, hx0A, mul_zero]
    exact ⟨lam, hEval, hDeriv⟩
  · rintro ⟨lam, hEval, hDeriv⟩
    let M : ConicMatrix L := lam • Abar + Bbar
    have hMsym : M.IsSymm := by
      simp only [M, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hAbar_sym.eq, hBbar_sym.eq]
    have hMdet : M.det = 0 := by
      rw [← pencilDet_eval, hEval]
    have hex_x : ∃ x : Fin 3 → L, x ≠ 0 ∧ M.mulVec x = 0 ∧ dotProduct x (Abar.mulVec x) = 0 := by
      by_cases hadj : M.adjugate = 0
      · exact exists_isotropic_in_ker_of_adjugate_zero M Abar hMsym hadj
      · obtain ⟨x₀, c, hx₀ne, hcne, hMx₀, hadj_eq, _⟩ :=
          symm_adjugate_rank_one_or_zero M hMsym hMdet hadj
        rw [pencilDet_deriv_eval] at hDeriv
        have htr : Matrix.trace (M.adjugate * Abar) = c * dotProduct x₀ (Abar.mulVec x₀) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hadj_eq,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        rw [htr] at hDeriv
        exact ⟨x₀, hx₀ne, hMx₀, (mul_eq_zero.mp hDeriv).resolve_left hcne⟩
    rcases hex_x with ⟨x, hxne, hMx, hxA⟩
    have hBx_eq : Bbar.mulVec x = (-lam) • (Abar.mulVec x) := by
      ext i
      have hi := congr_fun hMx i
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination hi
    have hxB : dotProduct x (Bbar.mulVec x) = 0 := by
      rw [hBx_eq, dotProduct_smul, hxA, smul_zero]
    unfold MeetsTransversely
    dsimp only
    push Not
    refine ⟨x, hxne, hxA, hxB, fun i j => ?_⟩
    rw [hBx_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

-- Step 2: Every invertible symmetric 3x3 matrix over a finite field of odd char is congruent to c • A0
private lemma exists_isotropic_vec_fin3 {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (A : ConicMatrix K) (hAsym : A.IsSymm) (hAdet : A.det ≠ 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ dotProduct v (A.mulVec v) = 0 := by
  classical
  have hsq_solve : ∀ d0 d1 d2 : K, d0 ≠ 0 → d1 ≠ 0 → ∃ x y : K, d0 * x ^ 2 + d1 * y ^ 2 + d2 = 0 := by
    intro d0 d1 d2 hd0 hd1
    let S1 : Finset K := Finset.univ.image fun x : K => d0 * x ^ 2
    let S2 : Finset K := Finset.univ.image fun y : K => -(d1 * y ^ 2 + d2)
    have hcard_sq : ∀ c : K, c ≠ 0 → ∀ b : K,
        Fintype.card K + 1 ≤ 2 * (Finset.univ.image fun x : K => c * x ^ 2 + b).card := by
      intro c hc b
      have hpart : Fintype.card K = ∑ z ∈ Finset.univ.image (fun x : K => c * x ^ 2 + b),
          (Finset.univ.filter fun x : K => c * x ^ 2 + b = z).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_filter, true_and, true_iff]
          exact ⟨c * x ^ 2 + b, ⟨x, rfl⟩, rfl⟩
        · intro z₁ _ z₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hfib_le2 : ∀ z ∈ Finset.univ.image (fun x : K => c * x ^ 2 + b),
          (Finset.univ.filter fun x : K => c * x ^ 2 + b = z).card ≤ 2 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x₀, _, rfl⟩
        have hsub : Finset.univ.filter (fun x : K => c * x ^ 2 + b = c * x₀ ^ 2 + b) ⊆ {x₀, -x₀} := by
          intro x hx
          have heq := (Finset.mem_filter.mp hx).2
          have hsq : x ^ 2 = x₀ ^ 2 := by
            have : c * (x ^ 2 - x₀ ^ 2) = 0 := by linear_combination heq
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hb_mem : b ∈ Finset.univ.image (fun x : K => c * x ^ 2 + b) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have hfib_b : (Finset.univ.filter fun x : K => c * x ^ 2 + b = b).card = 1 := by
        have heq : Finset.univ.filter (fun x : K => c * x ^ 2 + b = b) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            add_eq_right, mul_eq_zero, hc, false_or, sq_eq_zero_iff]
        rw [heq, Finset.card_singleton]
      have hsum_le : ∑ z ∈ Finset.univ.image (fun x : K => c * x ^ 2 + b),
          (Finset.univ.filter fun x : K => c * x ^ 2 + b = z).card ≤
          1 + 2 * ((Finset.univ.image fun x : K => c * x ^ 2 + b).card - 1) := by
        rw [← Finset.add_sum_erase _ _ hb_mem, hfib_b]
        have hle : ∑ z ∈ (Finset.univ.image fun x : K => c * x ^ 2 + b).erase b,
            (Finset.univ.filter fun x : K => c * x ^ 2 + b = z).card ≤
            ∑ _z ∈ (Finset.univ.image fun x : K => c * x ^ 2 + b).erase b, 2 :=
          Finset.sum_le_sum fun z hz => hfib_le2 z (Finset.mem_of_mem_erase hz)
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb_mem, mul_comm] at hle
        omega
      have hpos : 1 ≤ (Finset.univ.image fun x : K => c * x ^ 2 + b).card :=
        Finset.card_pos.mpr ⟨b, hb_mem⟩
      omega
    have hS1 : Fintype.card K + 1 ≤ 2 * S1.card := by
      simpa [S1] using hcard_sq d0 hd0 0
    have hS2 : Fintype.card K + 1 ≤ 2 * S2.card := by
      have hneg : (-d1) ≠ 0 := neg_ne_zero.mpr hd1
      have hEq : S2 = Finset.univ.image (fun y : K => (-d1) * y ^ 2 + (-d2)) := by
        ext z; simp only [S2, Finset.mem_image, Finset.mem_univ, true_and]; constructor <;>
          (rintro ⟨y, rfl⟩; exact ⟨y, by ring⟩)
      rw [hEq]
      exact hcard_sq (-d1) hneg (-d2)
    have hnotdisj : ¬ Disjoint S1 S2 := by
      intro hdisj
      have hu := Finset.card_union_of_disjoint hdisj
      have hle : (S1 ∪ S2).card ≤ Fintype.card K := Finset.card_le_univ _
      omega
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨z, hz1, hz2⟩
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, _, hy⟩
    exact ⟨x, y, by linear_combination -hy⟩
  rw [eq_symMat_of_isSymm hAsym] at hAdet ⊢
  set a := A 0 0; set b := A 0 1; set c := A 0 2; set d := A 1 1; set e := A 1 2; set f := A 2 2
  by_cases ha : a = 0
  · refine ⟨![1, 0, 0], by intro h; exact one_ne_zero (congr_fun h 0), ?_⟩
    simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha]
  · let d' : K := d - b ^ 2 / a
    let e' : K := e - b * c / a
    let f' : K := f - c ^ 2 / a
    have hdet' : a * (d' * f' - e' ^ 2) ≠ 0 := by
      have heq : a * (d' * f' - e' ^ 2) = (symMat a b c d e f).det := by
        rw [symMat_det]; simp only [d', e', f']; field_simp; ring
      rwa [heq]
    have h22 : d' * f' - e' ^ 2 ≠ 0 := (mul_ne_zero_iff.mp hdet').2
    by_cases hd' : d' = 0
    · refine ⟨![-b / a, 1, 0], by intro h; exact one_ne_zero (congr_fun h 1), ?_⟩
      simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have : d = b ^ 2 / a := sub_eq_zero.mp hd'
      rw [this]; field_simp; ring
    · let f'' : K := f' - e' ^ 2 / d'
      have hf'' : f'' ≠ 0 := by
        intro h0
        apply h22
        have : f' = e' ^ 2 / d' := sub_eq_zero.mp h0
        rw [this]; field_simp; ring
      obtain ⟨x, y, hxy⟩ := hsq_solve a d' f'' ha hd'
      let z0 : K := x - (b / a) * (y - e' / d') - (c / a)
      let z1 : K := y - e' / d'
      let z2 : K := 1
      refine ⟨![z0, z1, z2], by intro h; exact one_ne_zero (congr_fun h 2), ?_⟩
      simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hadb : a * d - b ^ 2 ≠ 0 := by
        intro h0
        apply hd'
        dsimp only [d']
        field_simp [ha]
        linear_combination h0
      have hquad : z0 * (a * z0 + b * z1 + c * z2) + z1 * (b * z0 + d * z1 + e * z2) +
          z2 * (c * z0 + e * z1 + f * z2) = a * x ^ 2 + d' * y ^ 2 + f'' := by
        simp only [z0, z1, z2, f'', d', e', f']
        field_simp [ha, hadb]
        ring
      rw [hquad, hxy]

private lemma exists_congruent_A0 {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (A : ConicMatrix K) (hAsym : A.IsSymm) (hAdet : A.det ≠ 0) :
    ∃ (P : ConicMatrix K) (c : K), P.det ≠ 0 ∧ c ≠ 0 ∧ P.transpose * A * P = c • A0 K := by
  obtain ⟨v1, hv1_ne, hv1_iso⟩ := exists_isotropic_vec_fin3 h2 A hAsym hAdet
  have hAv1_ne : A.mulVec v1 ≠ 0 := by
    intro h0
    have := congr_arg (Matrix.mulVec A.adjugate) h0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at this
    apply hv1_ne; ext i
    exact (mul_eq_zero.mp (by simpa using congr_fun this i)).resolve_left hAdet
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, (A.mulVec v1) i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hAv1_ne (funext h)
  let w : Fin 3 → K := fun i => if i = i₀ then ((A.mulVec v1) i₀)⁻¹ else 0
  have hw1 : dotProduct w (A.mulVec v1) = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_three]
    fin_cases i₀ <;> simp_all [inv_mul_cancel₀]
  have h1w : dotProduct v1 (A.mulVec w) = 1 := by
    have hsym : dotProduct v1 (A.mulVec w) = dotProduct w (A.mulVec v1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h10 : A 1 0 = A 0 1 := hAsym.apply 0 1
      have h20 : A 2 0 = A 0 2 := hAsym.apply 0 2
      have h21 : A 2 1 = A 1 2 := hAsym.apply 1 2
      rw [h10, h20, h21]; ring
    rw [hsym, hw1]
  let α : K := dotProduct w (A.mulVec w) / 2
  let v3 : Fin 3 → K := w - α • v1
  have hv13 : dotProduct v1 (A.mulVec v3) = 1 := by
    simp only [v3, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h1w, hv1_iso, mul_zero, sub_zero]
  have hv31 : dotProduct v3 (A.mulVec v1) = 1 := by
    simp only [v3, sub_dotProduct, smul_dotProduct, smul_eq_mul, hw1, hv1_iso, mul_zero, sub_zero]
  have hv33 : dotProduct v3 (A.mulVec v3) = 0 := by
    simp only [v3, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hw1, h1w, hv1_iso, mul_zero, sub_zero]
    simp only [α]; field_simp; ring
  let u1 := A.mulVec v1
  let u3 := A.mulVec v3
  let v2 : Fin 3 → K := ![u1 1 * u3 2 - u1 2 * u3 1, u1 2 * u3 0 - u1 0 * u3 2, u1 0 * u3 1 - u1 1 * u3 0]
  have hv21 : dotProduct v2 (A.mulVec v1) = 0 := by
    change dotProduct v2 u1 = 0
    simp [v2, dotProduct, Fin.sum_univ_three]
    ring
  have hv23 : dotProduct v2 (A.mulVec v3) = 0 := by
    change dotProduct v2 u3 = 0
    simp [v2, dotProduct, Fin.sum_univ_three]
    ring
  have hv12 : dotProduct v1 (A.mulVec v2) = 0 := by
    have hsym : dotProduct v1 (A.mulVec v2) = dotProduct v2 (A.mulVec v1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h10 : A 1 0 = A 0 1 := hAsym.apply 0 1
      have h20 : A 2 0 = A 0 2 := hAsym.apply 0 2
      have h21 : A 2 1 = A 1 2 := hAsym.apply 1 2
      rw [h10, h20, h21]; ring
    rw [hsym, hv21]
  have hv32 : dotProduct v3 (A.mulVec v2) = 0 := by
    have hsym : dotProduct v3 (A.mulVec v2) = dotProduct v2 (A.mulVec v3) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h10 : A 1 0 = A 0 1 := hAsym.apply 0 1
      have h20 : A 2 0 = A 0 2 := hAsym.apply 0 2
      have h21 : A 2 1 = A 1 2 := hAsym.apply 1 2
      rw [h10, h20, h21]; ring
    rw [hsym, hv23]
  have hv2_ne : v2 ≠ 0 := by
    intro h0
    have hc0 : u1 1 * u3 2 - u1 2 * u3 1 = 0 := by simpa [v2] using congr_fun h0 0
    have hc1 : u1 2 * u3 0 - u1 0 * u3 2 = 0 := by simpa [v2] using congr_fun h0 1
    have hc2 : u1 0 * u3 1 - u1 1 * u3 0 = 0 := by simpa [v2] using congr_fun h0 2
    have h1 : u1 i₀ * (dotProduct v1 u3) = u3 i₀ * (dotProduct v1 u1) := by
      simp only [dotProduct, Fin.sum_univ_three]
      fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination v1 1 * hc2 - v1 2 * hc1
      · linear_combination -v1 0 * hc2 + v1 2 * hc0
      · linear_combination v1 0 * hc1 - v1 1 * hc0
    have hu1 : dotProduct v1 u1 = 0 := hv1_iso
    have hu3 : dotProduct v1 u3 = 1 := hv13
    rw [hu3, hu1, mul_one, mul_zero] at h1
    exact hi₀ h1
  let Q : ConicMatrix K := Matrix.of fun i j => match j with
    | 0 => v1 i
    | 1 => v2 i
    | 2 => v3 i
  have hQ_det : Q.det ≠ 0 := by
    intro hQ0
    have hinj : ∀ y : Fin 3 → K, Q.mulVec y = 0 → y = 0 := by
      intro y hy
      have hcomb : y 0 • v1 + y 1 • v2 + y 2 • v3 = 0 := by
        ext i
        have hi := congr_fun hy i
        simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      have hy0 : y 0 = 0 := by
        have := congr_arg (fun z => dotProduct z (A.mulVec v3)) hcomb
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
          hv13, hv23, hv33, mul_one, mul_zero, add_zero] at this
        exact this
      have hy2 : y 2 = 0 := by
        have := congr_arg (fun z => dotProduct z (A.mulVec v1)) hcomb
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
          hv1_iso, hv21, hv31, mul_one, mul_zero, zero_add] at this
        exact this
      rw [hy0, hy2, zero_smul, zero_smul, zero_add, add_zero] at hcomb
      have hy1 : y 1 = 0 := by
        by_contra hne
        apply hv2_ne
        ext i
        have := congr_fun hcomb i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hne
      ext i; fin_cases i <;> assumption
    have hker := Matrix.exists_mulVec_eq_zero_iff.mpr hQ0
    rcases hker with ⟨y, hyne, hy0⟩
    exact hyne (hinj y hy0)
  let c : K := -(dotProduct v2 (A.mulVec v2))
  have hQ_prod : Q.transpose * A * Q = !![0, 0, 1; 0, -c, 0; 1, 0, 0] := by
    ext i j
    have hentry : (Q.transpose * A * Q) i j = dotProduct (fun k => Q k i) (A.mulVec (fun k => Q k j)) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hentry]
    fin_cases i <;> fin_cases j <;>
      simp [Q, c, hv1_iso, hv12, hv13, hv21, hv23, hv31, hv32, hv33]
  have hc_ne : c ≠ 0 := by
    have hdet_eq : (Q.transpose * A * Q).det = c := by
      rw [hQ_prod]; simp [Matrix.det_fin_three]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_eq
    rw [← hdet_eq]
    exact mul_ne_zero (mul_ne_zero hQ_det hAdet) hQ_det
  let Dmat : ConicMatrix K := !![c, 0, 0; 0, 1, 0; 0, 0, 1]
  let P : ConicMatrix K := Q * Dmat
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    have hD : Dmat.det = c := by simp [Dmat, Matrix.det_fin_three]
    rw [hD]
    exact mul_ne_zero hQ_det hc_ne
  refine ⟨P, c, hP_det, hc_ne, ?_⟩
  have hP_eq : P.transpose * A * P = Dmat.transpose * (Q.transpose * A * Q) * Dmat := by
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hP_eq, hQ_prod]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dmat, A0, Matrix.mul_apply, Fin.sum_univ_three]

-- Step 3: Count invertible symmetric 3x3 matrices over K: (q^5 - q^2) * (q - 1)
private lemma card_invertible_symm (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    (Finset.univ.filter fun M : ConicMatrix K => M.IsSymm ∧ M.det ≠ 0).card =
      (q ^ 5 - q ^ 2) * (q - 1) := by
  classical
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Bijection with 6-tuples (a, b, c, d, e, f) with det(symMat a b c d e f) ≠ 0
  let S : Finset (K × K × K × K × K × K) :=
    Finset.univ.filter fun t =>
      t.1 * t.2.2.2.1 * t.2.2.2.2.2 + 2 * t.2.1 * t.2.2.1 * t.2.2.2.2.1 -
        t.1 * t.2.2.2.2.1 ^ 2 - t.2.1 ^ 2 * t.2.2.2.2.2 - t.2.2.1 ^ 2 * t.2.2.2.1 ≠ 0
  have hbij : (Finset.univ.filter fun M : ConicMatrix K => M.IsSymm ∧ M.det ≠ 0).card = S.card := by
    refine Finset.card_bij
      (fun M _ => (M 0 0, M 0 1, M 0 2, M 1 1, M 1 2, M 2 2)) ?_ ?_ ?_
    · intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨hsym, hdet⟩
      rw [eq_symMat_of_isSymm hsym, symMat_det] at hdet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet⟩
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 := (Finset.mem_filter.mp hM₁).2.1
      have h2 := (Finset.mem_filter.mp hM₂).2.1
      rw [eq_symMat_of_isSymm h1, eq_symMat_of_isSymm h2]
      rcases Prod.mk.inj heq with ⟨ha, heq⟩
      rcases Prod.mk.inj heq with ⟨hb, heq⟩
      rcases Prod.mk.inj heq with ⟨hc, heq⟩
      rcases Prod.mk.inj heq with ⟨hd, heq⟩
      rcases Prod.mk.inj heq with ⟨he, hf⟩
      rw [ha, hb, hc, hd, he, hf]
    · intro t ht
      rcases t with ⟨a, b, c, d, e, f⟩
      have hdet := (Finset.mem_filter.mp ht).2
      refine ⟨symMat a b c d e f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, symMat_isSymm _ _ _ _ _ _,
        by rw [symMat_det]; exact hdet⟩, ?_⟩
      simp [symMat]
  rw [hbij]
  -- Split S into a ≠ 0 and a = 0
  let S_nz := S.filter fun t => t.1 ≠ 0
  let S_z := S.filter fun t => t.1 = 0
  have hsplit : S.card = S_nz.card + S_z.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  -- Count S_nz: for fixed a ≠ 0, b, c, shift (d, e, f) -> (d', e', f') with d' f' - e'^2 ≠ 0 (count q^2 (q - 1))
  have hcard_2x2 : (Finset.univ.filter fun u : K × K × K => u.1 * u.2.2 - u.2.1 ^ 2 ≠ 0).card =
      q ^ 2 * (q - 1) := by
    let T := Finset.univ.filter fun u : K × K × K => u.1 * u.2.2 - u.2.1 ^ 2 ≠ 0
    let T1 := T.filter fun u => u.1 ≠ 0
    let T0 := T.filter fun u => u.1 = 0
    have hT : T.card = T1.card + T0.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [T1, T0, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hT1 : T1.card = (q - 1) * q * (q - 1) := by
      let Knz : Finset K := Finset.univ.filter (· ≠ 0)
      have hKnz : Knz.card = q - 1 := by
        have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hbij1 : T1.card = (Knz ×ˢ (Finset.univ : Finset K) ×ˢ Knz).card := by
        refine Finset.card_bij (fun u _ => (u.1, u.2.1, u.1 * u.2.2 - u.2.1 ^ 2)) ?_ ?_ ?_
        · intro u hu
          have hu1 := (Finset.mem_filter.mp hu).2
          have hudet := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hudet⟩⟩⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have ha1 := (Finset.mem_filter.mp hu₁).2
          rcases Prod.mk.inj heq with ⟨h1, heq⟩
          rcases Prod.mk.inj heq with ⟨h2, h3⟩
          rcases u₁ with ⟨a₁, e₁, f₁⟩; rcases u₂ with ⟨a₂, e₂, f₂⟩
          dsimp at h1 h2 h3 ha1
          subst h1; subst h2
          have hf : f₁ = f₂ := by
            have : a₁ * (f₁ - f₂) = 0 := by linear_combination h3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha1)
          rw [hf]
        · intro w hw
          rcases w with ⟨a, e, z⟩
          rcases Finset.mem_product.mp hw with ⟨ha, hw2⟩
          rcases Finset.mem_product.mp hw2 with ⟨_, hz⟩
          have ha' := (Finset.mem_filter.mp ha).2
          have hz' := (Finset.mem_filter.mp hz).2
          refine ⟨(a, e, (z + e ^ 2) / a), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha'⟩
            dsimp; rw [mul_div_cancel₀ _ ha']; simpa using hz'
          · dsimp; rw [mul_div_cancel₀ _ ha']; simp
      rw [hbij1, Finset.card_product, Finset.card_product, hKnz, Finset.card_univ]
      ring
    have hT0 : T0.card = (q - 1) * q := by
      let Knz : Finset K := Finset.univ.filter (· ≠ 0)
      have hKnz : Knz.card = q - 1 := by
        have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hbij0 : T0.card = (Knz ×ˢ (Finset.univ : Finset K)).card := by
        refine Finset.card_bij (fun u _ => (u.2.1, u.2.2)) ?_ ?_ ?_
        · intro u hu
          have ha0 := (Finset.mem_filter.mp hu).2
          have hudet := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          rw [ha0, zero_mul, zero_sub, neg_ne_zero] at hudet
          have hu21 : u.2.1 ≠ 0 := fun h0 => hudet (by rw [h0, zero_pow (by decide)])
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu21⟩, Finset.mem_univ _⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have ha1 := (Finset.mem_filter.mp hu₁).2
          have ha2 := (Finset.mem_filter.mp hu₂).2
          rcases u₁ with ⟨a₁, e₁, f₁⟩; rcases u₂ with ⟨a₂, e₂, f₂⟩
          dsimp at ha1 ha2 heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [ha1, ha2]
        · intro w hw
          rcases w with ⟨e, f⟩
          have he := (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2
          refine ⟨(0, e, f), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
          simp [he]
      rw [hbij0, Finset.card_product, hKnz, Finset.card_univ]
    rw [hT, hT1, hT0]
    have : (q - 1) * q * (q - 1) + (q - 1) * q = (q - 1) * q * ((q - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    ring
  have hSnz : S_nz.card = q ^ 4 * (q - 1) ^ 2 := by
    let Knz : Finset K := Finset.univ.filter (· ≠ 0)
    let T2 := Finset.univ.filter fun u : K × K × K => u.1 * u.2.2 - u.2.1 ^ 2 ≠ 0
    have hKnz : Knz.card = q - 1 := by
      have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hbij_nz : S_nz.card = ((Knz ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K)) ×ˢ T2).card := by
      refine Finset.card_bij
        (fun t _ => ((t.1, t.2.1, t.2.2.1),
          (t.2.2.2.1 - t.2.1 ^ 2 / t.1, t.2.2.2.2.1 - t.2.1 * t.2.2.1 / t.1,
            t.2.2.2.2.2 - t.2.2.1 ^ 2 / t.1))) ?_ ?_ ?_
      · intro t ht
        rcases t with ⟨a, b, c, d, e, f⟩
        have ha := (Finset.mem_filter.mp ht).2
        have hdet := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        dsimp at ha hdet ⊢
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp
        intro h0
        apply hdet
        have : a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d =
            a * ((d - b ^ 2 / a) * (f - c ^ 2 / a) - (e - b * c / a) ^ 2) := by
          field_simp; ring
        rw [this, h0, mul_zero]
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
        rcases Prod.mk.inj heq with ⟨hL, hR⟩
        rcases Prod.mk.inj hL with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hR with ⟨hd, hef⟩
        rcases Prod.mk.inj hef with ⟨he, hf⟩
        dsimp at hd he hf
        have hd' : d₁ = d₂ := by linear_combination hd
        have he' : e₁ = e₂ := by linear_combination he
        have hf' : f₁ = f₂ := by linear_combination hf
        rw [hd', he', hf']
      · intro w hw
        rcases w with ⟨⟨a, b, c⟩, ⟨d', e', f'⟩⟩
        rcases Finset.mem_product.mp hw with ⟨hL, hR⟩
        have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hL).1).2
        have h2 := (Finset.mem_filter.mp hR).2
        dsimp at ha h2
        refine ⟨(a, b, c, d' + b ^ 2 / a, e' + b * c / a, f' + c ^ 2 / a), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
          dsimp
          have : a * (d' + b ^ 2 / a) * (f' + c ^ 2 / a) + 2 * b * c * (e' + b * c / a) -
              a * (e' + b * c / a) ^ 2 - b ^ 2 * (f' + c ^ 2 / a) - c ^ 2 * (d' + b ^ 2 / a) =
              a * (d' * f' - e' ^ 2) := by field_simp; ring
          rw [this]
          exact mul_ne_zero ha h2
        · simp
    rw [hbij_nz, Finset.card_product, Finset.card_product, Finset.card_product,
        hKnz, Finset.card_univ, hcard_2x2]
    ring
  have hSz : S_z.card = (q ^ 2 - 1) * q ^ 2 * (q - 1) := by
    let BC : Finset (K × K) := Finset.univ.filter fun bc => bc ≠ (0, 0)
    let Knz : Finset K := Finset.univ.filter (· ≠ 0)
    have hKnz : Knz.card = q - 1 := by
      have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hBC : BC.card = q ^ 2 - 1 := by
      have : BC = Finset.univ.erase (0, 0) := by ext p; simp [BC]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
      change q * q - 1 = q ^ 2 - 1
      rw [sq]
    have hbij_z : S_z.card = (BC ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K) ×ˢ Knz).card := by
      -- For (b, c) ≠ (0, 0): if b ≠ 0, map to ((b, c), e, d, det); if b = 0 (so c ≠ 0), map to ((b, c), e, f, det)!
      refine Finset.card_bij
        (fun t _ => ((t.2.1, t.2.2.1), t.2.2.2.2.1,
          (if t.2.1 ≠ 0 then t.2.2.2.1 else t.2.2.2.2.2),
          2 * t.2.1 * t.2.2.1 * t.2.2.2.2.1 - t.2.1 ^ 2 * t.2.2.2.2.2 - t.2.2.1 ^ 2 * t.2.2.2.1))
        ?_ ?_ ?_
      · intro t ht
        rcases t with ⟨a, b, c, d, e, f⟩
        have ha := (Finset.mem_filter.mp ht).2
        have hdet := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        dsimp at ha hdet ⊢
        rw [ha] at hdet
        have hdet' : 2 * b * c * e - b ^ 2 * f - c ^ 2 * d ≠ 0 := by
          simpa using hdet
        have hbc : (b, c) ≠ (0, 0) := by
          intro h0; rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp at hdet'
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet'⟩⟩⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
        have ha1 := (Finset.mem_filter.mp ht₁).2
        have ha2 := (Finset.mem_filter.mp ht₂).2
        have hdet1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        dsimp at ha1 ha2 hdet1 heq
        subst ha1; subst ha2
        rcases Prod.mk.inj heq with ⟨hbc, heq⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq⟩
        rcases Prod.mk.inj heq with ⟨hdf, hdeteq⟩
        by_cases hb : b₁ ≠ 0
        · rw [if_pos hb, if_pos hb] at hdf
          subst hdf
          have hf : f₁ = f₂ := by
            have : b₁ ^ 2 * (f₁ - f₂) = 0 := by linear_combination -hdeteq
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb))
          rw [hf]
        · push Not at hb
          subst hb
          simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hdf
          subst hdf
          have hc : c₁ ≠ 0 := by
            intro hc0; subst hc0; simp at hdet1
          have hd : d₁ = d₂ := by
            have : c₁ ^ 2 * (d₁ - d₂) = 0 := by linear_combination -hdeteq
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc))
          rw [hd]
      · intro w hw
        rcases w with ⟨⟨b, c⟩, e, u, z⟩
        rcases Finset.mem_product.mp hw with ⟨hbc, hw2⟩
        rcases Finset.mem_product.mp hw2 with ⟨_, hw3⟩
        rcases Finset.mem_product.mp hw3 with ⟨_, hz⟩
        have hbc' := (Finset.mem_filter.mp hbc).2
        have hz' := (Finset.mem_filter.mp hz).2
        by_cases hb : b ≠ 0
        · let f : K := (2 * b * c * e - c ^ 2 * u - z) / b ^ 2
          refine ⟨(0, b, c, u, e, f), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            dsimp [f]
            have : 0 * u * f + 2 * b * c * e - 0 * e ^ 2 - b ^ 2 * f - c ^ 2 * u = z := by
              simp only [f]; field_simp; ring
            rw [this]; exact hz'
          · simp only [Prod.mk.injEq, true_and]
            refine ⟨if_pos hb, ?_⟩
            simp only [f]; field_simp; ring
        · push Not at hb
          subst hb
          have hc : c ≠ 0 := fun hc0 => hbc' (Prod.ext rfl hc0)
          let d : K := (-z) / c ^ 2
          refine ⟨(0, 0, c, d, e, u), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            dsimp [d]
            have : 0 * d * u + 2 * 0 * c * e - 0 * e ^ 2 - 0 ^ 2 * u - c ^ 2 * d = z := by
              simp only [d]; field_simp; ring
            rw [this]; exact hz'
          · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq, true_and]
            simp only [d]; field_simp; ring
    rw [hbij_z, Finset.card_product, Finset.card_product, Finset.card_product,
        hBC, Finset.card_univ, hKnz]
    ring
  rw [hsplit, hSnz, hSz]
  have h1 : q ^ 4 * (q - 1) ^ 2 + (q ^ 2 - 1) * q ^ 2 * (q - 1) =
      (q ^ 4 * (q - 1) + (q ^ 2 - 1) * q ^ 2) * (q - 1) := by ring
  rw [h1]
  congr 1
  have hq25 : q ^ 2 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega : 1 ≤ q) (by decide : 2 ≤ 5)
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith, hq25]
  ring

-- Step 4: Fiber size over any separable monic cubic for A0 is (q + 1) * q * (q - 1)
private lemma card_fiber_A0 {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (d0 d1 d2 : K) (hdisc : polyDisc3 d0 d1 d2 1 ≠ 0) :
    let q := Fintype.card K
    (Finset.univ.filter fun B : ConicMatrix K =>
      B.IsSymm ∧
      PencilDet (A0 K) B = Polynomial.X ^ 3 + Polynomial.C d2 * Polynomial.X ^ 2 +
        Polynomial.C d1 * Polynomial.X + Polynomial.C d0).card =
      (q + 1) * q * (q - 1) := by
  classical
  intro q
  let D : Polynomial K := Polynomial.X ^ 3 + Polynomial.C d2 * Polynomial.X ^ 2 +
    Polynomial.C d1 * Polynomial.X + Polynomial.C d0
  -- Bijection with 6-tuples (a, b, c, d, e, f) satisfying the 3 coefficient equations
  let S : Finset (K × K × K × K × K × K) :=
    Finset.univ.filter fun t =>
      2 * t.2.2.1 - t.2.2.2.1 = d2 ∧
      t.2.2.1 ^ 2 - 2 * t.2.2.1 * t.2.2.2.1 + 2 * t.2.1 * t.2.2.2.2.1 - t.1 * t.2.2.2.2.2 = d1 ∧
      t.1 * t.2.2.2.1 * t.2.2.2.2.2 + 2 * t.2.1 * t.2.2.1 * t.2.2.2.2.1 -
        t.1 * t.2.2.2.2.1 ^ 2 - t.2.1 ^ 2 * t.2.2.2.2.2 - t.2.2.1 ^ 2 * t.2.2.2.1 = d0
  have hbij : (Finset.univ.filter fun B : ConicMatrix K => B.IsSymm ∧ PencilDet (A0 K) B = D).card =
      S.card := by
    refine Finset.card_bij (fun B _ => (B 0 0, B 0 1, B 0 2, B 1 1, B 1 2, B 2 2)) ?_ ?_ ?_
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hsym, hP⟩
      rw [eq_symMat_of_isSymm hsym, pencilDet_A0_symMat] at hP
      have h2' := congr_arg (fun p => p.coeff 2) hP
      have h1' := congr_arg (fun p => p.coeff 1) hP
      have h0' := congr_arg (fun p => p.coeff 0) hP
      simp only [D, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h2' h1' h0'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simpa using h2'
      · simpa using h1'
      · simpa using h0'
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [eq_symMat_of_isSymm (Finset.mem_filter.mp hB₁).2.1,
          eq_symMat_of_isSymm (Finset.mem_filter.mp hB₂).2.1]
      rcases Prod.mk.inj heq with ⟨ha, heq⟩
      rcases Prod.mk.inj heq with ⟨hb, heq⟩
      rcases Prod.mk.inj heq with ⟨hc, heq⟩
      rcases Prod.mk.inj heq with ⟨hd, heq⟩
      rcases Prod.mk.inj heq with ⟨he, hf⟩
      rw [ha, hb, hc, hd, he, hf]
    · intro t ht
      rcases t with ⟨a, b, c, d, e, f⟩
      rcases (Finset.mem_filter.mp ht).2 with ⟨h2', h1', h0'⟩
      dsimp at h2' h1' h0'
      refine ⟨symMat a b c d e f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, symMat_isSymm _ _ _ _ _ _, ?_⟩, ?_⟩
      · rw [pencilDet_A0_symMat, h2', h1', h0']
      · simp [symMat]
  rw [hbij]
  let S_anz := S.filter fun t => t.1 ≠ 0
  let S_az_bnz := S.filter fun t => t.1 = 0 ∧ t.2.1 ≠ 0
  let S_az_bz := S.filter fun t => t.1 = 0 ∧ t.2.1 = 0
  have hS_az_bz : S_az_bz = ∅ := by
    ext t
    simp only [S_az_bz, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h2', h1', h0'⟩, ha0, hb0⟩
    rcases t with ⟨a, b, c, d, e, f⟩
    dsimp at ha0 hb0 h2' h1' h0'
    subst ha0; subst hb0
    have hd_eq : d = 2 * c - d2 := by linear_combination -h2'
    have h1_c : -3 * c ^ 2 + 2 * c * d2 = d1 := by linear_combination h1' + 2 * c * hd_eq
    have h0_c : -2 * c ^ 3 + c ^ 2 * d2 = d0 := by linear_combination h0' + c ^ 2 * hd_eq
    apply hdisc
    rw [← h1_c, ← h0_c]
    unfold polyDisc3
    ring
  have hsplit : S.card = S_anz.card + S_az_bnz.card := by
    have hu : S = S_anz ∪ S_az_bnz := by
      ext t
      simp only [S_anz, S_az_bnz, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht
        by_cases ha : t.1 = 0
        · by_cases hb : t.2.1 = 0
          · exfalso
            have hmem : t ∈ S_az_bz := Finset.mem_filter.mpr ⟨ht, ha, hb⟩
            rw [hS_az_bz] at hmem
            exact Finset.notMem_empty _ hmem
          · exact Or.inr ⟨ht, ha, hb⟩
        · exact Or.inl ⟨ht, ha⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    rw [hu, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  -- Count S_az_bnz: bijection with (b ≠ 0, c) -> q * (q - 1)
  let Knz : Finset K := Finset.univ.filter (· ≠ 0)
  have hKnz : Knz.card = q - 1 := by
    have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hS_az_bnz : S_az_bnz.card = q * (q - 1) := by
    have hbij1 : S_az_bnz.card = ((Finset.univ : Finset K) ×ˢ Knz).card := by
      refine Finset.card_bij (fun t _ => (t.2.2.1, t.2.1)) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂', e₂, f₂⟩
        rcases Finset.mem_filter.mp ht₁ with ⟨hS1, ha1, hb1⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨hS2, ha2, hb2⟩
        rcases (Finset.mem_filter.mp hS1).2 with ⟨h2_1, h1_1, h0_1⟩
        rcases (Finset.mem_filter.mp hS2).2 with ⟨h2_2, h1_2, h0_2⟩
        dsimp at ha1 hb1 ha2 hb2 h2_1 h1_1 h0_1 h2_2 h1_2 h0_2 heq
        subst ha1; subst ha2
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hd : d₁ = d₂' := by linear_combination -h2_1 + h2_2
        subst hd
        have he : e₁ = e₂ := by
          have : (2 * b₁) * (e₁ - e₂) = 0 := by linear_combination h1_1 - h1_2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hb1))
        subst he
        have hf : f₁ = f₂ := by
          have : b₁ ^ 2 * (f₁ - f₂) = 0 := by linear_combination -h0_1 + h0_2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb1))
        rw [hf]
      · intro w hw
        rcases w with ⟨c, b⟩
        have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hw).2).2
        let d : K := 2 * c - d2
        let e : K := (d1 + 3 * c ^ 2 - 2 * c * d2) / (2 * b)
        let f : K := (2 * b * c * e - c ^ 2 * d - d0) / b ^ 2
        refine ⟨(0, b, c, d, e, f), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl, hb⟩
        · dsimp [d]; ring
        · dsimp [d, e]; field_simp; ring
        · dsimp [d, f]; field_simp; ring
    rw [hbij1, Finset.card_product, Finset.card_univ, hKnz]
  -- Count S_anz: shear b -> 0 via P(t) = [[1,0,0],[t,1,0],[t^2/2,t,1]] ∈ SO(A0) with t = -b/a!
  -- Actually even simpler: directly substitute b' = b, u = c - b^2/(2a), ...
  -- Let's check the EXACT shear B' = P(-b/a)^T B P(-b/a) with P(t) = !![1, 0, 0; t, 1, 0; t^2/2, t, 1]:
  -- P(t)^T A0 P(t) = A0, and B' has a' = a, b' = 0!!
  have hS_anz : S_anz.card = q ^ 2 * (q - 1) := by
    let S_anz_b0 : Finset (K × K × K × K × K × K) := S_anz.filter fun t => t.2.1 = 0
    -- Bijection S_anz ≃ K × S_anz_b0 via shear t = b / a!
    -- For (a, b, c, d, e, f) with a ≠ 0, let s = -b / a, compute B' = P(s)^T B P(s):
    -- P(s) = [[1, s, s^2/2], [0, 1, s], [0, 0, 1]] preserves A0!
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    let shear (s : K) (a b c d e f : K) : K × K × K × K × K × K :=
      let a' := a
      let b' := b + a * s
      let c' := c + b * s + a * s ^ 2 / 2
      let d' := d + 2 * b * s + a * s ^ 2
      let e' := e + (c + d) * s + 3 * b * s ^ 2 / 2 + a * s ^ 3 / 2
      let f' := f + 2 * e * s + (c + d) * s ^ 2 + b * s ^ 3 + a * s ^ 4 / 4
      (a', b', c', d', e', f')
    have hshear_inv : ∀ s a b c d e f,
        shear (-s) (shear s a b c d e f).1 (shear s a b c d e f).2.1
          (shear s a b c d e f).2.2.1 (shear s a b c d e f).2.2.2.1
          (shear s a b c d e f).2.2.2.2.1 (shear s a b c d e f).2.2.2.2.2 = (a, b, c, d, e, f) := by
      intro s a b c d e f
      simp only [shear, Prod.mk.injEq]
      refine ⟨trivial, by ring, by field_simp [h2]; ring, by ring, by field_simp [h2]; ring, by field_simp [h2, h4]; ring⟩
    have hshear_mem : ∀ s t, t ∈ S →
        shear s t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 ∈ S := by
      intro s ⟨a, b, c, d, e, f⟩ ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h2', h1', h0'⟩
      dsimp at h2' h1' h0'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · have hinv : 2 * (shear s a b c d e f).2.2.1 - (shear s a b c d e f).2.2.2.1 = 2 * c - d := by
          dsimp [shear]; field_simp [h2]; ring
        rw [hinv, h2']
      · have hinv : (shear s a b c d e f).2.2.1 ^ 2 -
            2 * (shear s a b c d e f).2.2.1 * (shear s a b c d e f).2.2.2.1 +
            2 * (shear s a b c d e f).2.1 * (shear s a b c d e f).2.2.2.2.1 -
            (shear s a b c d e f).1 * (shear s a b c d e f).2.2.2.2.2 =
            c ^ 2 - 2 * c * d + 2 * b * e - a * f := by
          dsimp [shear]; field_simp [h2, h4]; ring
        rw [hinv, h1']
      · have hinv : (shear s a b c d e f).1 * (shear s a b c d e f).2.2.2.1 * (shear s a b c d e f).2.2.2.2.2 +
            2 * (shear s a b c d e f).2.1 * (shear s a b c d e f).2.2.1 * (shear s a b c d e f).2.2.2.2.1 -
            (shear s a b c d e f).1 * (shear s a b c d e f).2.2.2.2.1 ^ 2 -
            (shear s a b c d e f).2.1 ^ 2 * (shear s a b c d e f).2.2.2.2.2 -
            (shear s a b c d e f).2.2.1 ^ 2 * (shear s a b c d e f).2.2.2.1 =
            a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d := by
          dsimp [shear]; field_simp [h2, h4]; ring
        rw [hinv, h0']
    have hbij_shear : S_anz.card = ((Finset.univ : Finset K) ×ˢ S_anz_b0).card := by
      refine Finset.card_bij
        (fun t _ => (t.2.1 / t.1, shear (-t.2.1 / t.1) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2))
        ?_ ?_ ?_
      · intro t ht
        have ha := (Finset.mem_filter.mp ht).2
        have hS := (Finset.mem_filter.mp ht).1
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hshear_mem _ t hS, ha⟩, ?_⟩⟩
        dsimp [shear]; field_simp; ring
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
        rcases Prod.mk.inj heq with ⟨hs, hsh⟩
        dsimp at hs hsh
        have h1 := hshear_inv (-b₁ / a₁) a₁ b₁ c₁ d₁ e₁ f₁
        have h2 := hshear_inv (-b₂ / a₂) a₂ b₂ c₂ d₂ e₂ f₂
        have hns : -b₁ / a₁ = -b₂ / a₂ := by
          have : -(b₁ / a₁) = -(b₂ / a₂) := congr_arg Neg.neg hs
          simpa [neg_div] using this
        rw [← h1, ← h2, hsh, hns]
      · intro w hw
        rcases w with ⟨s, t⟩
        rcases Finset.mem_product.mp hw with ⟨_, ht⟩
        rcases Finset.mem_filter.mp ht with ⟨ht_anz, hb0⟩
        rcases Finset.mem_filter.mp ht_anz with ⟨htS, ha⟩
        let t' := shear s t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
        refine ⟨t', Finset.mem_filter.mpr ⟨hshear_mem s t htS, ha⟩, ?_⟩
        have hratio : t'.2.1 / t'.1 = s := by
          dsimp [t', shear]
          rw [hb0, zero_add, mul_div_cancel_left₀ _ ha]
        refine Prod.ext hratio ?_
        have hneg : -t'.2.1 / t'.1 = -s := by
          rw [neg_div, hratio]
        rw [hneg]
        exact hshear_inv s t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
    -- Now count S_anz_b0: bijection with K × Knz via (x = -d, y = if D(-x) = 0 then a else e)!
    have hS_anz_b0 : S_anz_b0.card = q * (q - 1) := by
      have hbij_b0 : S_anz_b0.card = ((Finset.univ : Finset K) ×ˢ Knz).card := by
        refine Finset.card_bij
          (fun t _ => (-t.2.2.2.1, if D.eval t.2.2.2.1 = 0 then t.1 else t.2.2.2.2.1)) ?_ ?_ ?_
        · intro t ht
          rcases t with ⟨a, b, c, d, e, f⟩
          rcases Finset.mem_filter.mp ht with ⟨ht_anz, hb0⟩
          rcases Finset.mem_filter.mp ht_anz with ⟨htS, ha⟩
          rcases (Finset.mem_filter.mp htS).2 with ⟨h2', h1', h0'⟩
          dsimp at hb0 ha h2' h1' h0' ⊢
          subst hb0
          have hkey : a * e ^ 2 = -(d ^ 3 + d2 * d ^ 2 + d1 * d + d0) := by
            have hc : 2 * c = d + d2 := by linear_combination h2'
            have haf : 4 * (a * f) = (d + d2) ^ 2 - 4 * (d + d2) * d - 4 * d1 := by
              linear_combination -4 * h1' + (2 * c + d + d2 - 4 * d) * hc
            have h4 : 4 * (a * e ^ 2) = -4 * (d ^ 3 + d2 * d ^ 2 + d1 * d + d0) := by
              linear_combination -4 * h0' + d * haf - d * (2 * c + d + d2) * hc
            have h4ne : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have : (4 : K) * (a * e ^ 2 + (d ^ 3 + d2 * d ^ 2 + d1 * d + d0)) = 0 := by
              linear_combination h4
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h4ne)
          have hDeval : D.eval d = d ^ 3 + d2 * d ^ 2 + d1 * d + d0 := by
            simp [D]
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          split_ifs with hD0
          · exact ha
          · intro he0
            dsimp at he0
            rw [he0, zero_pow (by decide), mul_zero, ← hDeval] at hkey
            exact hD0 (neg_eq_zero.mp hkey.symm)
        · intro t₁ ht₁ t₂ ht₂ heq
          rcases t₁ with ⟨a₁, b₁, c₁, d₁', e₁, f₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂', e₂, f₂⟩
          rcases Finset.mem_filter.mp ht₁ with ⟨ht1_anz, hb1⟩
          rcases Finset.mem_filter.mp ht₂ with ⟨ht2_anz, hb2⟩
          rcases Finset.mem_filter.mp ht1_anz with ⟨ht1S, ha1⟩
          rcases Finset.mem_filter.mp ht2_anz with ⟨ht2S, ha2⟩
          rcases (Finset.mem_filter.mp ht1S).2 with ⟨h2_1, h1_1, h0_1⟩
          rcases (Finset.mem_filter.mp ht2S).2 with ⟨h2_2, h1_2, h0_2⟩
          dsimp at hb1 hb2 ha1 ha2 h2_1 h1_1 h0_1 h2_2 h1_2 h0_2 heq
          subst hb1; subst hb2
          rcases Prod.mk.inj heq with ⟨hd_neg, hy⟩
          have hd : d₁' = d₂' := neg_inj.mp hd_neg
          subst hd
          have hc : c₁ = c₂ := by
            have : (2 : K) * (c₁ - c₂) = 0 := by linear_combination h2_1 - h2_2
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
          subst hc
          have hkey1 : a₁ * e₁ ^ 2 = -(D.eval d₁') := by
            have hc' : 2 * c₁ = d₁' + d2 := by linear_combination h2_1
            have haf : 4 * (a₁ * f₁) = (d₁' + d2) ^ 2 - 4 * (d₁' + d2) * d₁' - 4 * d1 := by
              linear_combination -4 * h1_1 + (2 * c₁ + d₁' + d2 - 4 * d₁') * hc'
            have h4 : 4 * (a₁ * e₁ ^ 2) = -4 * (d₁' ^ 3 + d2 * d₁' ^ 2 + d1 * d₁' + d0) := by
              linear_combination -4 * h0_1 + d₁' * haf - d₁' * (2 * c₁ + d₁' + d2) * hc'
            have h4ne : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have : (4 : K) * (a₁ * e₁ ^ 2 + (d₁' ^ 3 + d2 * d₁' ^ 2 + d1 * d₁' + d0)) = 0 := by
              linear_combination h4
            simpa [D] using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h4ne)
          have hkey2 : a₂ * e₂ ^ 2 = -(D.eval d₁') := by
            have hc' : 2 * c₁ = d₁' + d2 := by linear_combination h2_2
            have haf : 4 * (a₂ * f₂) = (d₁' + d2) ^ 2 - 4 * (d₁' + d2) * d₁' - 4 * d1 := by
              linear_combination -4 * h1_2 + (2 * c₁ + d₁' + d2 - 4 * d₁') * hc'
            have h4 : 4 * (a₂ * e₂ ^ 2) = -4 * (d₁' ^ 3 + d2 * d₁' ^ 2 + d1 * d₁' + d0) := by
              linear_combination -4 * h0_2 + d₁' * haf - d₁' * (2 * c₁ + d₁' + d2) * hc'
            have h4ne : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have : (4 : K) * (a₂ * e₂ ^ 2 + (d₁' ^ 3 + d2 * d₁' ^ 2 + d1 * d₁' + d0)) = 0 := by
              linear_combination h4
            simpa [D] using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h4ne)
          have hae : a₁ = a₂ ∧ e₁ = e₂ := by
            by_cases hD0 : D.eval d₁' = 0
            · simp only [hD0, ↓reduceIte] at hy
              rw [hD0, neg_zero] at hkey1 hkey2
              have he1 : e₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hkey1).resolve_left ha1)
              have he2 : e₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hkey2).resolve_left ha2)
              exact ⟨hy, he1.trans he2.symm⟩
            · simp only [hD0, ↓reduceIte] at hy
              subst hy
              have hene : e₁ ≠ 0 := by
                intro h0; rw [h0, sq, mul_zero, mul_zero] at hkey1
                exact hD0 (neg_eq_zero.mp hkey1.symm)
              have ha : a₁ = a₂ := by
                have : (a₁ - a₂) * e₁ ^ 2 = 0 := by linear_combination hkey1 - hkey2
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hene))
              exact ⟨ha, rfl⟩
          rcases hae with ⟨rfl, rfl⟩
          have hf : f₁ = f₂ := by
            have : a₁ * (f₁ - f₂) = 0 := by linear_combination -h1_1 + h1_2
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha1)
          rw [hf]
        · intro w hw
          rcases w with ⟨x, y⟩
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hw).2).2
          let d : K := -x
          let c : K := (d + d2) / 2
          let a : K := if D.eval d = 0 then y else -(D.eval d) / y ^ 2
          let e : K := if D.eval d = 0 then 0 else y
          have ha_ne : a ≠ 0 := by
            dsimp [a]
            split_ifs with hD0
            · exact hy
            · exact div_ne_zero (neg_ne_zero.mpr hD0) (pow_ne_zero 2 hy)
          let f : K := (c ^ 2 - 2 * c * d - d1) / a
          refine ⟨(a, 0, c, d, e, f), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ha_ne⟩, rfl⟩
            · dsimp [c]; field_simp; ring
            · dsimp [f]; field_simp; ring
            · have hae : a * e ^ 2 = -(D.eval d) := by
                dsimp [a, e]
                split_ifs with hD0
                · simp [hD0]
                · field_simp
              have hDeval : D.eval d = d ^ 3 + d2 * d ^ 2 + d1 * d + d0 := by simp [D]
              rw [hDeval] at hae
              dsimp
              have h1 : a * d * f = d * (c ^ 2 - 2 * c * d - d1) := by
                dsimp [f]; field_simp
              have h2c : 2 * c = d + d2 := by dsimp [c]; field_simp
              linear_combination h1 - hae - d ^ 2 * h2c
          · refine Prod.ext (by simp [d]) ?_
            dsimp [a, e]
            split_ifs <;> rfl
      rw [hbij_b0, Finset.card_product, Finset.card_univ, hKnz]
    rw [hbij_shear, Finset.card_product, Finset.card_univ, hS_anz_b0]
    ring
  rw [hsplit, hS_anz, hS_az_bnz]
  ring

-- Step 5: Count (d0, d1) with d0 ≠ 0 and d1^3 ≠ 54 d0^2: exactly (q - 1)^2
private lemma card_triangle_coeffs {K : Type*} [Field K] [Fintype K] (hchar : 3 < ringChar K) :
    let q := Fintype.card K
    (Finset.univ.filter fun p : K × K => p.1 ≠ 0 ∧ p.2 ^ 3 ≠ 54 * p.1 ^ 2).card = (q - 1) ^ 2 := by
  classical
  intro q
  have h2 := two_ne_zero_of_char_gt_three hchar
  have h3 := three_ne_zero_of_char_gt_three hchar
  have h54 : (54 : K) ≠ 0 := by
    have : (54 : K) = 2 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 (pow_ne_zero 3 h3)
  let All : Finset (K × K) := Finset.univ.filter fun p => p.1 ≠ 0
  let Bad : Finset (K × K) := Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ^ 3 = 54 * p.1 ^ 2
  let Good : Finset (K × K) := Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ^ 3 ≠ 54 * p.1 ^ 2
  have hpart : All.card = Good.card + Bad.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [All, Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  let Knz : Finset K := Finset.univ.filter (· ≠ 0)
  have hKnz : Knz.card = q - 1 := by
    have : Knz = Finset.univ.erase (0 : K) := by ext x; simp [Knz]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hAll : All.card = (q - 1) * q := by
    have : All = Knz ×ˢ (Finset.univ : Finset K) := by
      ext p; simp [All, Knz]
    rw [this, Finset.card_product, hKnz, Finset.card_univ]
  have hBad : Bad.card = q - 1 := by
    have hbij : Bad.card = Knz.card := by
      refine Finset.card_bij (fun p _ => 3 * p.1 / p.2) ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hd0, heq⟩
        have hd1 : p.2 ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at heq
          exact mul_ne_zero h54 (pow_ne_zero 2 hd0) heq.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero (mul_ne_zero h3 hd0) hd1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases (Finset.mem_filter.mp hp₁).2 with ⟨hd01, h1⟩
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨hd02, h2'⟩
        have hd11 : p₁.2 ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at h1
          exact mul_ne_zero h54 (pow_ne_zero 2 hd01) h1.symm
        have hd12 : p₂.2 ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at h2'
          exact mul_ne_zero h54 (pow_ne_zero 2 hd02) h2'.symm
        have hrec : ∀ d0 d1 : K, d0 ≠ 0 → d1 ≠ 0 → d1 ^ 3 = 54 * d0 ^ 2 →
            d1 = 6 * (3 * d0 / d1) ^ 2 ∧ d0 = 2 * (3 * d0 / d1) ^ 3 := by
          intro d0 d1 _ hd1 hcube
          constructor
          · field_simp; linear_combination hcube
          · field_simp; linear_combination hcube
        have hr1 := hrec p₁.1 p₁.2 hd01 hd11 h1
        have hr2 := hrec p₂.1 p₂.2 hd02 hd12 h2'
        exact Prod.ext (by rw [hr1.2, heq, ← hr2.2]) (by rw [hr1.1, heq, ← hr2.1])
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        have h6 : (6 : K) ≠ 0 := by
          have : (6 : K) = 2 * 3 := by norm_num
          rw [this]; exact mul_ne_zero h2 h3
        refine ⟨(2 * u ^ 3, 6 * u ^ 2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mul_ne_zero h2 (pow_ne_zero 3 hu'), by ring⟩
        · dsimp
          have h6u : 6 * u ^ 2 ≠ 0 := mul_ne_zero h6 (pow_ne_zero 2 hu')
          field_simp [h6u]
          ring
    rw [hbij, hKnz]
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hmul : (q - 1) * q = (q - 1) ^ 2 + (q - 1) := by
    zify [hq1]; ring
  rw [hAll, hBad, hmul] at hpart
  change Good.card = (q - 1) ^ 2
  omega

-- Step 6: Put everything together!
theorem poncelet_triangle_count : type_of% @OMA.S_arxiv_2309_16978.main := by
  classical
  intro K _ _ hchar
  let q := Fintype.card K
  have h2 := two_ne_zero_of_char_gt_three hchar
  have h3 := three_ne_zero_of_char_gt_three hchar
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let SmoothNorm : Finset (ConicMatrix K) :=
    Finset.univ.filter fun A => A.IsSymm ∧ A.det ≠ 0 ∧ IsNormalized A
  let Fiber (A : ConicMatrix K) : Finset (ConicMatrix K) :=
    Finset.univ.filter fun B => B.IsSymm ∧ B.det ≠ 0 ∧ IsNormalized B ∧
      MeetsTransversely A B ∧ TriangleCondition A B
  have hcard_SmoothNorm : SmoothNorm.card = q ^ 5 - q ^ 2 := by
    let SmoothAll := Finset.univ.filter fun A : ConicMatrix K => A.IsSymm ∧ A.det ≠ 0
    have hbij : SmoothAll.card = ((Finset.univ : Finset Kˣ) ×ˢ SmoothNorm).card := by
      refine Finset.card_bij
        (fun A hA =>
          have hAne : A ≠ 0 := by
            intro h0; rw [h0] at hA
            exact (Finset.mem_filter.mp hA).2.2 Matrix.det_zero
          let u := Classical.choose (existsUnique_smul_normalized hAne)
          (u⁻¹, (u : K) • A)) ?_ ?_ ?_
      · intro A hA
        have hAne : A ≠ 0 := by
          intro h0; rw [h0] at hA
          exact (Finset.mem_filter.mp hA).2.2 Matrix.det_zero
        let u := Classical.choose (existsUnique_smul_normalized hAne)
        have hu := (Classical.choose_spec (existsUnique_smul_normalized hAne)).1
        rcases (Finset.mem_filter.mp hA).2 with ⟨hsym, hdet⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hu⟩⟩
        · simp only [Matrix.IsSymm, Matrix.transpose_smul, hsym.eq]
        · rw [Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hdet
      · intro A₁ hA₁ A₂ hA₂ heq
        rcases Prod.mk.inj heq with ⟨hu, hsm⟩
        have hu' := inv_inj.mp hu
        dsimp at hsm
        rw [hu'] at hsm
        ext i j
        exact mul_left_cancel₀ (Units.ne_zero _) (congr_fun (congr_fun hsm i) j)
      · intro w hw
        rcases w with ⟨u, A⟩
        rcases Finset.mem_product.mp hw with ⟨_, hA⟩
        rcases (Finset.mem_filter.mp hA).2 with ⟨hsym, hdet, hnorm⟩
        have hsm_mem : (u : K) • A ∈ SmoothAll := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp only [Matrix.IsSymm, Matrix.transpose_smul, hsym.eq]
          · rw [Matrix.det_smul, Fintype.card_fin]
            exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hdet
        refine ⟨(u : K) • A, hsm_mem, ?_⟩
        have hne : (u : K) • A ≠ 0 := by
          intro h0
          have := (Finset.mem_filter.mp hsm_mem).2.2
          rw [h0, Matrix.det_zero] at this
          exact this rfl
        have huniq := (Classical.choose_spec (existsUnique_smul_normalized hne)).2 u⁻¹ (by
          simpa [smul_smul] using hnorm)
        have hEq : Classical.choose (existsUnique_smul_normalized hne) = u⁻¹ := huniq.symm
        dsimp
        rw [hEq, inv_inv]
        simp [smul_smul]
    rw [card_invertible_symm K, Finset.card_product, Finset.card_univ, Fintype.card_units] at hbij
    have hq1 : 0 < q - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right hq1 (by linarith)
  have hcard_Fiber_A0 : (Fiber (A0 K)).card = (q + 1) * q * (q - 1) ^ 2 := by
    let RawA0 : Finset (ConicMatrix K) :=
      Finset.univ.filter fun B => B.IsSymm ∧ B.det ≠ 0 ∧
        MeetsTransversely (A0 K) B ∧ TriangleCondition (A0 K) B
    have hRawA0 : RawA0.card = (q + 1) * q * (q - 1) ^ 3 := by
      let Coeffs : Finset (K × K) :=
        Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ^ 3 ≠ 54 * p.1 ^ 2
      have hpart : RawA0.card = ∑ p ∈ Coeffs,
          (Finset.univ.filter fun B : ConicMatrix K =>
            B.IsSymm ∧ PencilDet (A0 K) B = Polynomial.X ^ 3 +
              Polynomial.C (p.2 ^ 2 / (4 * p.1)) * Polynomial.X ^ 2 +
              Polynomial.C p.2 * Polynomial.X + Polynomial.C p.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext B
          simp only [RawA0, Coeffs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hBsym, hBdet, htrans, htri⟩
            set D := PencilDet (A0 K) B
            have hDform : D = Polynomial.C (1 : K) * Polynomial.X ^ 3 +
                Polynomial.C (D.coeff 2) * Polynomial.X ^ 2 +
                Polynomial.C (D.coeff 1) * Polynomial.X + Polynomial.C B.det := by
              have := pencilDet_coeff_explicit (A0 K) B
              rwa [A0_det] at this
            have hD0 : D.coeff 0 = B.det := by
              conv_lhs => rw [hDform]
              simp [Polynomial.coeff_X_pow]
            have hD3 : D.coeff 3 = 1 := by
              conv_lhs => rw [hDform]
              simp [Polynomial.coeff_X_pow]
            have h4ne : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have htri' : 4 * D.coeff 0 * D.coeff 2 = D.coeff 1 ^ 2 := htri
            have hD2 : D.coeff 2 = D.coeff 1 ^ 2 / (4 * D.coeff 0) := by
              rw [eq_div_iff (mul_ne_zero h4ne (by rw [hD0]; exact hBdet))]
              linear_combination htri'
            have hdisc : polyDisc3 (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3) ≠ 0 :=
              (meetsTransversely_iff_disc_ne_zero (A0 K) B (A0_isSymm K) hBsym (by rw [A0_det]; exact one_ne_zero)).mp htrans
            have hcube : D.coeff 1 ^ 3 ≠ 54 * D.coeff 0 ^ 2 := by
              intro heq
              have hrel := polyDisc3_triangle (D.coeff 0) (D.coeff 1) (D.coeff 2) (D.coeff 3) htri'
              rw [hD3, one_mul, mul_one, heq, sub_self, mul_zero] at hrel
              rw [hD3] at hdisc
              have h2d0 : 2 * D.coeff 0 ≠ 0 := mul_ne_zero h2 (by rw [hD0]; exact hBdet)
              exact hdisc ((mul_eq_zero.mp hrel).resolve_left h2d0)
            refine ⟨(D.coeff 0, D.coeff 1), ⟨by rw [hD0]; exact hBdet, hcube⟩, hBsym, ?_⟩
            dsimp
            rw [← hD2, hD0]
            simpa using hDform
          · rintro ⟨⟨d0, d1⟩, ⟨hd0, hcube⟩, hBsym, hP⟩
            let d2 : K := d1 ^ 2 / (4 * d0)
            have h4ne : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have hDform := pencilDet_coeff_explicit (A0 K) B
            have hD0 : (PencilDet (A0 K) B).coeff 0 = d0 := by
              rw [hP]; simp [Polynomial.coeff_X_pow]
            have hD1 : (PencilDet (A0 K) B).coeff 1 = d1 := by
              rw [hP]; simp [Polynomial.coeff_X_pow]
            have hD2 : (PencilDet (A0 K) B).coeff 2 = d2 := by
              rw [hP]; simp [d2, Polynomial.coeff_X_pow]
            have hD3 : (PencilDet (A0 K) B).coeff 3 = 1 := by
              rw [hP]; simp [Polynomial.coeff_X_pow]
            have hBdet : B.det = d0 := by
              have h0 := congr_arg (fun p => p.coeff 0) hDform
              simp [Polynomial.coeff_X_pow] at h0
              exact h0.symm.trans hD0
            have htri : TriangleCondition (A0 K) B := by
              unfold TriangleCondition
              dsimp only
              rw [hD0, hD1, hD2]
              dsimp [d2]
              field_simp
            have hdisc : polyDisc3 d0 d1 d2 1 ≠ 0 := by
              intro h0
              have hrel := polyDisc3_triangle d0 d1 d2 1 (by dsimp [d2]; field_simp)
              rw [h0, mul_zero, one_mul, mul_one] at hrel
              exact hcube (sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left hd0))
            have htrans : MeetsTransversely (A0 K) B := by
              rw [meetsTransversely_iff_disc_ne_zero (A0 K) B (A0_isSymm K) hBsym (by rw [A0_det]; exact one_ne_zero)]
              rw [hD0, hD1, hD2, hD3]
              exact hdisc
            exact ⟨hBsym, by rw [hBdet]; exact hd0, htrans, htri⟩
        · intro p₁ _ p₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro B hB1 hB2
          have h1 := (Finset.mem_filter.mp hB1).2.2
          have h2' := (Finset.mem_filter.mp hB2).2.2
          have heq := h1.symm.trans h2'
          have hc0 := congr_arg (fun p => p.coeff 0) heq
          have hc1 := congr_arg (fun p => p.coeff 1) heq
          simp [Polynomial.coeff_X_pow] at hc0 hc1
          exact hne (Prod.ext hc0 hc1)
      rw [hpart]
      have hconst : ∀ p ∈ Coeffs,
          (Finset.univ.filter fun B : ConicMatrix K =>
            B.IsSymm ∧ PencilDet (A0 K) B = Polynomial.X ^ 3 +
              Polynomial.C (p.2 ^ 2 / (4 * p.1)) * Polynomial.X ^ 2 +
              Polynomial.C p.2 * Polynomial.X + Polynomial.C p.1).card =
          (q + 1) * q * (q - 1) := by
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hd0, hcube⟩
        have h4ne : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        have hdisc : polyDisc3 p.1 p.2 (p.2 ^ 2 / (4 * p.1)) 1 ≠ 0 := by
          intro h0
          have hrel := polyDisc3_triangle p.1 p.2 (p.2 ^ 2 / (4 * p.1)) 1 (by field_simp)
          rw [h0, mul_zero, one_mul, mul_one] at hrel
          exact hcube (sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left hd0))
        exact card_fiber_A0 h2 p.1 p.2 (p.2 ^ 2 / (4 * p.1)) hdisc
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_triangle_coeffs hchar]
      ring
    have hsmul_pres : ∀ (u : Kˣ) (B : ConicMatrix K),
        B.IsSymm → B.det ≠ 0 →
        (MeetsTransversely (A0 K) ((u : K) • B) ↔ MeetsTransversely (A0 K) B) ∧
        (TriangleCondition (A0 K) ((u : K) • B) ↔ TriangleCondition (A0 K) B) := by
      intro u B _ _
      constructor
      · unfold MeetsTransversely
        dsimp only
        constructor <;> intro h x hx hA hB
        · have hBu : dotProduct x ((((u : K) • B).map (algebraMap K (AlgebraicClosure K))).mulVec x) = 0 := by
            have hmap : ((u : K) • B).map (algebraMap K (AlgebraicClosure K)) =
                algebraMap K (AlgebraicClosure K) (u : K) • B.map (algebraMap K (AlgebraicClosure K)) := by
              ext i j; simp
            rw [hmap, Matrix.smul_mulVec, dotProduct_smul, hB, smul_zero]
          obtain ⟨i, j, hij⟩ := h x hx hA hBu
          have hmap : ((u : K) • B).map (algebraMap K (AlgebraicClosure K)) =
              algebraMap K (AlgebraicClosure K) (u : K) • B.map (algebraMap K (AlgebraicClosure K)) := by
            ext i j; simp
          rw [hmap, Matrix.smul_mulVec] at hij
          refine ⟨i, j, fun heq => hij ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination (algebraMap K (AlgebraicClosure K) (u : K)) * heq
        · have hmap : ((u : K) • B).map (algebraMap K (AlgebraicClosure K)) =
              algebraMap K (AlgebraicClosure K) (u : K) • B.map (algebraMap K (AlgebraicClosure K)) := by
            ext i j; simp
          rw [hmap, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hB
          have hB0 : dotProduct x ((B.map (algebraMap K (AlgebraicClosure K))).mulVec x) = 0 :=
            (mul_eq_zero.mp hB).resolve_left ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr u.ne_zero)
          obtain ⟨i, j, hij⟩ := h x hx hA hB0
          refine ⟨i, j, ?_⟩
          rw [hmap, Matrix.smul_mulVec]
          simp only [Pi.smul_apply, smul_eq_mul]
          intro heq
          apply hij
          have hmul : algebraMap K (AlgebraicClosure K) (u : K) *
              (((A0 K).map (algebraMap K (AlgebraicClosure K))).mulVec x i *
                (B.map (algebraMap K (AlgebraicClosure K))).mulVec x j -
               ((A0 K).map (algebraMap K (AlgebraicClosure K))).mulVec x j *
                (B.map (algebraMap K (AlgebraicClosure K))).mulVec x i) = 0 := by
            linear_combination heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
            ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr u.ne_zero))
      · unfold TriangleCondition
        dsimp only
        have hP := pencilDet_smul_right (A0 K) B (u : K) u.ne_zero
        have hD := pencilDet_coeff_explicit (A0 K) B
        have hcomp : (PencilDet (A0 K) B).comp (Polynomial.C (u : K)⁻¹ * Polynomial.X) =
            Polynomial.C ((A0 K).det * (u : K)⁻¹ ^ 3) * Polynomial.X ^ 3 +
            Polynomial.C ((PencilDet (A0 K) B).coeff 2 * (u : K)⁻¹ ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C ((PencilDet (A0 K) B).coeff 1 * (u : K)⁻¹) * Polynomial.X +
            Polynomial.C B.det := by
          conv_lhs => rw [hD]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, map_mul, map_pow]
          ring
        rw [hP, hcomp]
        have hc0 : (Polynomial.C ((u : K) ^ 3) *
            (Polynomial.C ((A0 K).det * (u : K)⁻¹ ^ 3) * Polynomial.X ^ 3 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 2 * (u : K)⁻¹ ^ 2) * Polynomial.X ^ 2 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 1 * (u : K)⁻¹) * Polynomial.X +
             Polynomial.C B.det)).coeff 0 = (u : K) ^ 3 * (PencilDet (A0 K) B).coeff 0 := by
          have hB0 : (PencilDet (A0 K) B).coeff 0 = B.det := by
            conv_lhs => rw [hD]; simp [Polynomial.coeff_X_pow]
          rw [hB0]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, show (0 : ℕ) ≠ 3 by decide,
            show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
            ite_true, ite_false, mul_zero, zero_add, add_zero]
        have hc1 : (Polynomial.C ((u : K) ^ 3) *
            (Polynomial.C ((A0 K).det * (u : K)⁻¹ ^ 3) * Polynomial.X ^ 3 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 2 * (u : K)⁻¹ ^ 2) * Polynomial.X ^ 2 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 1 * (u : K)⁻¹) * Polynomial.X +
             Polynomial.C B.det)).coeff 1 = (u : K) ^ 2 * (PencilDet (A0 K) B).coeff 1 := by
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 3 by decide,
            show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
            ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
          have hu : (u : K) ≠ 0 := u.ne_zero
          field_simp
        have hc2 : (Polynomial.C ((u : K) ^ 3) *
            (Polynomial.C ((A0 K).det * (u : K)⁻¹ ^ 3) * Polynomial.X ^ 3 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 2 * (u : K)⁻¹ ^ 2) * Polynomial.X ^ 2 +
             Polynomial.C ((PencilDet (A0 K) B).coeff 1 * (u : K)⁻¹) * Polynomial.X +
             Polynomial.C B.det)).coeff 2 = (u : K) * (PencilDet (A0 K) B).coeff 2 := by
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, show (2 : ℕ) ≠ 3 by decide,
            show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
            ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
          have hu : (u : K) ≠ 0 := u.ne_zero
          field_simp
        rw [hc0, hc1, hc2]
        have hu4 : (u : K) ^ 4 ≠ 0 := pow_ne_zero 4 u.ne_zero
        constructor <;> intro h
        · have : (u : K) ^ 4 * (4 * (PencilDet (A0 K) B).coeff 0 * (PencilDet (A0 K) B).coeff 2 -
              (PencilDet (A0 K) B).coeff 1 ^ 2) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu4)
        · linear_combination (u : K) ^ 4 * h
    have hbij : RawA0.card = ((Finset.univ : Finset Kˣ) ×ˢ Fiber (A0 K)).card := by
      refine Finset.card_bij
        (fun B hB =>
          have hBne : B ≠ 0 := by
            intro h0; rw [h0] at hB
            exact (Finset.mem_filter.mp hB).2.2.1 Matrix.det_zero
          let u := Classical.choose (existsUnique_smul_normalized hBne)
          (u⁻¹, (u : K) • B)) ?_ ?_ ?_
      · intro B hB
        have hBne : B ≠ 0 := by
          intro h0; rw [h0] at hB
          exact (Finset.mem_filter.mp hB).2.2.1 Matrix.det_zero
        let u := Classical.choose (existsUnique_smul_normalized hBne)
        have hu := (Classical.choose_spec (existsUnique_smul_normalized hBne)).1
        rcases (Finset.mem_filter.mp hB).2 with ⟨hsym, hdet, htr, htri⟩
        have hpres := hsmul_pres u B hsym hdet
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hu, hpres.1.mpr htr, hpres.2.mpr htri⟩⟩
        · simp only [Matrix.IsSymm, Matrix.transpose_smul, hsym.eq]
        · rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hdet
      · intro B₁ hB₁ B₂ hB₂ heq
        rcases Prod.mk.inj heq with ⟨hu, hsm⟩
        have hu' := inv_inj.mp hu
        dsimp at hsm
        rw [hu'] at hsm
        ext i j
        exact mul_left_cancel₀ (Units.ne_zero _) (congr_fun (congr_fun hsm i) j)
      · intro w hw
        rcases w with ⟨u, B⟩
        rcases Finset.mem_product.mp hw with ⟨_, hB⟩
        rcases (Finset.mem_filter.mp hB).2 with ⟨hsym, hdet, hnorm, htr, htri⟩
        have hpres := hsmul_pres u B hsym hdet
        have hsm_mem : (u : K) • B ∈ RawA0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hpres.1.mpr htr, hpres.2.mpr htri⟩
          · simp only [Matrix.IsSymm, Matrix.transpose_smul, hsym.eq]
          · rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hdet
        refine ⟨(u : K) • B, hsm_mem, ?_⟩
        have hne : (u : K) • B ≠ 0 := by
          intro h0
          have := (Finset.mem_filter.mp hsm_mem).2.2.1
          rw [h0, Matrix.det_zero] at this
          exact this rfl
        have huniq := (Classical.choose_spec (existsUnique_smul_normalized hne)).2 u⁻¹ (by
          simpa [smul_smul] using hnorm)
        dsimp
        rw [← huniq, inv_inv]
        simp [smul_smul]
    rw [hRawA0, Finset.card_product, Finset.card_univ, Fintype.card_units] at hbij
    have hq1 : 0 < q - 1 := by omega
    have hmul : (q + 1) * q * (q - 1) ^ 2 * (q - 1) = (Fiber (A0 K)).card * (q - 1) := by
      linarith [hbij, show (q + 1) * q * (q - 1) ^ 3 = (q + 1) * q * (q - 1) ^ 2 * (q - 1) by ring]
    exact (Nat.eq_of_mul_eq_mul_right hq1 hmul).symm
  -- Next: For every smooth conic A, Fiber A has the SAME cardinality as Fiber A0!
  have hcard_Fiber : ∀ A ∈ SmoothNorm, (Fiber A).card = (Fiber (A0 K)).card := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hAsym, hAdet, _⟩
    obtain ⟨P, c, hPdet, hcne, hPA⟩ := exists_congruent_A0 h2 A hAsym hAdet
    -- Map B ∈ Fiber A -> normalize (P^T B P) ∈ Fiber A0!
    -- Wait: P^T A P = c • A0, so A0 = c⁻¹ • (P^T A P)!
    -- Actually, for any B, let B' = P^T B P:
    -- PencilDet (c • A0) B' = (det P)^2 * PencilDet A B!
    -- And PencilDet (c • A0) B' = PencilDet (c • A0) B', which scales X by c, preserving both disc ≠ 0 and 4 d0 d2 = d1^2!
    let Pinv : ConicMatrix K := P⁻¹
    have hPPinv : P * Pinv = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
    have hPinvP : Pinv * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
    have hPinv_det : Pinv.det ≠ 0 := by
      intro h0
      have := congr_arg Matrix.det hPPinv
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hpres_all : ∀ (B : ConicMatrix K), B.IsSymm → B.det ≠ 0 →
        let B' := P.transpose * B * P
        B'.IsSymm ∧ B'.det ≠ 0 ∧
        (MeetsTransversely (A0 K) B' ↔ MeetsTransversely A B) ∧
        (TriangleCondition (A0 K) B' ↔ TriangleCondition A B) := by
      intro B hBsym hBdet
      intro B'
      have hB'sym : B'.IsSymm := by
        simp only [B', Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
          hBsym.eq, Matrix.mul_assoc]
      have hB'det : B'.det ≠ 0 := by
        simp only [B', Matrix.det_mul, Matrix.det_transpose]
        exact mul_ne_zero (mul_ne_zero hPdet hBdet) hPdet
      have hPen : PencilDet (A0 K) B' =
          Polynomial.C (P.det ^ 2) * (PencilDet A B).comp (Polynomial.C c⁻¹ * Polynomial.X) := by
        have hA0_eq : A0 K = c⁻¹ • (P.transpose * A * P) := by
          rw [hPA, smul_smul, inv_mul_cancel₀ hcne, one_smul]
        conv_lhs => rw [hA0_eq]
        exact pencilDet_congruence A B P c⁻¹
      have hD := pencilDet_coeff_explicit A B
      have hcomp : (PencilDet A B).comp (Polynomial.C c⁻¹ * Polynomial.X) =
          Polynomial.C (A.det * c⁻¹ ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C ((PencilDet A B).coeff 2 * c⁻¹ ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((PencilDet A B).coeff 1 * c⁻¹) * Polynomial.X +
          Polynomial.C B.det := by
        conv_lhs => rw [hD]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp, map_mul, map_pow]
        ring
      have hD0_A : (PencilDet A B).coeff 0 = B.det := by
        conv_lhs => rw [hD]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
      have hD3_A : (PencilDet A B).coeff 3 = A.det := by
        conv_lhs => rw [hD]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
      have hc0 : (PencilDet (A0 K) B').coeff 0 = P.det ^ 2 * (PencilDet A B).coeff 0 := by
        rw [hPen, hcomp, hD0_A]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (0 : ℕ) ≠ 3 by decide,
          show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero]
      have hc1 : (PencilDet (A0 K) B').coeff 1 = P.det ^ 2 * c⁻¹ * (PencilDet A B).coeff 1 := by
        rw [hPen, hcomp]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        ring
      have hc2 : (PencilDet (A0 K) B').coeff 2 = P.det ^ 2 * c⁻¹ ^ 2 * (PencilDet A B).coeff 2 := by
        rw [hPen, hcomp]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (2 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        ring
      have hc3 : (PencilDet (A0 K) B').coeff 3 = P.det ^ 2 * c⁻¹ ^ 3 * (PencilDet A B).coeff 3 := by
        rw [hPen, hcomp, hD3_A]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (3 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        ring
      refine ⟨hB'sym, hB'det, ?_, ?_⟩
      · rw [meetsTransversely_iff_disc_ne_zero (A0 K) B' (A0_isSymm K) hB'sym (by rw [A0_det]; exact one_ne_zero),
            meetsTransversely_iff_disc_ne_zero A B hAsym hBsym hAdet, hc0, hc1, hc2, hc3]
        have hdisc_scale :
            polyDisc3 (P.det ^ 2 * (PencilDet A B).coeff 0)
              (P.det ^ 2 * c⁻¹ * (PencilDet A B).coeff 1)
              (P.det ^ 2 * c⁻¹ ^ 2 * (PencilDet A B).coeff 2)
              (P.det ^ 2 * c⁻¹ ^ 3 * (PencilDet A B).coeff 3) =
            (P.det ^ 8 * c⁻¹ ^ 6) *
              polyDisc3 ((PencilDet A B).coeff 0) ((PencilDet A B).coeff 1)
                ((PencilDet A B).coeff 2) ((PencilDet A B).coeff 3) := by
          unfold polyDisc3; ring
        rw [hdisc_scale, mul_ne_zero_iff]
        have hfac : P.det ^ 8 * c⁻¹ ^ 6 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 8 hPdet) (pow_ne_zero 6 (inv_ne_zero hcne))
        exact and_iff_right hfac
      · unfold TriangleCondition
        dsimp only
        rw [hc0, hc1, hc2]
        have hfac : P.det ^ 4 * c⁻¹ ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 4 hPdet) (pow_ne_zero 2 (inv_ne_zero hcne))
        constructor <;> intro h
        · have : (P.det ^ 4 * c⁻¹ ^ 2) *
              (4 * (PencilDet A B).coeff 0 * (PencilDet A B).coeff 2 -
                (PencilDet A B).coeff 1 ^ 2) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hfac)
        · linear_combination (P.det ^ 4 * c⁻¹ ^ 2) * h
    have hsmul_A0 : ∀ (u : Kˣ) (B : ConicMatrix K), B.IsSymm → B.det ≠ 0 →
        (MeetsTransversely (A0 K) ((u : K) • B) ↔ MeetsTransversely (A0 K) B) ∧
        (TriangleCondition (A0 K) ((u : K) • B) ↔ TriangleCondition (A0 K) B) := by
      intro u B hBsym hBdet
      have hP := pencilDet_smul_right (A0 K) B (u : K) u.ne_zero
      have hD := pencilDet_coeff_explicit (A0 K) B
      have hcomp : (PencilDet (A0 K) B).comp (Polynomial.C (u : K)⁻¹ * Polynomial.X) =
          Polynomial.C ((A0 K).det * (u : K)⁻¹ ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C ((PencilDet (A0 K) B).coeff 2 * (u : K)⁻¹ ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((PencilDet (A0 K) B).coeff 1 * (u : K)⁻¹) * Polynomial.X +
          Polynomial.C B.det := by
        conv_lhs => rw [hD]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp, map_mul, map_pow]
        ring
      have hD0 : (PencilDet (A0 K) B).coeff 0 = B.det := by
        conv_lhs => rw [hD]; simp [Polynomial.coeff_X_pow]
      have hD3 : (PencilDet (A0 K) B).coeff 3 = (A0 K).det := by
        conv_lhs => rw [hD]; simp [Polynomial.coeff_X_pow]
      have hc0 : (PencilDet (A0 K) ((u : K) • B)).coeff 0 = (u : K) ^ 3 * (PencilDet (A0 K) B).coeff 0 := by
        rw [hP, hcomp, hD0]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (0 : ℕ) ≠ 3 by decide,
          show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero]
      have hc1 : (PencilDet (A0 K) ((u : K) • B)).coeff 1 = (u : K) ^ 2 * (PencilDet (A0 K) B).coeff 1 := by
        rw [hP, hcomp]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        have hu : (u : K) ≠ 0 := u.ne_zero; field_simp
      have hc2 : (PencilDet (A0 K) ((u : K) • B)).coeff 2 = (u : K) * (PencilDet (A0 K) B).coeff 2 := by
        rw [hP, hcomp]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (2 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        have hu : (u : K) ≠ 0 := u.ne_zero; field_simp
      have hc3 : (PencilDet (A0 K) ((u : K) • B)).coeff 3 = (PencilDet (A0 K) B).coeff 3 := by
        rw [hP, hcomp, hD3]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show (3 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 0 by decide,
          ite_true, ite_false, mul_zero, zero_add, add_zero, mul_one]
        have hu : (u : K) ≠ 0 := u.ne_zero; field_simp
      have huBsym : ((u : K) • B).IsSymm := by simp only [Matrix.IsSymm, Matrix.transpose_smul, hBsym.eq]
      constructor
      · rw [meetsTransversely_iff_disc_ne_zero (A0 K) _ (A0_isSymm K) huBsym (by rw [A0_det]; exact one_ne_zero),
            meetsTransversely_iff_disc_ne_zero (A0 K) B (A0_isSymm K) hBsym (by rw [A0_det]; exact one_ne_zero),
            hc0, hc1, hc2, hc3]
        have hsc : polyDisc3 ((u : K) ^ 3 * (PencilDet (A0 K) B).coeff 0)
            ((u : K) ^ 2 * (PencilDet (A0 K) B).coeff 1)
            ((u : K) * (PencilDet (A0 K) B).coeff 2)
            ((PencilDet (A0 K) B).coeff 3) =
            (u : K) ^ 6 * polyDisc3 ((PencilDet (A0 K) B).coeff 0) ((PencilDet (A0 K) B).coeff 1)
              ((PencilDet (A0 K) B).coeff 2) ((PencilDet (A0 K) B).coeff 3) := by
          unfold polyDisc3; ring
        rw [hsc, mul_ne_zero_iff]
        simp [pow_ne_zero 6 u.ne_zero]
      · unfold TriangleCondition
        dsimp only
        rw [hc0, hc1, hc2]
        have hu4 : (u : K) ^ 4 ≠ 0 := pow_ne_zero 4 u.ne_zero
        constructor <;> intro h
        · have : (u : K) ^ 4 * (4 * (PencilDet (A0 K) B).coeff 0 * (PencilDet (A0 K) B).coeff 2 -
              (PencilDet (A0 K) B).coeff 1 ^ 2) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu4)
        · linear_combination (u : K) ^ 4 * h
    refine Finset.card_bij
      (fun B hB =>
        have hB'ne : P.transpose * B * P ≠ 0 := by
          intro h0
          have hdet := (hpres_all B (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hB).2.2.1).2.1
          rw [h0, Matrix.det_zero] at hdet
          exact hdet rfl
        let u : Kˣ := Classical.choose (existsUnique_smul_normalized hB'ne)
        (u : K) • (P.transpose * B * P))
      ?_ ?_ ?_
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hBsym, hBdet, _, htr, htri⟩
      have hpa := hpres_all B hBsym hBdet
      have hB'ne : P.transpose * B * P ≠ 0 := by
        intro h0; have := hpa.2.1; rw [h0, Matrix.det_zero] at this; exact this rfl
      let u := Classical.choose (existsUnique_smul_normalized hB'ne)
      have hu := (Classical.choose_spec (existsUnique_smul_normalized hB'ne)).1
      have hsm := hsmul_A0 u (P.transpose * B * P) hpa.1 hpa.2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hu,
        hsm.1.mpr (hpa.2.2.1.mpr htr), hsm.2.mpr (hpa.2.2.2.mpr htri)⟩
      · simp only [Matrix.IsSymm, Matrix.transpose_smul, hpa.1.eq]
      · rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hpa.2.1
    · intro B₁ hB₁ B₂ hB₂ heq
      dsimp at heq
      -- P^T B₁ P and P^T B₂ P are nonzero scalar multiples, hence B₁ and B₂ are nonzero scalar multiples,
      -- and both are IsNormalized, so B₁ = B₂!
      rcases (Finset.mem_filter.mp hB₁).2 with ⟨h1s, h1d, h1n, _, _⟩
      rcases (Finset.mem_filter.mp hB₂).2 with ⟨h2s, h2d, h2n, _, _⟩
      have h1ne : P.transpose * B₁ * P ≠ 0 := by
        intro h0; have := (hpres_all B₁ h1s h1d).2.1
        rw [h0, Matrix.det_zero] at this; exact this rfl
      have h2ne : P.transpose * B₂ * P ≠ 0 := by
        intro h0; have := (hpres_all B₂ h2s h2d).2.1
        rw [h0, Matrix.det_zero] at this; exact this rfl
      let u1 := Classical.choose (existsUnique_smul_normalized h1ne)
      let u2 := Classical.choose (existsUnique_smul_normalized h2ne)
      have hmul : (u1 : K) • B₁ = (u2 : K) • B₂ := by
        have h := congr_arg (fun M => Pinv.transpose * M * Pinv) heq
        simp only [Matrix.mul_smul, Matrix.smul_mul] at h
        have hL : Pinv.transpose * (P.transpose * B₁ * P) * Pinv = B₁ := by
          calc Pinv.transpose * (P.transpose * B₁ * P) * Pinv
              = (P * Pinv).transpose * B₁ * (P * Pinv) := by
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = B₁ := by rw [hPPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        have hR : Pinv.transpose * (P.transpose * B₂ * P) * Pinv = B₂ := by
          calc Pinv.transpose * (P.transpose * B₂ * P) * Pinv
              = (P * Pinv).transpose * B₂ * (P * Pinv) := by
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = B₂ := by rw [hPPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        rw [hL, hR] at h
        exact h
      have hB1ne : B₁ ≠ 0 := by
        intro h0; rw [h0, Matrix.det_zero] at h1d; exact h1d rfl
      have hratio : ((u2⁻¹ * u1 : Kˣ) : K) • B₁ = B₂ := by
        have := congr_arg (((u2⁻¹ : Kˣ) : K) • ·) hmul
        simpa [smul_smul, Units.val_mul] using this
      have huniq := existsUnique_smul_normalized hB1ne
      have h1eq : (1 : Kˣ) = u2⁻¹ * u1 :=
        huniq.unique (by simpa using h1n) (by rw [hratio]; exact h2n)
      rw [← hratio, ← h1eq]
      simp
    · intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨hCsym, hCdet, hCnorm, hCtr, hCtri⟩
      let B0 : ConicMatrix K := Pinv.transpose * C * Pinv
      have hB0sym : B0.IsSymm := by
        simp only [B0, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
          hCsym.eq, Matrix.mul_assoc]
      have hB0det : B0.det ≠ 0 := by
        simp only [B0, Matrix.det_mul, Matrix.det_transpose]
        exact mul_ne_zero (mul_ne_zero hPinv_det hCdet) hPinv_det
      have hB0ne : B0 ≠ 0 := by
        intro h0; rw [h0, Matrix.det_zero] at hB0det; exact hB0det rfl
      let u := Classical.choose (existsUnique_smul_normalized hB0ne)
      have hu := (Classical.choose_spec (existsUnique_smul_normalized hB0ne)).1
      let B : ConicMatrix K := (u : K) • B0
      have hBsym : B.IsSymm := by simp only [B, Matrix.IsSymm, Matrix.transpose_smul, hB0sym.eq]
      have hBdet : B.det ≠ 0 := by
        rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) hB0det
      have hPB : P.transpose * B * P = (u : K) • C := by
        simp only [B, B0, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc P.transpose * (Pinv.transpose * C * Pinv) * P
            = (Pinv * P).transpose * C * (Pinv * P) := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = C := by rw [hPinvP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hpa := hpres_all B hBsym hBdet
      have hsm := hsmul_A0 u C hCsym hCdet
      have hBmem : B ∈ Fiber A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBsym, hBdet, hu, ?_, ?_⟩
        · rw [← hpa.2.2.1, hPB]; exact hsm.1.mpr hCtr
        · rw [← hpa.2.2.2, hPB]; exact hsm.2.mpr hCtri
      refine ⟨B, hBmem, ?_⟩
      dsimp
      have hPBne : P.transpose * B * P ≠ 0 := by
        intro h0; have := hpa.2.1; rw [h0, Matrix.det_zero] at this; exact this rfl
      have huniq := (Classical.choose_spec (existsUnique_smul_normalized hPBne)).2 u⁻¹ (by
        rw [hPB]; simpa [smul_smul] using hCnorm)
      rw [← huniq, hPB]
      simp [smul_smul]
  -- Finally, sum Fiber A over A ∈ SmoothNorm!
  have htotal : (TrianglePairs K).ncard = (SmoothNorm.sigma Fiber).card := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      have hp' : p ∈ TrianglePairs K := by simpa using hp
      rcases hp' with ⟨h1s, h2s, h1d, h2d, h1n, h2n, htr, htri⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1s, h1d, h1n⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2s, h2d, h2n, htr, htri⟩⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congr_arg Sigma.fst h) (congr_arg Sigma.snd h)
    · intro s hs
      rcases Finset.mem_sigma.mp hs with ⟨hA, hB⟩
      rcases (Finset.mem_filter.mp hA).2 with ⟨h1s, h1d, h1n⟩
      rcases (Finset.mem_filter.mp hB).2 with ⟨h2s, h2d, h2n, htr, htri⟩
      exact ⟨(s.1, s.2), Set.mem_toFinset.mpr ⟨h1s, h2s, h1d, h2d, h1n, h2n, htr, htri⟩, rfl⟩
  rw [htotal, Finset.card_sigma, Finset.sum_congr rfl hcard_Fiber, Finset.sum_const, smul_eq_mul,
      hcard_SmoothNorm, hcard_Fiber_A0]
  ring

end OMA.P_arxiv_2309_16978

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16978.main :=
  OMA.P_arxiv_2309_16978.poncelet_triangle_count
