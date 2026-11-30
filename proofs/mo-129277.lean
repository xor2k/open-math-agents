import OMAStatements.S_mo_129277

/-!
Proof of the CG and GMRES residual and energy comparison bounds on symmetric
positive-definite linear systems, together with the sharp two-eigenvalue
example attaining the condition-number bound at the first step.
-/

noncomputable section

namespace OMA.P_mo_129277

open scoped RealInnerProductSpace BigOperators
open OMA.S_mo_129277

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma apply_eq_sum {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric) (x : E n) :
    let v := hs.eigenvectorBasis rfl
    A x = ∑ i, (hs.eigenvalues rfl i * ⟪v i, x⟫) • v i := by
  intro v
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hs.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
  simp [v]

private lemma norm_sq_eq_sum {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric) (x : E n) :
    let v := hs.eigenvectorBasis rfl
    ‖x‖ ^ 2 = ∑ i, ⟪v i, x⟫ ^ 2 := by
  intro v
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [← v.sum_repr' x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_trivial, inner_sum]
  have horth : ∀ j, ⟪v i, ⟪v j, x⟫ • v j⟫ = if i = j then ⟪v i, x⟫ else 0 := fun j => by
    rw [inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp_rw [horth]
  simp [sq]

private lemma inner_apply_eq_sum {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric) (x : E n) :
    let v := hs.eigenvectorBasis rfl
    ⟪x, A x⟫ = ∑ i, hs.eigenvalues rfl i * ⟪v i, x⟫ ^ 2 := by
  intro v
  nth_rw 1 [← v.sum_repr' x]
  rw [apply_eq_sum A hs x, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_trivial, inner_sum]
  dsimp only [v]
  have horth : ∀ j,
      ⟪hs.eigenvectorBasis rfl i,
        (hs.eigenvalues rfl j * ⟪hs.eigenvectorBasis rfl j, x⟫) • hs.eigenvectorBasis rfl j⟫ =
        if i = j then hs.eigenvalues rfl i * ⟪hs.eigenvectorBasis rfl i, x⟫ else 0 := fun j => by
    rw [inner_smul_right, orthonormal_iff_ite.mp (hs.eigenvectorBasis rfl).orthonormal i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp_rw [horth]
  simp
  ring

private lemma norm_apply_sq_eq_sum {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric) (x : E n) :
    let v := hs.eigenvectorBasis rfl
    ‖A x‖ ^ 2 = ∑ i, hs.eigenvalues rfl i ^ 2 * ⟪v i, x⟫ ^ 2 := by
  intro v
  rw [← real_inner_self_eq_norm_sq, apply_eq_sum A hs x, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_trivial, inner_sum]
  dsimp only [v]
  have horth : ∀ j,
      ⟪hs.eigenvectorBasis rfl i,
        (hs.eigenvalues rfl j * ⟪hs.eigenvectorBasis rfl j, x⟫) • hs.eigenvectorBasis rfl j⟫ =
        if i = j then hs.eigenvalues rfl i * ⟪hs.eigenvectorBasis rfl i, x⟫ else 0 := fun j => by
    rw [inner_smul_right, orthonormal_iff_ite.mp (hs.eigenvectorBasis rfl).orthonormal i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp_rw [horth]
  simp
  ring

private lemma inner_apply_ge_mul_norm_sq {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M) (x : E n) :
    m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫ := by
  rw [inner_apply_eq_sum A hs x, norm_sq_eq_sum A hs x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (heig i).1 (sq_nonneg _)

private lemma norm_apply_sq_ge {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (x : E n) :
    m ^ 2 * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
  rw [norm_apply_sq_eq_sum A hs x, norm_sq_eq_sum A hs x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : m ^ 2 ≤ hs.eigenvalues rfl i ^ 2 :=
    sq_le_sq' (by linarith [(heig i).1]) (heig i).1
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma kantorovich {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M) (x : E n) :
    4 * m * M * ‖x‖ ^ 2 * ‖A x‖ ^ 2 ≤ (m + M) ^ 2 * ⟪x, A x⟫ ^ 2 := by
  let v := hs.eigenvectorBasis rfl
  have hterm : ∀ i,
      (m * M + hs.eigenvalues rfl i ^ 2) * ⟪v i, x⟫ ^ 2 ≤
        ((m + M) * hs.eigenvalues rfl i) * ⟪v i, x⟫ ^ 2 := by
    intro i
    have hi := heig i
    have hquad : 0 ≤ (hs.eigenvalues rfl i - m) * (M - hs.eigenvalues rfl i) :=
      mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hsum
  rw [← norm_sq_eq_sum A hs x, ← norm_apply_sq_eq_sum A hs x, ← inner_apply_eq_sum A hs x] at hsum
  have hX : 0 ≤ m * M * ‖x‖ ^ 2 := mul_nonneg (mul_nonneg hm.le (hm.le.trans hmM)) (sq_nonneg _)
  have hY : 0 ≤ ‖A x‖ ^ 2 := sq_nonneg _
  have hS : 0 ≤ (m + M) * ⟪x, A x⟫ :=
    mul_nonneg (by linarith) (le_trans (mul_nonneg hm.le (sq_nonneg _))
      (inner_apply_ge_mul_norm_sq A hs heig x))
  have hXY : 4 * (m * M * ‖x‖ ^ 2) * ‖A x‖ ^ 2 ≤ (m * M * ‖x‖ ^ 2 + ‖A x‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (m * M * ‖x‖ ^ 2 - ‖A x‖ ^ 2)]
  have hsq : (m * M * ‖x‖ ^ 2 + ‖A x‖ ^ 2) ^ 2 ≤ ((m + M) * ⟪x, A x⟫) ^ 2 := by
    nlinarith
  linarith

private lemma exists_CG {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r : E n) (K : Submodule ℝ (E n)) :
    ∃ x, CG A r K x := by
  let T : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp (A.comp K.subtype)
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ⟪T x, x⟫ = 0 := by rw [hx, inner_zero_left]
    have hinner : ⟪T x, x⟫ = ⟪(x : E n), A (x : E n)⟫ := by
      change ⟪K.orthogonalProjectionOnto (A (x : E n)), x⟫ = _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_comm]
    rw [hinner] at h0
    have hm_le := inner_apply_ge_mul_norm_sq A hs heig (x : E n)
    have hnorm : ‖(x : E n)‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖(x : E n)‖ = 0 := by nlinarith [norm_nonneg (x : E n)]
    exact Subtype.ext (norm_eq_zero.mp hnorm0)
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  obtain ⟨x, hx⟩ := hT_surj (K.orthogonalProjectionOnto r)
  refine ⟨(x : E n), x.2, ?_⟩
  have hproj : K.orthogonalProjectionOnto (r - A (x : E n)) = 0 := by
    rw [map_sub]
    change K.orthogonalProjectionOnto r - T x = 0
    rw [hx, sub_self]
  have horth : r - A (x : E n) ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj
  intro y hy
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal K _).mp horth y hy

private lemma exists_GMRES {n : ℕ} (A : E n →ₗ[ℝ] E n) (r : E n) (K : Submodule ℝ (E n)) :
    ∃ y, GMRES A r K y := by
  let AK : Submodule ℝ (E n) := K.map A
  have hmem : AK.starProjection r ∈ AK := Submodule.coe_mem (AK.orthogonalProjectionOnto r)
  obtain ⟨y, hyK, hyA⟩ := Submodule.mem_map.mp hmem
  refine ⟨y, hyK, ?_⟩
  intro z hzK
  have horth : r - A y ∈ AKᗮ := by
    rw [hyA]
    exact Submodule.sub_starProjection_mem_orthogonal r
  have hsub : A y - A z ∈ AK := AK.sub_mem (hyA ▸ hmem) (Submodule.mem_map_of_mem hzK)
  have h0 : ⟪r - A y, A y - A z⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal AK _).mp horth (A y - A z) hsub
  have hrew : r - A z = (r - A y) + (A y - A z) := by abel
  have hsq : ‖r - A z‖ ^ 2 = ‖r - A y‖ ^ 2 + ‖A y - A z‖ ^ 2 := by
    rw [hrew, norm_add_sq_real, h0]
    ring
  have hsq_le : ‖r - A y‖ ^ 2 ≤ ‖r - A z‖ ^ 2 := by
    linarith [sq_nonneg ‖A y - A z‖]
  nlinarith [norm_nonneg (r - A y), norm_nonneg (r - A z)]

private lemma gmres_ortho {n : ℕ} (A : E n →ₗ[ℝ] E n) (r : E n) (K : Submodule ℝ (E n))
    {xg : E n} (hgm : GMRES A r K xg) :
    ∀ z ∈ K, ⟪r - A xg, A z⟫ = 0 := by
  intro z hz
  by_contra hne
  let c : ℝ := ⟪r - A xg, A z⟫
  let t : ℝ := c / (‖A z‖ ^ 2 + 1)
  have hmem : xg + t • z ∈ K := K.add_mem hgm.1 (K.smul_mem t hz)
  have hmin : ‖r - A xg‖ ^ 2 ≤ ‖r - A (xg + t • z)‖ ^ 2 := by
    have hle := hgm.2 (xg + t • z) hmem
    nlinarith [norm_nonneg (r - A xg), norm_nonneg (r - A (xg + t • z))]
  have hrew : r - A (xg + t • z) = (r - A xg) - t • A z := by
    rw [map_add, map_smul]
    abel
  have hsq : ‖r - A (xg + t • z)‖ ^ 2 =
      ‖r - A xg‖ ^ 2 - 2 * t * c + t ^ 2 * ‖A z‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [c]
    ring
  rw [hsq] at hmin
  have hquad : 0 ≤ -2 * t * c + t ^ 2 * ‖A z‖ ^ 2 := by linarith
  have hden : 0 < ‖A z‖ ^ 2 + 1 := by positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hne
  have hcalc : -2 * t * c + t ^ 2 * ‖A z‖ ^ 2 =
      -c ^ 2 * (‖A z‖ ^ 2 + 2) / (‖A z‖ ^ 2 + 1) ^ 2 := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  rw [hcalc] at hquad
  have hneg : -c ^ 2 * (‖A z‖ ^ 2 + 2) / (‖A z‖ ^ 2 + 1) ^ 2 =
      -(c ^ 2 * (‖A z‖ ^ 2 + 2) / (‖A z‖ ^ 2 + 1) ^ 2) := by ring
  rw [hneg] at hquad
  have hpos : 0 < c ^ 2 * (‖A z‖ ^ 2 + 2) / (‖A z‖ ^ 2 + 1) ^ 2 := by positivity
  linarith

private lemma residual_ratio_bound {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r : E n) (K : Submodule ℝ (E n)) {xc xg : E n}
    (hcg : CG A r K xc) (hgm : GMRES A r K xg) :
    2 * Real.sqrt (m * M) * ‖r - A xc‖ ≤ (m + M) * ‖r - A xg‖ := by
  let rc := r - A xc
  let rg := r - A xg
  let d := xc - xg
  have hdK : d ∈ K := K.sub_mem hcg.1 hgm.1
  have hrc : rc = rg - A d := by
    dsimp [rc, rg, d]
    rw [map_sub]
    abel
  by_cases hd0 : d = 0
  · have hrc_eq : rc = rg := by rw [hrc, hd0, map_zero, sub_zero]
    rw [show r - A xc = rc from rfl, hrc_eq]
    have hmM0 : 0 ≤ m * M := mul_nonneg hm.le (hm.le.trans hmM)
    have h2 : 2 * Real.sqrt (m * M) ≤ m + M := by
      have hsq : (2 * Real.sqrt (m * M)) ^ 2 ≤ (m + M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmM0]
        nlinarith [sq_nonneg (m - M)]
      nlinarith [Real.sqrt_nonneg (m * M)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have hnorm_d_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd0)
    have hAd_pos : 0 < ‖A d‖ ^ 2 := by
      have h := norm_apply_sq_ge A hs hm heig d
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      nlinarith
    have hdAd_pos : 0 < ⟪d, A d⟫ := by
      have h := inner_apply_ge_mul_norm_sq A hs heig d
      nlinarith
    have hrg_Ad : ⟪rg, A d⟫ = 0 := gmres_ortho A r K hgm d hdK
    have hrc_sq : ‖rc‖ ^ 2 = ‖rg‖ ^ 2 + ‖A d‖ ^ 2 := by
      rw [hrc, norm_sub_sq_real, hrg_Ad]
      ring
    have hrc_d : ⟪rc, d⟫ = 0 := hcg.2 d hdK
    have hrg_d : ⟪rg, d⟫ = ⟪d, A d⟫ := by
      have h1 : 0 = ⟪rg - A d, d⟫ := by rw [← hrc]; exact hrc_d.symm
      rw [inner_sub_left] at h1
      have h2 : ⟪A d, d⟫ = ⟪d, A d⟫ := real_inner_comm _ _
      linarith
    let s : ℝ := ⟪d, A d⟫ / ‖A d‖ ^ 2
    have hcs_lhs : ⟪rg, d - s • A d⟫ = ⟪d, A d⟫ := by
      rw [inner_sub_right, inner_smul_right, hrg_d, hrg_Ad, mul_zero, sub_zero]
    have hcs_norm : ‖d - s • A d‖ ^ 2 = ‖d‖ ^ 2 - ⟪d, A d⟫ ^ 2 / ‖A d‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [s]
      field_simp [hAd_pos.ne']
      ring
    have hcs : ⟪d, A d⟫ ^ 2 ≤ ‖rg‖ ^ 2 * (‖d‖ ^ 2 - ⟪d, A d⟫ ^ 2 / ‖A d‖ ^ 2) := by
      have h := abs_real_inner_le_norm rg (d - s • A d)
      have hsq : ⟪rg, d - s • A d⟫ ^ 2 ≤ (‖rg‖ * ‖d - s • A d‖) ^ 2 := by
        rw [← sq_abs ⟪rg, d - s • A d⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [hcs_lhs, mul_pow, hcs_norm] at hsq
      exact hsq
    have hAd_ne : ‖A d‖ ≠ 0 := by
      intro h; rw [h] at hAd_pos; norm_num at hAd_pos
    have hkey : ⟪d, A d⟫ ^ 2 * ‖rc‖ ^ 2 ≤ ‖rg‖ ^ 2 * ‖d‖ ^ 2 * ‖A d‖ ^ 2 := by
      have h1 : ⟪d, A d⟫ ^ 2 * ‖A d‖ ^ 2 ≤
          ‖rg‖ ^ 2 * (‖d‖ ^ 2 * ‖A d‖ ^ 2 - ⟪d, A d⟫ ^ 2) := by
        have h' := mul_le_mul_of_nonneg_right hcs hAd_pos.le
        have hlhs : ‖rg‖ ^ 2 * (‖d‖ ^ 2 - ⟪d, A d⟫ ^ 2 / ‖A d‖ ^ 2) * ‖A d‖ ^ 2 =
            ‖rg‖ ^ 2 * (‖d‖ ^ 2 * ‖A d‖ ^ 2 - ⟪d, A d⟫ ^ 2) := by
          field_simp [hAd_ne]
        linarith
      rw [hrc_sq]
      linarith
    have hkant := kantorovich A hs hm hmM heig d
    have hM : 0 < M := lt_of_lt_of_le hm hmM
    have hmM_pos : 0 < 4 * m * M := by positivity
    have hscaled : (4 * m * M * ‖rc‖ ^ 2) * ⟪d, A d⟫ ^ 2 ≤
        ((m + M) ^ 2 * ‖rg‖ ^ 2) * ⟪d, A d⟫ ^ 2 := by
      calc
        (4 * m * M * ‖rc‖ ^ 2) * ⟪d, A d⟫ ^ 2
          = (4 * m * M) * (⟪d, A d⟫ ^ 2 * ‖rc‖ ^ 2) := by ring
        _ ≤ (4 * m * M) * (‖rg‖ ^ 2 * ‖d‖ ^ 2 * ‖A d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hkey hmM_pos.le
        _ = ‖rg‖ ^ 2 * (4 * m * M * ‖d‖ ^ 2 * ‖A d‖ ^ 2) := by ring
        _ ≤ ‖rg‖ ^ 2 * ((m + M) ^ 2 * ⟪d, A d⟫ ^ 2) :=
            mul_le_mul_of_nonneg_left hkant (sq_nonneg _)
        _ = ((m + M) ^ 2 * ‖rg‖ ^ 2) * ⟪d, A d⟫ ^ 2 := by ring
    have hdAd_sq_pos : 0 < ⟪d, A d⟫ ^ 2 := sq_pos_of_pos hdAd_pos
    have hfinal_sq : 4 * m * M * ‖rc‖ ^ 2 ≤ (m + M) ^ 2 * ‖rg‖ ^ 2 :=
      le_of_mul_le_mul_right hscaled hdAd_sq_pos
    have hsq_eq : (2 * Real.sqrt (m * M) * ‖rc‖) ^ 2 ≤ ((m + M) * ‖rg‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm.le (hm.le.trans hmM)), mul_pow]
      linarith
    have hLHS_nonneg : 0 ≤ 2 * Real.sqrt (m * M) * ‖rc‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hRHS_nonneg : 0 ≤ (m + M) * ‖rg‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    nlinarith

private lemma energy_comparison {n : ℕ} (A : E n →ₗ[ℝ] E n) (hs : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (heig : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r : E n) (K : Submodule ℝ (E n)) {xc xg : E n}
    (hcg : CG A r K xc) (hgm : GMRES A r K xg) :
    ∀ sol, A sol = r → ⟪sol - xc, A (sol - xc)⟫ ≤ ⟪sol - xg, A (sol - xg)⟫ := by
  intro sol hsol
  let d := xg - xc
  have hdK : d ∈ K := K.sub_mem hgm.1 hcg.1
  have hsol_xg : sol - xg = (sol - xc) - d := by
    dsimp [d]
    abel
  have hA_sol_xc : A (sol - xc) = r - A xc := by
    rw [map_sub, hsol]
  have h1 : ⟪sol - xc, A d⟫ = 0 := by
    rw [← hs, hA_sol_xc]
    exact hcg.2 d hdK
  have h2 : ⟪d, A (sol - xc)⟫ = 0 := by
    rw [real_inner_comm, hA_sol_xc]
    exact hcg.2 d hdK
  have hexp : ⟪sol - xg, A (sol - xg)⟫ = ⟪sol - xc, A (sol - xc)⟫ + ⟪d, A d⟫ := by
    rw [hsol_xg, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
    ring
  have hdAd_nonneg : 0 ≤ ⟪d, A d⟫ :=
    le_trans (mul_nonneg hm.le (sq_nonneg _)) (inner_apply_ge_mul_norm_sq A hs heig d)
  linarith

end OMA.P_mo_129277

theorem OMA.solution : type_of% @OMA.S_mo_129277.main := by
  refine ⟨?_, ?_⟩
  · intro n A hs m M hm hmM heig r k
    refine ⟨OMA.P_mo_129277.exists_CG A hs hm heig r (OMA.S_mo_129277.krylov A r k),
      OMA.P_mo_129277.exists_GMRES A r (OMA.S_mo_129277.krylov A r k), ?_⟩
    intro xc xg hcg hgm
    refine ⟨hgm.2 xc hcg.1,
      OMA.P_mo_129277.residual_ratio_bound A hs hm hmM heig r (OMA.S_mo_129277.krylov A r k) hcg hgm,
      OMA.P_mo_129277.energy_comparison A hs hm heig r (OMA.S_mo_129277.krylov A r k) hcg hgm⟩
  · intro t ht
    have ht0 : 0 < t := by linarith
    have htne : t ≠ 0 := ht0.ne'
    have ht2_pos : 0 < t ^ 2 + 1 := by positivity
    have ht2_sub : 0 < t ^ 2 - 1 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_129277.cgStep
      field_simp [htne]
      ring
    · intro a
      have hdiff : OMA.S_mo_129277.residualSq t a -
          OMA.S_mo_129277.residualSq t (OMA.S_mo_129277.gmStep t) =
          t ^ 2 * (t ^ 2 + 1) * (a - OMA.S_mo_129277.gmStep t) ^ 2 := by
        unfold OMA.S_mo_129277.residualSq OMA.S_mo_129277.gmStep
        field_simp [ht2_pos.ne']
        ring
      have hnonneg : 0 ≤ t ^ 2 * (t ^ 2 + 1) * (a - OMA.S_mo_129277.gmStep t) ^ 2 := by
        positivity
      linarith
    · have heq : OMA.S_mo_129277.residualSq t (OMA.S_mo_129277.gmStep t) =
          (t ^ 2 - 1) ^ 2 / (t ^ 2 + 1) := by
        unfold OMA.S_mo_129277.residualSq OMA.S_mo_129277.gmStep
        field_simp [ht2_pos.ne']
        ring
      rw [heq]
      positivity
    · unfold OMA.S_mo_129277.residualSq OMA.S_mo_129277.cgStep OMA.S_mo_129277.gmStep
      field_simp [htne, ht2_pos.ne']
      ring
    · have hdiff : OMA.S_mo_129277.energySq t (OMA.S_mo_129277.gmStep t) -
          OMA.S_mo_129277.energySq t (OMA.S_mo_129277.cgStep t) =
          (t ^ 2 - 1) ^ 4 / (2 * t ^ 2 * (t ^ 2 + 1) ^ 2) := by
        unfold OMA.S_mo_129277.energySq OMA.S_mo_129277.cgStep OMA.S_mo_129277.gmStep
        field_simp [htne, ht2_pos.ne']
        ring
      have hpos : 0 < (t ^ 2 - 1) ^ 4 / (2 * t ^ 2 * (t ^ 2 + 1) ^ 2) := by positivity
      linarith
