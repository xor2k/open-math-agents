import OMAStatements.S_mo_483846
open OMA.S_mo_483846
open scoped InnerProductSpace BigOperators
open Set
namespace Proof483846
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ray_bdd [FiniteDimensional ℝ E] (T : Module.End ℝ E) :
    BddAbove (range (fun x : {x : E // x ≠ 0} => ⟪T x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2)) := by
  let S : E →L[ℝ] E := LinearMap.toContinuousLinearMap T
  refine ⟨‖S‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := norm_pos_iff.mpr x.property
  apply (div_le_iff₀ (by positivity : 0 < ‖(x : E)‖ ^ 2)).2
  calc
    _ ≤ ‖S (x : E)‖ * ‖(x : E)‖ := real_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖(x : E)‖) * ‖(x : E)‖ :=
      mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

lemma ray_le [FiniteDimensional ℝ E] (T : Module.End ℝ E) (x : E) :
    ⟪T x, x⟫_ℝ ≤ largestEigenvalue T * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (div_le_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).1
    (le_ciSup (ray_bdd T) (⟨x, hx⟩ : {x : E // x ≠ 0}))

lemma ray_upper [Nontrivial E] (T : Module.End ℝ E) (a : ℝ)
    (h : ∀ x : E, ‖x‖ = 1 → ⟪T x, x⟫_ℝ ≤ a) : largestEigenvalue T ≤ a := by
  haveI : Nonempty {x : E // x ≠ 0} := ⟨⟨_, (exists_ne (0 : E)).choose_spec⟩⟩
  apply ciSup_le
  intro x
  have hn : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.property
  have hy : ‖‖(x : E)‖⁻¹ • (x : E)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hh := h _ hy
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
  apply (div_le_iff₀ (by positivity : 0 < ‖(x : E)‖ ^ 2)).2
  have hhh := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖(x : E)‖)
  convert hhh using 1
  field_simp

lemma eig_low [FiniteDimensional ℝ E] (T : Module.End ℝ E) {x : E} (hx : x ≠ 0)
    {a : ℝ} (he : T x = a • x) : a ≤ largestEigenvalue T := by
  have h := ray_le T x
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h (by positivity)

lemma hp_apply (T : Module.End ℝ E) (x : E) (a : ℝ) (h : T x = a • x) (k : ℕ) :
    (T ^ k) x = a ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ', mul_comm a]

lemma power_pos [FiniteDimensional ℝ E] (T : Module.End ℝ E) (hs : T.IsSymmetric)
    (hsp : spectrum ℝ T ⊆ Icc 0 1) (k : ℕ) (x : E) :
    0 ≤ ⟪(T ^ k - T ^ (k + 1)) x, x⟫_ℝ := by
  let b := hs.eigenvectorBasis rfl
  let v := hs.eigenvalues rfl
  let H := T ^ k - T ^ (k + 1)
  have he (i) : T (b i) = v i • b i := hs.apply_eigenvectorBasis rfl i
  have hh (i) : H (b i) = (v i ^ k * (1 - v i)) • b i := by
    change (T ^ k) (b i) - (T ^ (k + 1)) (b i) = _
    rw [hp_apply _ _ _ (he i), hp_apply _ _ _ (he i), ← sub_smul, pow_succ]
    congr 1
    ring
  have hv (i) : v i ∈ Icc (0 : ℝ) 1 := hsp
    (Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr
          ⟨Module.End.mem_eigenspace_iff.mpr (he i), by
            intro hz
            have := b.norm_eq_one i
            simp [hz] at this⟩)))
  change 0 ≤ ⟪H x, x⟫_ℝ
  conv in H x => rw [← b.sum_repr x, map_sum]
  rw [sum_inner]
  apply Finset.sum_nonneg
  intro i hi
  rw [map_smul, hh, real_inner_smul_left, real_inner_smul_left, b.repr_apply_apply]
  have hi' := hv i
  have hnon : 0 ≤ v i ^ k * (1 - v i) := mul_nonneg (pow_nonneg hi'.1 _) (sub_nonneg.mpr hi'.2)
  nlinarith [mul_nonneg hnon (sq_nonneg ⟪b i, x⟫_ℝ)]

lemma symmetric_bound (H : Module.End ℝ E) (hs : H.IsSymmetric)
    (h0 : ∀ x, 0 ≤ ⟪H x, x⟫_ℝ) (a : ℝ)
    (ha : ∀ x, ⟪H x, x⟫_ℝ ≤ a * ‖x‖ ^ 2) (u v : E)
    (hn : ‖u‖ ^ 2 = ‖v‖ ^ 2) :
    ⟪H u, v⟫_ℝ ≤ a * (‖v‖ ^ 2 + ⟪u, v⟫_ℝ) / 2 := by
  have h₁ := ha (u + v)
  have h₂ := h0 (u - v)
  rw [← real_inner_self_eq_norm_sq, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, inner_add_right, inner_add_right] at h₁
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h₂
  rw [hs v u, real_inner_comm (H u) v] at h₁ h₂
  rw [real_inner_comm u v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn] at h₁
  linarith

lemma ip_coord {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x.ofLp i * y.ofLp i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

lemma ip_diag {d : ℕ} (f : Fin d → ℝ) (x : Frobenius d) :
    ⟪flatten (Matrix.diagonal f), x⟫_ℝ = ∑ i, f i * x.ofLp (i,i) := by
  rw [ip_coord, Fintype.sum_prod_type]
  simp [flatten, Matrix.diagonal_apply]

lemma flat_one {d : ℕ} :
    flatten (1 : Matrix (Fin d) (Fin d) ℝ) = flatten (Matrix.diagonal fun _ => 1) := by
  congr 1

lemma coord_one {d : ℕ} (i : Fin d) :
    (flatten (1 : Matrix (Fin d) (Fin d) ℝ)).ofLp (i,i) = 1 := by
  simp [flatten]

def outer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Frobenius d :=
  WithLp.toLp 2 fun ij => x.ofLp ij.1 * x.ofLp ij.2

lemma ip_outer {d : ℕ} (y : Frobenius d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(unflatten y).toEuclideanLin x, x⟫_ℝ = ⟪y, outer x⟫_ℝ := by
  rw [ip_coord, ip_coord, Fintype.sum_prod_type, Matrix.toEuclideanLin_apply]
  simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul, unflatten, Matrix.of_apply, outer]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change (y.ofLp (i,j) * x.ofLp j) * x.ofLp i = _
  ring

lemma norm_outer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    ‖outer x‖ ^ 2 = 1 := by
  have hh : (∑ i, x.ofLp i * x.ofLp i) = 1 := by
    rw [← ip_coord, real_inner_self_eq_norm_sq, hx]
    norm_num
  rw [← real_inner_self_eq_norm_sq, ip_coord, Fintype.sum_prod_type, ← one_mul (1 : ℝ),
    ← hh, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (x.ofLp i * x.ofLp j) * (x.ofLp i * x.ofLp j) = _
  ring

lemma upper {d k : ℕ} (hd : 0 < d) {Q : Module.End ℝ (Frobenius d)}
    (hQ : Admissible Q) (hpos : 0 < largestEigenvalue (Q ^ k - Q ^ (k + 1))) :
    ratio (Q ^ k - Q ^ (k + 1)) ≤ (1 + Real.sqrt (d : ℝ)) / 2 := by
  let H := Q ^ k - Q ^ (k + 1)
  let s := Real.sqrt (d : ℝ)
  let I : Frobenius d := flatten 1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.2 hd'
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt hd'.le
  have hI : ‖I‖ ^ 2 = (d : ℝ) := by
    change ‖flatten (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    have he := congrArg (fun z : Frobenius d => ⟪z, flatten 1⟫_ℝ) flat_one
    rw [he, ip_diag]
    simp [coord_one]
  change largestEigenvalue (unflatten (H I)).toEuclideanLin / largestEigenvalue H ≤ _
  apply (div_le_iff₀ hpos).2
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply ray_upper
  intro x hx
  let u := s⁻¹ • I
  have hu : ‖u‖ ^ 2 = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, hI, ← hs2]
    field_simp
  have huv : ⟪u, outer x⟫_ℝ = s⁻¹ := by
    dsimp [u, I]
    rw [real_inner_smul_left, flat_one, ip_diag]
    have h := real_inner_self_eq_norm_sq x
    rw [ip_coord, hx] at h
    change s⁻¹ * (∑ i, 1 * (x.ofLp i * x.ofLp i)) = _
    simpa using congrArg (fun z : ℝ => s⁻¹ * z) h
  have hh := symmetric_bound H ((hQ.1.pow k).sub (hQ.1.pow (k+1)))
    (power_pos Q hQ.1 hQ.2.2.1 k) (largestEigenvalue H) (ray_le H) u (outer x)
    (hu.trans (norm_outer x hx).symm)
  rw [norm_outer x hx, huv] at hh
  change ⟪H (s⁻¹ • I), outer x⟫_ℝ ≤ _ at hh
  rw [map_smul, real_inner_smul_left] at hh
  rw [ip_outer]
  have hmul := mul_le_mul_of_nonneg_left hh hs.le
  calc
    _ = s * (s⁻¹ * ⟪H I, outer x⟫_ℝ) := by field_simp
    _ ≤ _ := hmul
    _ = _ := by change _ = (1 + s) / 2 * largestEigenvalue H; field_simp; ring

noncomputable def rankMap (t : ℝ) (w : E) : Module.End ℝ E where
  toFun x := (t * ⟪w, x⟫_ℝ) • w
  map_add' x y := by rw [inner_add_right, mul_add, add_smul]
  map_smul' a x := by
    rw [real_inner_smul_right, smul_smul, RingHom.id_apply]
    congr 1
    ring

lemma rank_apply (t : ℝ) (w x : E) : rankMap t w x = (t * ⟪w, x⟫_ℝ) • w := rfl

lemma rank_eig (t : ℝ) (w : E) : rankMap t w w = (t * ‖w‖ ^ 2) • w := by
  rw [rank_apply, real_inner_self_eq_norm_sq]

lemma rank_symm (t : ℝ) (w : E) : (rankMap t w).IsSymmetric := by
  intro x y
  rw [rank_apply, rank_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm x w]
  ring

lemma rank_spec [FiniteDimensional ℝ E] (t : ℝ) (w : E)
    (ht : t * ‖w‖ ^ 2 ∈ Icc (0 : ℝ) 1) : spectrum ℝ (rankMap t w) ⊆ Icc 0 1 := by
  intro z hz
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  obtain ⟨he, hn⟩ := Module.End.hasEigenvector_iff.mp hx
  have he := Module.End.mem_eigenspace_iff.mp he
  rw [rank_apply] at he
  by_cases h : ⟪w, x⟫_ℝ = 0
  · rw [h, mul_zero, zero_smul] at he
    have hz' := (smul_eq_zero.mp he.symm).resolve_right hn
    simp [hz']
  · have hh := congrArg (fun y : E => ⟪w, y⟫_ℝ) he
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
    have hh' : (t * ‖w‖ ^ 2) * ⟪w, x⟫_ℝ = z * ⟪w, x⟫_ℝ := by
      linear_combination hh
    rwa [← mul_right_cancel₀ h hh']

lemma rank_power (t : ℝ) (w x : E) (l : ℕ) :
    (rankMap t w ^ (l + 1)) x = ((t * ‖w‖ ^ 2) ^ l * t * ⟪w, x⟫_ℝ) • w := by
  rw [pow_succ, Module.End.mul_apply, rank_apply, map_smul, hp_apply _ _ _ (rank_eig t w),
    smul_smul]
  congr 1
  ring

lemma rank_diff (t : ℝ) (w : E) (l : ℕ) :
    rankMap t w ^ (l + 1) - rankMap t w ^ (l + 1 + 1) =
      rankMap ((t * ‖w‖ ^ 2) ^ l * t * (1 - t * ‖w‖ ^ 2)) w := by
  ext x
  rw [LinearMap.sub_apply, rank_power, rank_power, rank_apply, ← sub_smul, pow_succ]
  congr 1
  ring

lemma rank_max [FiniteDimensional ℝ E] (t : ℝ) (ht : 0 ≤ t) (w : E) (hw : w ≠ 0) :
    largestEigenvalue (rankMap t w) = t * ‖w‖ ^ 2 := by
  haveI : Nontrivial E := ⟨⟨w, 0, hw⟩⟩
  apply le_antisymm _ (eig_low _ hw (rank_eig t w))
  apply ray_upper
  intro x hx
  rw [rank_apply, real_inner_smul_left]
  have hi := abs_real_inner_le_norm w x
  rw [hx, mul_one] at hi
  have hh : ⟪w, x⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
    calc
      _ = |⟪w, x⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hi _
  nlinarith [mul_le_mul_of_nonneg_left hh ht]

lemma rank_cp {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) (t : ℝ) (ht : 0 ≤ t) :
    IsCompletelyPositive (rankMap t (flatten (Matrix.diagonal f))) := by
  classical
  intro n A hA
  let D (b : Fin d) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
    Matrix.diagonal fun i => if b = i.2 then 1 else 0
  let B (a : Fin d) := A.submatrix (fun i : Fin n × Fin d => (i.1,a)) (fun i : Fin n × Fin d => (i.1,a))
  let Z (a b : Fin d) := D b * B a * (D b).conjTranspose
  have hz (a b) : (Z a b).PosSemidef := (hA.submatrix _).mul_mul_conjTranspose_same _
  have heq (a b : Fin d) (i j : Fin n × Fin d) :
      Z a b i j = (if b = i.2 then 1 else 0) * A (i.1,a) (j.1,a) * (if b = j.2 then 1 else 0) := by
    simp [Z, D, B, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsum : (∑ a : Fin d, ∑ b : Fin d, (t * f a * f b) • Z a b).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro a ha
    apply Matrix.posSemidef_sum
    intro b hb
    exact (hz a b).smul (mul_nonneg (mul_nonneg ht (hf a)) (hf b))
  convert hsum using 1
  ext i j
  simp only [Matrix.of_apply, rank_apply, ip_diag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, heq]
  change (t * (∑ a, f a * A (i.1,a) (j.1,a))) * (Matrix.diagonal f i.2 j.2) = _
  rw [Matrix.diagonal_apply]
  by_cases hh : i.2 = j.2
  · simp only [hh, if_true]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      ite_self, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · rw [if_neg hh]
    simp only [mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hbi : b = i.2
    · have hbj : b ≠ j.2 := fun hb => hh (hbi.symm.trans hb)
      simp [hbi, hh]
    · simp [hbi]

lemma attain (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ Q : Module.End ℝ (Frobenius d), Admissible Q ∧
      0 < largestEigenvalue (Q ^ k - Q ^ (k + 1)) ∧
      (1 + Real.sqrt (d : ℝ)) / 2 = ratio (Q ^ k - Q ^ (k + 1)) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let o : Fin d := ⟨0, hd⟩
  let s := Real.sqrt (d : ℝ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.2 hd'
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt hd'.le
  let f : Fin d → ℝ := fun i => 1 + if i = o then s else 0
  have hf (i) : 0 ≤ f i := by
    dsimp [f]
    split <;> linarith
  have hf' (i) : f i ≤ 1 + s := by
    dsimp [f]
    split <;> linarith
  have hfo : f o = 1 + s := by simp [f]
  let w := flatten (Matrix.diagonal f)
  let m := ‖w‖ ^ 2
  let b := (d : ℝ) + s
  have hb : 0 < b := add_pos hd' hs
  have hsum : (∑ i, f i) = b := by
    simp [f, b, Finset.sum_add_distrib]
  have hwI : ⟪w, flatten (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = b := by
    rw [ip_diag]
    simpa [coord_one] using hsum
  have hm : m = 2 * b := by
    change ‖w‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ip_diag]
    change (∑ i, f i * Matrix.diagonal f i i) = _
    simp only [Matrix.diagonal_apply_eq]
    have he (i) : f i * f i = 1 + if i = o then 2 * s + s ^ 2 else 0 := by
      by_cases hi : i = o <;> simp [f, hi] <;> ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp [b]
    linarith
  have hm0 : 0 < m := by rw [hm]; positivity
  have hw : w ≠ 0 := by
    intro hz
    change 0 < ‖w‖ ^ 2 at hm0
    simp [hz] at hm0
  let D := 1 + m + b * (1 + s)
  have hD : 0 < D := by dsimp [D]; positivity
  let t := D⁻¹
  have ht : 0 < t := inv_pos.mpr hD
  have hp0 : 0 < t * m := mul_pos ht hm0
  have hp1 : t * m < 1 := by
    change D⁻¹ * m < 1
    rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hD, one_mul]
    dsimp [D]
    nlinarith
  let Q := rankMap t w
  have hQ : Admissible Q := by
    refine ⟨rank_symm t w, rank_cp f hf t ht.le, rank_spec t w ⟨hp0.le, hp1.le⟩, ?_⟩
    have he : (1 : Matrix (Fin d) (Fin d) ℝ) - unflatten (Q (flatten 1)) =
        Matrix.diagonal (fun i => 1 - t * b * f i) := by
      ext i j
      change (1 : Matrix (Fin d) (Fin d) ℝ) i j - (rankMap t w (flatten 1)).ofLp (i,j) = _
      rw [rank_apply, hwI]
      change (1 : Matrix (Fin d) (Fin d) ℝ) i j - (t * b) * Matrix.diagonal f i j = _
      by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
    rw [he]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ 1 - t * b * f i
    apply sub_nonneg.mpr
    change D⁻¹ * b * f i ≤ 1
    rw [mul_assoc, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hD, one_mul]
    have hh := mul_le_mul_of_nonneg_left (hf' i) hb.le
    dsimp [D]
    linarith
  let a := (t * m) ^ l * t * (1 - t * m)
  have ha : 0 < a := mul_pos (mul_pos (pow_pos hp0 _) ht) (sub_pos.mpr hp1)
  have hH : Q ^ (l + 1) - Q ^ (l + 1 + 1) = rankMap a w := rank_diff t w l
  have hL : largestEigenvalue (Q ^ (l + 1) - Q ^ (l + 1 + 1)) = a * m := by
    rw [hH, rank_max a ha.le w hw]
  have hL0 : 0 < largestEigenvalue (Q ^ (l + 1) - Q ^ (l + 1 + 1)) := by
    rw [hL]
    positivity
  refine ⟨Q, hQ, hL0, le_antisymm ?_ (upper hd hQ hL0)⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single o 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have hwe : ⟪w, outer e⟫_ℝ = 1 + s := by
    rw [ip_diag]
    change (∑ i, f i * (e.ofLp i * e.ofLp i)) = _
    simp [e, EuclideanSpace.single_apply, hfo, mul_ite]
  unfold ratio
  rw [hH, rank_max a ha.le w hw]
  apply (le_div_iff₀ (mul_pos ha hm0)).2
  have hh := ray_le (unflatten (rankMap a w (flatten 1))).toEuclideanLin e
  rw [he, one_pow, mul_one, ip_outer, rank_apply, hwI, real_inner_smul_left, hwe] at hh
  calc
    _ = (a * b) * (1 + s) := by change (1 + s) / 2 * (a * m) = _; rw [hm]; ring
    _ ≤ _ := by simpa only [rank_apply, hwI] using hh

end Proof483846
theorem OMA.solution : type_of% @OMA.S_mo_483846.main := by
  intro d k hd hk
  refine ⟨Proof483846.attain d k hd hk, ?_⟩
  rintro r ⟨Q, hQ, hp, rfl⟩
  exact Proof483846.upper hd hQ hp
