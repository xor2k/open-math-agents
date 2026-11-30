import OMAStatements.S_mo_56032
import Mathlib

namespace OMA.P_mo_56032

open AddCircle MeasureTheory Set OMA.S_mo_56032

variable {T : ℝ} [hT : Fact (0 < T)]

lemma norm_fourier_apply (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- `|f̂(k)| ≤ ∫ |f|`. -/
lemma norm_coeff_le (f : AddCircle T → ℂ) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ ∫ x, ‖f x‖ ∂haarAddCircle := by
  unfold fourierCoeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext x
  rw [norm_smul, norm_fourier_apply, one_mul]

/-- The `k`-th Fourier coefficient as a continuous linear functional on `L¹`. -/
noncomputable def coeffLin (k : ℤ) : CircleL1 T →ₗ[ℂ] ℂ where
  toFun v := fourierCoeff (⇑v) k
  map_add' v w := by
    rw [fourierCoeff_congr_ae (Lp.coeFn_add v w),
      fourierCoeff.add (L1.integrable_coeFn v) (L1.integrable_coeFn w)]
    rfl
  map_smul' c v := by
    rw [fourierCoeff_congr_ae (Lp.coeFn_smul c v)]
    exact fourierCoeff.const_smul _ c k

noncomputable def coeffCLM (k : ℤ) : CircleL1 T →L[ℂ] ℂ :=
  (coeffLin k).mkContinuous 1 fun v => by
    rw [one_mul, L1.norm_eq_integral_norm]
    exact norm_coeff_le _ k

lemma coeffCLM_apply (k : ℤ) (v : CircleL1 T) : coeffCLM k v = fourierCoeff (⇑v) k := rfl

lemma coeff_fourierLp (j k : ℤ) :
    coeffCLM k (fourierLp 1 j : CircleL1 T) = if k = j then 1 else 0 := by
  rw [coeffCLM_apply, fourierCoeff_congr_ae (coeFn_fourierLp 1 j), fourierCoeff_fourier]
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma coeff_outside {F : Finset ℤ} {k : ℤ} (hk : k ∈ F) {v : CircleL1 T}
    (hv : v ∈ outside (T := T) F) : coeffCLM k v = 0 := by
  have hle : outside (T := T) F ≤ LinearMap.ker (coeffCLM (T := T) k : CircleL1 T →ₗ[ℂ] ℂ) := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hjk : k ≠ j := fun h => hj (h ▸ hk)
    simp [coeff_fourierLp, hjk]
  exact hle hv

lemma coeff_sumChars {F : Finset ℤ} {k : ℤ} (hk : k ∈ F) :
    coeffCLM k (sumChars (T := T) F) = 1 := by
  rw [sumChars, map_sum]
  simp [coeff_fourierLp, hk]

lemma norm_fourierLp (j : ℤ) : ‖(fourierLp 1 j : CircleL1 T)‖ = 1 := by
  have h : ∀ᵐ x ∂haarAddCircle, ‖(fourierLp 1 j : CircleL1 T) x‖ = (fun _ => (1 : ℝ)) x :=
    (coeFn_fourierLp 1 j).mono fun x hx => by rw [hx]; exact norm_fourier_apply j x
  rw [L1.norm_eq_integral_norm, integral_congr_ae h]
  simp

lemma one_le_dist {F : Finset ℤ} (hF : F.Nonempty) {v : CircleL1 T}
    (hv : v ∈ outside (T := T) F) : 1 ≤ dist (sumChars (T := T) F) v := by
  obtain ⟨k, hk⟩ := hF
  rw [dist_eq_norm]
  have h := (coeffCLM (T := T) k).le_opNorm (sumChars F - v)
  rw [map_sub, coeff_sumChars hk, coeff_outside hk hv, sub_zero, norm_one] at h
  have h1 : ‖coeffCLM (T := T) k‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg (sumChars (T := T) F - v)]

/-- Index set of the Fejér kernel. -/
abbrev Sq (N : ℕ) : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)

/-- The Fejér kernel `(1/(N+1)) |∑_{i ≤ N} e_i|^2` as a continuous function. -/
noncomputable def fej (N : ℕ) : C(AddCircle T, ℂ) :=
  ∑ ij ∈ Sq N, ((1 : ℂ) / (N + 1)) • fourier ((ij.1 : ℤ) - ij.2)

lemma fej_apply (N : ℕ) (x : AddCircle T) :
    fej N x = ((1 / (N + 1) * Complex.normSq (∑ i ∈ Finset.range (N + 1), fourier (i : ℤ) x) : ℝ) : ℂ) := by
  rw [fej, ContinuousMap.sum_apply, Complex.ofReal_mul, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, sub_eq_add_neg, fourier_add, ← fourier_neg]
  push_cast; ring

lemma integral_fourier (n : ℤ) :
    ∫ x, fourier n x ∂(haarAddCircle (T := T)) = if n = 0 then 1 else 0 := by
  have := congrFun (fourierCoeff_fourier (T := T) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at this
  rw [this]
  by_cases h : n = 0
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

lemma integral_fej (N : ℕ) : ∫ x, fej N x ∂(haarAddCircle (T := T)) = 1 := by
  have hint : ∀ ij ∈ Sq N, Integrable
      (fun x => ((1 : ℂ) / (N + 1)) • fourier ((ij.1 : ℤ) - ij.2) x) (haarAddCircle (T := T)) :=
    fun ij _ => (((map_continuous (fourier (T := T) ((ij.1 : ℤ) - ij.2))).integrable_of_hasCompactSupport
      (μ := haarAddCircle (T := T)) (HasCompactSupport.of_compactSpace _)).smul ((1 : ℂ) / (N + 1)) :)
  have e := integral_finsetSum (Sq N) hint
  have e2 : (fun x => fej (T := T) N x) =
      fun x => ∑ ij ∈ Sq N, ((1 : ℂ) / (N + 1)) • fourier ((ij.1 : ℤ) - ij.2) x := by
    ext x; simp [fej]
  rw [e2, e]
  simp only [smul_eq_mul, integral_const_mul, integral_fourier, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : ((Sq N).filter fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 = 0).card = N + 1 := by
    have : (Sq N).filter (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 = 0) =
        (Finset.range (N + 1)).map ⟨fun i => (i, i), fun a b h => by simpa using h⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, sub_eq_zero, Nat.cast_inj]
      constructor
      · rintro ⟨⟨hi, _⟩, h⟩; subst h; exact ⟨i, hi, rfl⟩
      · rintro ⟨a, ha, h⟩; cases h; exact ⟨⟨ha, ha⟩, rfl⟩
    rw [this, Finset.card_map, Finset.card_range]
  rw [this]; push_cast; field_simp

lemma norm_fej (N : ℕ) : ‖ContinuousMap.toLp (E := ℂ) 1 (haarAddCircle (T := T)) ℂ (fej N)‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have h : ∀ᵐ x ∂(haarAddCircle (T := T)),
      ‖(ContinuousMap.toLp (E := ℂ) 1 (haarAddCircle (T := T)) ℂ (fej N)) x‖ = (fej N x).re :=
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) haarAddCircle (fej N)).mono fun x hx => by
      rw [hx, fej_apply, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by
        have := Complex.normSq_nonneg (∑ i ∈ Finset.range (N + 1), fourier (i : ℤ) x)
        positivity)]
  have hi : Integrable (fun x => fej (T := T) N x) haarAddCircle :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := integral_re hi
  simp only [RCLike.re_to_complex] at e
  rw [integral_congr_ae h, e, integral_fej]
  simp

/-- number of pairs `(i, j) ∈ [0, N]^2` with `i - j = k` -/
abbrev cnt (N : ℕ) (k : ℤ) : ℕ := ((Sq N).filter fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 = k).card

lemma cnt_le (N : ℕ) (k : ℤ) : cnt N k ≤ N + 1 := by
  calc cnt N k ≤ (Finset.range (N + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun ij => ij.2)
        · intro ij hij
          simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, mem_setOf_eq] at hij
          simp only [Finset.coe_range, mem_Iio]; exact hij.1.2
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, mem_setOf_eq] at ha hb
          have : (a.1 : ℤ) = b.1 := by simp only at hab; rw [hab] at ha; omega
          exact Prod.ext (by exact_mod_cast this) hab
    _ = N + 1 := Finset.card_range _

lemma le_cnt (N : ℕ) (k : ℤ) : (N : ℤ) + 1 - |k| ≤ cnt N k := by
  have key : (N + 1 - k.natAbs : ℕ) ≤ cnt N k := by
    calc (N + 1 - k.natAbs : ℕ) = (Finset.range (N + 1 - k.natAbs)).card := (Finset.card_range _).symm
      _ ≤ cnt N k := by
        apply Finset.card_le_card_of_injOn
          (fun j => if 0 ≤ k then (j + k.natAbs, j) else (j, j + k.natAbs))
        · intro j hj
          simp only [Finset.coe_range, mem_Iio] at hj
          simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, mem_setOf_eq]
          split_ifs with h
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            have := Int.natAbs_of_nonneg h
            simp only [Nat.cast_add]; omega
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            have := Int.ofNat_natAbs_of_nonpos (by omega : k ≤ 0)
            simp only [Nat.cast_add]; omega
        · intro a _ b _ hab
          simp only at hab
          split_ifs at hab with h
          · exact (Prod.ext_iff.mp hab).2
          · exact (Prod.ext_iff.mp hab).1
  have : ((N + 1 - k.natAbs : ℕ) : ℤ) ≥ (N : ℤ) + 1 - |k| := by
    rw [Int.abs_eq_natAbs]; omega
  omega

/-- The distance is at most `1` (Fejér kernel). -/
lemma dist_le_one_add {F : Finset ℤ} (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ outside (T := T) F, dist (sumChars (T := T) F) v ≤ 1 + ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ k ∈ F, (|k| : ℝ)) / ε)
  set c : ℂ := (1 : ℂ) / (N + 1) with hc
  set e : ℤ → CircleL1 T := fun n => fourierLp 1 n with he
  set P : CircleL1 T := ContinuousMap.toLp (E := ℂ) 1 (haarAddCircle (T := T)) ℂ (fej N) with hP
  have hPs : P = ∑ ij ∈ Sq N, c • e ((ij.1 : ℤ) - ij.2) := by
    rw [hP, fej, map_sum]
    simp only [map_smul]
    rfl
  set Q : CircleL1 T := ∑ ij ∈ (Sq N).filter (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 ∉ F),
    c • e ((ij.1 : ℤ) - ij.2) with hQ
  have hQmem : Q ∈ outside (T := T) F := by
    apply Submodule.le_topologicalClosure
    apply Submodule.sum_mem
    intro ij hij
    rw [Finset.mem_filter] at hij
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hij.2, rfl⟩)
  have hR : ∑ ij ∈ (Sq N).filter (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 ∈ F),
      c • e ((ij.1 : ℤ) - ij.2) = ∑ k ∈ F, (c * cnt N k) • e k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2) (t := F)
      (fun ij hij => (Finset.mem_filter.mp hij).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.filter_filter]
    have : (Sq N).filter (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 ∈ F ∧ (ij.1 : ℤ) - ij.2 = k) =
        (Sq N).filter (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 = k) := by
      apply Finset.filter_congr
      intro ij _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hk, h⟩
    rw [this, Finset.sum_congr rfl (fun ij hij => by rw [(Finset.mem_filter.mp hij).2]),
      Finset.sum_const, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  have hPRQ : P = ∑ k ∈ F, (c * cnt N k) • e k + Q := by
    rw [hPs, ← Finset.sum_filter_add_sum_filter_not (Sq N)
      (fun ij : ℕ × ℕ => (ij.1 : ℤ) - ij.2 ∈ F), hR]
  refine ⟨-Q, Submodule.neg_mem _ hQmem, ?_⟩
  have hdiff : sumChars (T := T) F - -Q = P + ∑ k ∈ F, (1 - c * cnt N k) • e k := by
    rw [hPRQ, sumChars]
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    abel
  rw [dist_eq_norm, hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [hP, norm_fej]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ k ∈ F, ‖(1 - c * cnt N k) • e k‖ ≤ |(k : ℝ)| / (N + 1) := by
    intro k _
    rw [norm_smul, he, norm_fourierLp, mul_one]
    have h1 := cnt_le N k
    have h2 := le_cnt N k
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have : (1 : ℂ) - c * cnt N k = ((1 - (cnt N k : ℝ) / (N + 1) : ℝ) : ℂ) := by
      rw [hc]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · rw [one_sub_div hN1.ne', div_le_div_iff_of_pos_right hN1]
      have : ((((N : ℤ) + 1 - |k|) : ℤ) : ℝ) ≤ ((cnt N k : ℤ) : ℝ) := Int.cast_le.mpr h2
      push_cast at this ⊢
      linarith
    · rw [sub_nonneg, div_le_one hN1]; exact_mod_cast h1
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  push_cast
  nlinarith

instance nullSingleton : NullSingletonClass (haarAddCircle (T := T)) := by
  have : Nontrivial (AddCircle T) := ⟨⟨((T / 2 : ℝ) : AddCircle T), ((0 : ℝ) : AddCircle T), fun h => by
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := T) (a := 0)
      (x := T / 2) (y := 0) ⟨by linarith [hT.out], by linarith [hT.out]⟩
      ⟨le_rfl, by linarith [hT.out]⟩).mp h
    linarith [hT.out]⟩⟩
  infer_instance

/-- Two frequencies cannot both have coefficient `1` when `‖f‖₁ = 1`. -/
lemma two_freq (f : AddCircle T → ℂ) (hf : Integrable f haarAddCircle)
    (h1 : ∫ x, ‖f x‖ ∂haarAddCircle = 1) {k k' : ℤ} (hkk : k ≠ k')
    (hk : fourierCoeff f k = 1) (hk' : fourierCoeff f k' = 1) : False := by
  set m := k - k' with hmdef
  have hm : m ≠ 0 := sub_ne_zero.mpr hkk
  have hZ : haarAddCircle {x : AddCircle T | m • x = 0} = 0 := by
    apply Set.Finite.measure_zero
    refine (finite_torsion (p := T) (n := m.natAbs) (Int.natAbs_pos.mpr hm)).subset ?_
    intro x hx
    exact natAbs_nsmul_eq_zero.2 hx
  set g : AddCircle T → ℂ := fun x => fourier (-k) x + fourier (-k') x with hg
  have hg2 : ∀ x, ‖g x‖ ≤ 2 := fun x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_fourier_apply, norm_fourier_apply]; norm_num
  have hglt : ∀ x, m • x ≠ 0 → ‖g x‖ < 2 := fun x hx => by
    have he : g x = fourier (-k) x * (1 + fourier m x) := by
      rw [hg, mul_add, mul_one, ← fourier_add]
      congr 3; rw [hmdef]; ring
    rw [he, norm_mul, norm_fourier_apply, one_mul]
    set z := fourier m x with hz
    have hz1 : ‖z‖ = 1 := norm_fourier_apply m x
    have hzne : z ≠ 1 := by
      intro h
      apply hx
      rw [hz, fourier_apply] at h
      apply injective_toCircle hT.out.ne'
      rw [toCircle_zero]
      exact Circle.ext (by simpa using h)
    by_contra hcon
    push Not at hcon
    have h4 : 4 ≤ ‖1 + z‖ ^ 2 := by nlinarith [norm_nonneg (1 + z)]
    rw [← Complex.normSq_eq_norm_sq] at h4
    have hz2 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz1]; norm_num
    rw [Complex.normSq_apply] at h4 hz2
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h4
    have hre : z.re = 1 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact hzne (Complex.ext (by simpa using hre) (by simpa using him))
  have hgf : Integrable (fun x => g x * f x) haarAddCircle := by
    have := (hf.fourier_smul (-k)).add (hf.fourier_smul (-k'))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, smul_eq_mul, add_mul, Pi.add_apply]
  have hsum : ∫ x, g x * f x ∂haarAddCircle = 2 := by
    have := integral_add (hf.fourier_smul (-k)) (hf.fourier_smul (-k'))
    rw [show (2 : ℂ) = fourierCoeff f k + fourierCoeff f k' by rw [hk, hk']; norm_num]
    unfold fourierCoeff
    rw [← this]
    congr 1; ext x; simp only [hg, smul_eq_mul, add_mul]
  have hle : 2 ≤ ∫ x, ‖g x * f x‖ ∂haarAddCircle := by
    have := norm_integral_le_integral_norm (μ := haarAddCircle) (fun x => g x * f x)
    rw [hsum] at this; simpa using this
  set h : AddCircle T → ℝ := fun x => 2 * ‖f x‖ - ‖g x * f x‖ with hh
  have hhnn : ∀ x, 0 ≤ h x := fun x => by
    simp only [hh, norm_mul]
    nlinarith [hg2 x, norm_nonneg (f x)]
  have hhi : Integrable h haarAddCircle := (hf.norm.const_mul 2).sub hgf.norm
  have hint : ∫ x, h x ∂haarAddCircle = 0 := by
    apply le_antisymm
    · rw [hh, integral_sub (hf.norm.const_mul 2) hgf.norm, integral_const_mul, h1]; linarith
    · exact integral_nonneg hhnn
  have hae := (integral_eq_zero_iff_of_nonneg hhnn hhi).mp hint
  have hZae : ∀ᵐ x ∂(haarAddCircle (T := T)), m • x ≠ 0 :=
    (measure_eq_zero_iff_ae_notMem.mp hZ).mono fun x hx => hx
  have hf0 : (fun x => ‖f x‖) =ᵐ[haarAddCircle] 0 := by
    filter_upwards [hae, hZae] with x hx hxm
    have := hglt x hxm
    simp only [hh, Pi.zero_apply, norm_mul] at hx ⊢
    have : (2 - ‖g x‖) * ‖f x‖ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact h'
  rw [integral_congr_ae hf0] at h1
  simp at h1

theorem part1 (F : Set ℤ) : (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton := by
  constructor
  · rintro ⟨f, hf, h1, hF⟩ k hk k' hk'
    by_contra hne
    exact two_freq f hf h1 hne (hF k hk) (hF k' hk')
  · intro hs
    rcases hs.eq_empty_or_singleton with h | ⟨k, rfl⟩
    · refine ⟨fun _ => 1, integrable_const _, by simp, by simp [h]⟩
    · refine ⟨fourier k, (map_continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), by simp_rw [norm_fourier_apply]; simp, ?_⟩
      intro j hj
      rw [mem_singleton_iff] at hj
      subst hj
      simp [fourierCoeff_fourier]

theorem main_proof : ∀ (T : ℝ) [Fact (0 < T)],
    (∀ F : Set ℤ, (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton) ∧
    (Metric.infDist (sumChars (T := T) ∅) (outside (T := T) ∅) = 0) ∧
    (∀ F : Finset ℤ, F.Nonempty → Metric.infDist (sumChars (T := T) F) (outside (T := T) F) = 1) ∧
    (∀ F : Finset ℤ, (∃ v ∈ outside (T := T) F, dist (sumChars F) v = 1) ↔
      (F : Set ℤ).Subsingleton) := by
  intro T _
  refine ⟨part1, ?_, ?_, ?_⟩
  · apply Metric.infDist_zero_of_mem
    simp only [sumChars, Finset.sum_empty]
    exact Submodule.zero_mem _
  · intro F hF
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨v, hv, hd⟩ := dist_le_one_add (T := T) (F := F) ε hε
      exact (Metric.infDist_le_dist_of_mem hv).trans hd
    · exact (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun v hv => one_le_dist hF hv
  · intro F
    constructor
    · rintro ⟨v, hv, hd⟩
      refine (part1 (T := T) (F : Set ℤ)).mp ⟨⇑(sumChars (T := T) F - v), L1.integrable_coeFn _, ?_, ?_⟩
      · rw [← L1.norm_eq_integral_norm, ← dist_eq_norm, hd]
      · intro k hk
        have := congrArg id (coeffCLM_apply (T := T) k (sumChars F - v))
        rw [← coeffCLM_apply, map_sub, coeff_sumChars hk, coeff_outside hk hv, sub_zero]
    · intro hs
      rcases hs.eq_empty_or_singleton with h | ⟨k, hk⟩
      · have h' : F = ∅ := Finset.coe_eq_empty.mp h
        subst h'
        refine ⟨fourierLp 1 0, Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨0, by simp, rfl⟩), ?_⟩
        simp [sumChars, norm_fourierLp]
      · have h' : F = {k} := by exact_mod_cast hk
        subst h'
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        simp [sumChars, norm_fourierLp]

end OMA.P_mo_56032

theorem OMA.solution : type_of% @OMA.S_mo_56032.main := OMA.P_mo_56032.main_proof
