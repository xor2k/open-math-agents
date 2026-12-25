import OMAStatements.S_mo_383557

open NumberField Filter Asymptotics OMA.S_mo_383557

namespace OMAaux383557

lemma card_divisors_le (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  have hsub : n.divisors ⊆
      Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (fun d => n / d) := by
    intro d hd
    obtain ⟨⟨e, he⟩, hn⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn he)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn he)
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h1 : d ≤ n.sqrt
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hd0, h1⟩)
    · right
      refine ⟨e, Finset.mem_Icc.mpr ⟨he0, ?_⟩, ?_⟩
      · by_contra h2
        have h3 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
        have h4 : (n.sqrt + 1) * (n.sqrt + 1) ≤ d * e :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · rw [he, Nat.mul_div_cancel _ he0]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.Icc 1 n.sqrt).card = n.sqrt := by simp
  have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := fun d => n / d)
  omega

lemma le_of_totient (n N : ℕ) (hN : n.totient ≤ N) : n < (2 * N + 1) * (2 * N + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · positivity
  have h1 : n ≤ n.divisors.card * n.totient := by
    conv_lhs => rw [← Nat.sum_totient n]
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun d hd => ?_
    exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  have h2 : n ≤ 2 * n.sqrt * N :=
    h1.trans (Nat.mul_le_mul (card_divisors_le n) hN)
  have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have h4 : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have h5 : n.sqrt ≤ 2 * N := by
    have : n.sqrt * n.sqrt ≤ n.sqrt * (2 * N) := by
      calc _ ≤ n := h3
        _ ≤ _ := h2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this h4
  have h6 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  exact lt_of_lt_of_le h6 (Nat.mul_le_mul (by omega) (by omega))

section field
variable (K : Type) [Field K] [NumberField K]

lemma torsion_lt : Units.torsionOrder K <
    (2 * Module.finrank ℚ K + 1) * (2 * Module.finrank ℚ K + 1) := by
  apply le_of_totient
  obtain ⟨μ, hμ⟩ : ∃ μ : Units.torsion K, orderOf μ = Units.torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hirr : Irreducible (Polynomial.cyclotomic
      (Nat.lcm (Units.torsionOrder K) (Units.torsionOrder K)) ℚ) := by
    rw [Nat.lcm_self]
    exact Polynomial.cyclotomic.irreducible_rat (Units.torsionOrder_pos K)
  have := hμ.lcm_totient_le_finrank hμ hirr
  rwa [Nat.lcm_self] at this

lemma one_le_absDisc : 1 ≤ absDisc K := by
  unfold absDisc
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

lemma one_le_N : (1 : ℝ) ≤ Module.finrank ℚ K := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

/-- the class number formula in logarithmic form with an explicit error -/
lemma log_residue : |Real.log (dedekindZeta_residue K) -
    (Real.log (classNumber K * Units.regulator K) - (1 / 2 : ℝ) * Real.log (absDisc K))| ≤
      20 * (Module.finrank ℚ K : ℝ) := by
  have hR := Units.regulator_pos K
  have hh : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  have hw : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have hd : 0 < absDisc K := lt_of_lt_of_le one_pos (one_le_absDisc K)
  have hN := one_le_N K
  have hpi := Real.pi_pos
  have e : Real.log (dedekindZeta_residue K) =
      InfinitePlace.nrRealPlaces K * Real.log 2 +
      InfinitePlace.nrComplexPlaces K * Real.log (2 * Real.pi) +
      Real.log (classNumber K * Units.regulator K) -
      (Real.log (Units.torsionOrder K) + (1 / 2 : ℝ) * Real.log (absDisc K)) := by
    have hs : dedekindZeta_residue K =
        (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          (classNumber K * Units.regulator K)) /
        (Units.torsionOrder K * Real.sqrt (absDisc K)) := by
      rw [dedekindZeta_residue_def, absDisc, Int.cast_abs]
      ring
    rw [hs, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul hw.ne' (by positivity), Real.log_sqrt hd.le]
    ring
  have hplaces := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hpl : (InfinitePlace.nrRealPlaces K : ℝ) + 2 * InfinitePlace.nrComplexPlaces K =
      Module.finrank ℚ K := by exact_mod_cast hplaces
  have hr1 : (0 : ℝ) ≤ InfinitePlace.nrRealPlaces K := Nat.cast_nonneg _
  have hr2 : (0 : ℝ) ≤ InfinitePlace.nrComplexPlaces K := Nat.cast_nonneg _
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have lp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have lp' : Real.log (2 * Real.pi) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)
    linarith [Real.pi_le_four]
  have lw : 0 ≤ Real.log (Units.torsionOrder K) :=
    Real.log_nonneg (by exact_mod_cast Units.torsionOrder_pos K)
  have lw' : Real.log (Units.torsionOrder K) ≤ 4 * Module.finrank ℚ K := by
    have h1 : (Units.torsionOrder K : ℝ) ≤
        (2 * (Module.finrank ℚ K : ℝ) + 1) * (2 * (Module.finrank ℚ K : ℝ) + 1) := by
      exact_mod_cast (torsion_lt K).le
    have h2 := Real.log_le_log hw h1
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 2 * (Module.finrank ℚ K : ℝ) + 1 by positivity)
    linarith
  have a1 : (InfinitePlace.nrRealPlaces K : ℝ) * Real.log 2 ≤ InfinitePlace.nrRealPlaces K :=
    mul_le_of_le_one_right hr1 l2'
  have a2 : (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) ≤
      InfinitePlace.nrComplexPlaces K * 7 := mul_le_mul_of_nonneg_left lp' hr2
  have a3 := mul_nonneg hr1 l2
  have a4 := mul_nonneg hr2 lp
  rw [e, abs_le]
  constructor <;> linarith

lemma residueBound_iff (eps c : ℝ) (hc : 0 < c) : ResidueBound K eps c ↔
    |Real.log (dedekindZeta_residue K)| ≤ eps * Real.log (absDisc K) - Real.log c := by
  have hk := dedekindZeta_residue_pos K
  have hd : 0 < absDisc K := lt_of_lt_of_le one_pos (one_le_absDisc K)
  have h1 : Real.log (c * absDisc K ^ (-eps)) = Real.log c - eps * Real.log (absDisc K) := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow hd]; ring
  have h2 : Real.log (c⁻¹ * absDisc K ^ eps) = eps * Real.log (absDisc K) - Real.log c := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_inv]; ring
  unfold ResidueBound
  rw [← Real.log_le_log_iff (by positivity) hk, ← Real.log_le_log_iff hk (by positivity), h1, h2,
    abs_le]
  constructor
  · rintro ⟨h, h'⟩; constructor <;> linarith
  · rintro ⟨h, h'⟩; constructor <;> linarith

lemma bound_mono (eps c c' : ℝ) (hc' : 0 < c') (h : c' ≤ c) (hb : ResidueBound K eps c) :
    ResidueBound K eps c' := by
  have hc := lt_of_lt_of_le hc' h
  rw [residueBound_iff K eps c hc] at hb
  rw [residueBound_iff K eps c' hc']
  have := Real.log_le_log hc' h
  linarith

lemma bound_exists (eps : ℝ) : ∃ c : ℝ, 0 < c ∧ ResidueBound K eps c := by
  refine ⟨Real.exp (eps * Real.log (absDisc K) - |Real.log (dedekindZeta_residue K)|),
    Real.exp_pos _, ?_⟩
  rw [residueBound_iff K eps _ (Real.exp_pos _), Real.log_exp]
  linarith

end field

lemma absorb (ι : Type) (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (S : Finset ι)
    (eps : ℝ) (h : ∃ c : ℝ, 0 < c ∧ ∀ i, i ∉ S → ResidueBound (K i) eps c) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ResidueBound (K i) eps c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, fun i => h i (Finset.notMem_empty i)⟩
  | insert a S _ ih =>
    apply ih
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨c', hc', h'⟩ := bound_exists (K a) eps
    refine ⟨min c c', lt_min hc hc', fun i hi => ?_⟩
    by_cases hia : i = a
    · subst hia
      exact bound_mono _ _ _ _ (lt_min hc hc') (min_le_right _ _) h'
    · refine bound_mono _ _ _ _ (lt_min hc hc') (min_le_left _ _) (h i ?_)
      rw [Finset.mem_insert, not_or]
      exact ⟨hia, hi⟩

section seq
variable (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, NumberField (K n)]
  (hN : (fun n => (Module.finrank ℚ (K n) : ℝ)) =o[atTop] (fun n => Real.log (absDisc (K n))))
include hN

lemma logd_nonneg (n : ℕ) : 0 ≤ Real.log (absDisc (K n)) :=
  Real.log_nonneg (one_le_absDisc (K n))

lemma logd_large (T : ℝ) : ∀ᶠ n in atTop, T ≤ Real.log (absDisc (K n)) := by
  have hT : 0 < (|T| + 1)⁻¹ := by positivity
  filter_upwards [(isLittleO_iff.mp hN) hT] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (logd_nonneg K hN n)] at hn
  have h1 := (one_le_N (K n)).trans hn
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  linarith [le_abs_self T]

lemma equiv_iff : IsEquivalent atTop
      (fun n => Real.log (classNumber (K n) * Units.regulator (K n)))
      (fun n => (1 / 2 : ℝ) * Real.log (absDisc (K n))) ↔
    (fun n => Real.log (dedekindZeta_residue (K n))) =o[atTop]
      (fun n => Real.log (absDisc (K n))) := by
  have herr : (fun n => Real.log (dedekindZeta_residue (K n)) -
      (Real.log (classNumber (K n) * Units.regulator (K n)) -
        (1 / 2 : ℝ) * Real.log (absDisc (K n)))) =o[atTop]
      (fun n => Real.log (absDisc (K n))) := by
    refine IsBigO.trans_isLittleO ?_ hN
    refine IsBigO.of_bound 20 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact log_residue (K n)
  unfold IsEquivalent
  rw [isLittleO_const_mul_right_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  constructor
  · intro h
    refine (herr.add h).congr_left fun n => ?_
    simp only [Pi.sub_apply]
    ring
  · intro h
    refine (h.sub herr).congr_left fun n => ?_
    simp only [Pi.sub_apply]
    ring

lemma small_to_bound
    (h : (fun n => Real.log (dedekindZeta_residue (K n))) =o[atTop]
      (fun n => Real.log (absDisc (K n)))) (eps : ℝ) (he : 0 < eps) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, ResidueBound (K n) eps c := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp ((isLittleO_iff.mp h) he)
  refine absorb ℕ K (Finset.range n0) eps ⟨1, one_pos, fun n hn => ?_⟩
  rw [residueBound_iff _ _ _ one_pos, Real.log_one, sub_zero]
  have := hn0 n (by simpa using hn)
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (logd_nonneg K hN n)] at this

lemma bound_to_small
    (h : ∀ eps : ℝ, 0 < eps → ∃ (m : ℕ) (k0 : Fin m → Type) (_ : ∀ j, Field (k0 j))
      (_ : ∀ j, NumberField (k0 j)) (c : ℝ), 0 < c ∧
        ∀ n, (∀ j, IsEmpty (K n ≃+* k0 j)) → ResidueBound (K n) eps c) :
    (fun n => Real.log (dedekindZeta_residue (K n))) =o[atTop]
      (fun n => Real.log (absDisc (K n))) := by
  rw [isLittleO_iff]
  intro eps he
  obtain ⟨m, k0, _, _, c, hc, hb⟩ := h (eps / 2) (by positivity)
  have hex : ∀ᶠ n in atTop, ∀ j, IsEmpty (K n ≃+* k0 j) := by
    rw [eventually_all]
    intro j
    filter_upwards [logd_large K hN (Real.log (absDisc (k0 j)) + 1)] with n hn
    refine ⟨fun f => ?_⟩
    have : absDisc (K n) = absDisc (k0 j) := by
      unfold absDisc
      rw [discr_eq_discr_of_ringEquiv (K n) f]
    rw [this] at hn
    linarith
  filter_upwards [hex, logd_large K hN (2 * |Real.log c| / eps)] with n h1 h2
  have h3 := (residueBound_iff _ _ _ hc).mp (hb n h1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (logd_nonneg K hN n)]
  rw [div_le_iff₀ he] at h2
  have := neg_abs_le (Real.log c)
  linarith

end seq

end OMAaux383557

open OMAaux383557 in
theorem OMA.solution : type_of% @OMA.S_mo_383557.main := by
  refine ⟨fun ι K _ _ S eps h => absorb ι K S eps h, fun K _ _ hN => ?_⟩
  tfae_have 1 → 2 := fun h => small_to_bound K hN ((equiv_iff K hN).mp h)
  tfae_have 2 → 3 := fun h eps he => by
    obtain ⟨c, hc, hb⟩ := h eps he
    exact ⟨0, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance, c, hc,
      fun n _ => hb n⟩
  tfae_have 3 → 1 := fun h => (equiv_iff K hN).mpr (bound_to_small K hN h)
  tfae_finish
