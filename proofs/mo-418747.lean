import OMAStatements.S_mo_418747

/-!
For each `a`, let `R z = [z,a,a]`. The Cayley transform of a purely imaginary
multiple of `R` and its inverse are contractions. Their Cesàro averages and
the cubic norm identity give `a ∈ closure (range R)`. Associativity then
reduces the middle-slot ideal condition to the two outer-slot conditions.
-/

open OMA.S_mo_418747
open Filter
open scoped Topology

namespace OMA

section

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
variable {br : M → M → M → M}

private abbrev End (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M] := M →L[ℂ] M

private noncomputable def rightMul (h : IsCStarTernary br) (a : M) : End M :=
  LinearMap.mkContinuous
    { toFun := fun x => br x a a
      map_add' := fun x y => h.add_left x y a a
      map_smul' := fun c x => h.smul_left c x a a }
    (‖a‖ * ‖a‖) (fun x => by
      change ‖br x a a‖ ≤ ‖a‖ * ‖a‖ * ‖x‖
      rw [mul_comm, ← mul_assoc]
      exact h.norm_le x a a)

/-- A right multiplier commutes with the last slot and has an adjoint in the first two slots. -/
private structure RightAdjoint (br : M → M → M → M) (S T : End M) : Prop where
  map_right : ∀ x y z, S (br x y z) = br x y (S z)
  transfer : ∀ x y z, br x (S y) z = br (T x) y z

private lemma rightMul_adjoint (h : IsCStarTernary br) (a : M) :
    RightAdjoint br (rightMul h a) (rightMul h a) :=
  ⟨fun x y z => h.assoc x y z a a, fun x y z => (h.assoc' x a a y z).symm⟩

private lemma RightAdjoint.one (br : M → M → M → M) :
    RightAdjoint br (1 : End M) 1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma RightAdjoint.add (h : IsCStarTernary br)
    {S T U V : End M} (hST : RightAdjoint br S T) (hUV : RightAdjoint br U V) :
    RightAdjoint br (S + U) (T + V) := by
  constructor <;> intro x y z
  · simp only [add_apply, h.add_right, hST.map_right, hUV.map_right]
  · simp only [add_apply, h.add_mid, h.add_left, hST.transfer, hUV.transfer]

private lemma RightAdjoint.smul (h : IsCStarTernary br)
    {S T : End M} (hST : RightAdjoint br S T) (c : ℂ) :
    RightAdjoint br (c • S) ((starRingEnd ℂ c) • T) := by
  constructor <;> intro x y z
  · simp only [smul_apply, h.smul_right, hST.map_right]
  · simp only [smul_apply, h.smul_mid, h.smul_left, hST.transfer]

private lemma RightAdjoint.mul {S T U V : End M}
    (hST : RightAdjoint br S T) (hUV : RightAdjoint br U V) :
    RightAdjoint br (S * U) (V * T) := by
  constructor <;> intro x y z
  · simp only [mul_apply_eq_comp, hST.map_right, hUV.map_right]
  · simp only [mul_apply_eq_comp, hST.transfer, hUV.transfer]

private lemma RightAdjoint.inv {S T : (End M)ˣ}
    (hST : RightAdjoint br (S : End M) (T : End M)) :
    RightAdjoint br (↑S⁻¹ : End M) (↑T⁻¹ : End M) := by
  constructor <;> intro x y z
  · have he := congrArg (fun w => (↑S⁻¹ : End M) w)
      (hST.map_right x y ((↑S⁻¹ : End M) z))
    simpa only [← mul_apply_eq_comp, Units.inv_mul, Units.mul_inv, one_apply_eq_self]
      using he.symm
  · have he := hST.transfer ((↑T⁻¹ : End M) x) ((↑S⁻¹ : End M) y) z
    simpa only [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] using he.symm

private lemma RightAdjoint.cube_apply {S T : End M} (hST : RightAdjoint br S T) (x : M) :
    br (S x) (S x) (S x) = S (br ((T * S) x) x x) := by
  rw [hST.map_right, mul_apply_eq_comp, hST.transfer]

private lemma RightAdjoint.norm_le_one (h : IsCStarTernary br) {S T : End M}
    (hST : RightAdjoint br S T) (hTS : T * S = 1) : ‖S‖ ≤ 1 := by
  let r := ‖S‖ ^ ((3 : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have hr_cube : r ^ 3 = ‖S‖ := by
    simpa [r] using Real.rpow_inv_natCast_pow (norm_nonneg S) (n := 3) (by decide)
  have hnorm : ‖S‖ ≤ r := S.opNorm_le_bound hr fun x => by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))
      (by decide : 3 ≠ 0)).mp
    rw [← h.norm_cube, hST.cube_apply, hTS, one_apply_eq_self, mul_pow, hr_cube]
    simpa only [h.norm_cube] using S.le_opNorm (br x x x)
  have hcube : ‖S‖ ^ 3 ≤ ‖S‖ := (pow_le_pow_left₀ (norm_nonneg _) hnorm 3).trans_eq hr_cube
  by_contra! hgt
  have hpos : 0 < ‖S‖ := zero_lt_one.trans hgt
  nlinarith [mul_pos (sub_pos.mpr hgt) (mul_pos hpos (by positivity : 0 < ‖S‖ + 1))]

private lemma middle_continuous (h : IsCStarTernary br) (x y : M) :
    Continuous (fun a => br x a y) := by
  let f : M →ₛₗ[starRingEnd ℂ] M :=
    { toFun := fun a => br x a y
      map_add' := fun a b => h.add_mid x a b y
      map_smul' := fun c a => h.smul_mid c x a y }
  exact (f.mkContinuous (‖x‖ * ‖y‖) (fun a => by
    change ‖br x a y‖ ≤ ‖x‖ * ‖y‖ * ‖a‖
    rw [mul_right_comm]
    exact h.norm_le x a y)).continuous

private noncomputable def cesaro (U : End M) (n : ℕ) : End M :=
  ((↑(n + 1) : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), U ^ k

private lemma norm_end_one_le : ‖(1 : End M)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

private lemma norm_end_pow_le_one {U : End M} (hU : ‖U‖ ≤ 1) (k : ℕ) :
    ‖U ^ k‖ ≤ 1 := by
  cases k with
  | zero => simpa only [pow_zero] using (norm_end_one_le (M := M))
  | succ k =>
    exact (norm_pow_le' U (Nat.succ_pos k)).trans
      (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg U) hU (k + 1))

/- The Cesàro norm and telescoping estimates generalize those of @zzzfu411
in Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2.lean. -/
private lemma norm_cesaro_le_one {U : End M} (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖cesaro U n‖ ≤ 1 := by
  rw [cesaro, norm_smul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range (n + 1), U ^ k‖ ≤ (↑(n + 1) : ℝ) := by
    calc
      ‖∑ k ∈ Finset.range (n + 1), U ^ k‖ ≤ ∑ k ∈ Finset.range (n + 1), ‖U ^ k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => norm_end_pow_le_one hU k
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

private lemma norm_sub_mul_cesaro_le {U : End M} (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖(1 - U) * cesaro U n‖ ≤ (↑(n + 1) : ℝ)⁻¹ * 2 := by
  rw [cesaro, mul_smul_comm, mul_neg_geom_sum, norm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans
      (by linarith [norm_end_one_le (M := M), norm_end_pow_le_one hU (n + 1)]))
    (by positivity)

private lemma RightAdjoint.cesaro_pair (h : IsCStarTernary br) {U V : End M}
    (hUV : RightAdjoint br U V) (n : ℕ) : RightAdjoint br (cesaro U n) (cesaro V n) := by
  have hpow (k : ℕ) : RightAdjoint br (U ^ k) (V ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using RightAdjoint.one br
    | succ k ih =>
      rw [pow_succ U, pow_succ' V]
      exact ih.mul hUV
  have hsum (s : Finset ℕ) :
      RightAdjoint br (∑ k ∈ s, U ^ k) (∑ k ∈ s, V ^ k) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, map_zero, zero_smul] using
        (RightAdjoint.one br).smul h 0
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (hpow k).add h ih
  simpa only [cesaro, map_inv₀, map_natCast] using
    (hsum (Finset.range (n + 1))).smul h ((↑(n + 1) : ℂ)⁻¹)

private lemma mem_closure_rightMul_range [CompleteSpace M] (h : IsCStarTernary br) (a : M) :
    a ∈ closure (Set.range (rightMul h a)) := by
  let R := rightMul h a
  have hR : RightAdjoint br R R := rightMul_adjoint h a
  let c : ℂ := Complex.I / ((‖R‖ + 1 : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    apply div_ne_zero Complex.I_ne_zero
    exact_mod_cast (by positivity : 0 < ‖R‖ + 1).ne'
  have hconj : (starRingEnd ℂ) c = -c := by simp [c, neg_div]
  let q := c • R
  have hq : ‖q‖ < 1 := by
    change ‖c • R‖ < 1
    rw [norm_smul, show ‖c‖ = 1 / (‖R‖ + 1) by
      dsimp only [c]
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      one_div, inv_mul_eq_div]
    exact (div_lt_one (by positivity)).2 (lt_add_one _)
  obtain ⟨s, hs⟩ := isUnit_one_sub_of_norm_lt_one hq
  obtain ⟨t, ht⟩ : IsUnit ((1 : End M) + q) := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x := -q) (by rwa [norm_neg]))
  have hts_pair : RightAdjoint br (t : End M) (s : End M) := by
    simpa only [hs, ht, q, hconj, sub_eq_add_neg, neg_smul] using
      (RightAdjoint.one br).add h (hR.smul h c)
  have hst_pair : RightAdjoint br (s : End M) (t : End M) := by
    simpa only [hs, ht, q, map_neg, hconj, neg_neg, sub_eq_add_neg, neg_smul] using
      (RightAdjoint.one br).add h (hR.smul h (-c))
  have hst : Commute (s : End M) (t : End M) := by
    rw [hs, ht]
    exact (Commute.one_right _).add_right
      ((Commute.one_right q).sub_right (Commute.refl q)).symm
  let U : End M := (t : End M) * ↑s⁻¹
  let V : End M := ↑t⁻¹ * (s : End M)
  have hUV : RightAdjoint br U V := hts_pair.mul hst_pair.inv
  have hVU : RightAdjoint br V U := hts_pair.inv.mul hst_pair
  have hV_eq : V = (↑((t * s⁻¹)⁻¹) : End M) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact hst.units_inv_right.eq.symm
  have hU_norm : ‖U‖ ≤ 1 := by
    refine hUV.norm_le_one h ?_
    rw [hV_eq]
    exact Units.inv_mul (t * s⁻¹)
  have hV_norm : ‖V‖ ≤ 1 := by
    refine hVU.norm_le_one h ?_
    rw [hV_eq]
    exact Units.mul_inv (t * s⁻¹)
  have hRq : Commute R q := (Commute.refl R).smul_right c
  have hRs : Commute R (s : End M) := by rw [hs]; exact (Commute.one_right _).sub_right hRq
  have hRt : Commute R (t : End M) := by rw [ht]; exact (Commute.one_right _).add_right hRq
  have hRV : Commute R V := hRt.units_inv_right.mul_right hRs
  let d := -(c + c)
  have hd : d ≠ 0 := neg_ne_zero.mpr (by rw [← two_mul]; exact mul_ne_zero (by norm_num) hc)
  have hdiff : 1 - U = d • (R * (↑s⁻¹ : End M)) := by
    have hsub : (s : End M) - (t : End M) = d • R := by
      rw [hs, ht]
      change 1 - c • R - (1 + c • R) = (-(c + c)) • R
      rw [neg_smul, add_smul]
      abel
    calc
      1 - U = ((s : End M) - (t : End M)) * ↑s⁻¹ := by
        rw [sub_mul, Units.mul_inv]
      _ = _ := by rw [hsub, smul_mul_assoc]
  have hdiff_left : (s : End M) * (1 - U) = d • R := by
    rw [hdiff, mul_smul_comm, ← mul_assoc, hRs.eq.symm, mul_assoc, Units.mul_inv, mul_one]
  have hnat : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hinv : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hnat
  have hlim : Tendsto (fun n => (1 - U) * cesaro U n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (norm_sub_mul_cesaro_le hU_norm)
        (by simpa only [zero_mul] using hinv.mul_const 2))
  have hlim_R : Tendsto (fun n => R * cesaro U n) atTop (𝓝 0) := by
    have heq (n : ℕ) : R * cesaro U n =
        d⁻¹ • ((s : End M) * ((1 - U) * cesaro U n)) := by
      rw [← mul_assoc, hdiff_left, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hd, one_smul]
    simp_rw [heq]
    simpa only [mul_zero, smul_zero] using
      ((tendsto_const_nhds (x := (s : End M))).mul hlim).const_smul d⁻¹
  have hbound (n : ℕ) : ‖cesaro U n a‖ ^ 3 ≤ ‖R * cesaro U n‖ * ‖a‖ := by
    let P := cesaro U n
    let Q := cesaro V n
    have hPQ : RightAdjoint br P Q := hUV.cesaro_pair h n
    have hRQ : Commute R Q :=
      (Commute.sum_right _ _ _ (fun k _ => hRV.pow_right k)).smul_right _
    have hcontract {A : End M} (hA : ‖A‖ ≤ 1) (v : M) : ‖A v‖ ≤ ‖v‖ :=
      (A.le_opNorm v).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    change ‖P a‖ ^ 3 ≤ ‖R * P‖ * ‖a‖
    rw [← h.norm_cube, hPQ.cube_apply]
    change ‖P (R ((Q * P) a))‖ ≤ _
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp R Q, hRQ.eq, mul_apply_eq_comp,
      ← mul_apply_eq_comp R P]
    exact ((hcontract (norm_cesaro_le_one hU_norm n) _).trans
      (hcontract (norm_cesaro_le_one hV_norm n) _)).trans ((R * P).le_opNorm a)
  have hcube : Tendsto (fun n => ‖cesaro U n a‖ ^ 3) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) hbound
      (by simpa only [norm_zero, zero_mul] using hlim_R.norm.mul_const ‖a‖)
  have hzero : Tendsto (fun n => cesaro U n a) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(tendsto_order.1 hcube).2 (ε ^ 3) (pow_pos hε 3)] with n hn
    rw [dist_zero_right]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 3 ≠ 0)).mp hn
  let J := LinearMap.range R.toLinearMap
  have hstep (w : M) : w - U w ∈ J := by
    change (1 - U : End M) w ∈ J
    rw [hdiff, smul_apply]
    exact J.smul_mem d (LinearMap.mem_range.2 ⟨(↑s⁻¹ : End M) w, rfl⟩)
  have hpow (k : ℕ) : a - (U ^ k) a ∈ J := by
    induction k with
    | zero => simpa only [pow_zero, one_apply_eq_self, sub_self] using J.zero_mem
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (sub_add_sub_cancel a ((U ^ k) a) (U ((U ^ k) a))) ▸
        J.add_mem ih (hstep ((U ^ k) a))
  have hmem (n : ℕ) : a - cesaro U n a ∈ Set.range R := by
    have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have heq : ((↑(n + 1) : ℂ)⁻¹) • (∑ k ∈ Finset.range (n + 1), (a - (U ^ k) a)) =
        a - cesaro U n a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul,
        cesaro, smul_apply, sum_apply]
    exact LinearMap.mem_range.1 (heq ▸ J.smul_mem _ (J.sum_mem fun k _ => hpow k))
  exact mem_closure_of_tendsto
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hzero) (Eventually.of_forall hmem)

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_418747.main := by
  intro M _ _ _ br hbr I hI hIdeal a ha x y
  have hclosed := hI.preimage (middle_continuous hbr x y)
  apply closure_minimal (s := Set.range (rightMul hbr a)) _ hclosed
    (mem_closure_rightMul_range hbr a)
  rintro _ ⟨z, rfl⟩
  change br x (br z a a) y ∈ I
  rw [← hbr.assoc' x a a z y]
  exact (hIdeal _ (hIdeal a ha x a).2 z y).1
