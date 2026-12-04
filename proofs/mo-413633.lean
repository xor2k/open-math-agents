import OMAStatements.S_mo_413633

open OMA.S_mo_413633
open Matrix Filter Topology
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace OMA413633

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def d (v : Fin n → ℝ) : Mat n :=
  diagonal fun i => Real.sqrt (v i)

noncomputable def root (A : Mat n) (v : Fin n → ℝ) : Mat n :=
  CFC.sqrt (d v * A * d v)

lemma dH (v : Fin n → ℝ) : (d v)ᴴ = d v := by
  simp [d, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

lemma input_pd {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) :
    (d v * A * d v).PosDef := by
  have hd : (d v).PosDef := posDef_diagonal_iff.mpr fun i => Real.sqrt_pos.2 (hv i)
  simpa only [dH] using hA.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hd.isUnit)

lemma root_sq {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) :
    root A v * root A v = d v * A * d v :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr (input_pd hA hv).posSemidef)

lemma root_pd {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) :
    (root A v).PosDef := by
  apply (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (d v * A * d v))).posDef_iff_isUnit.mpr
  have hu : IsUnit (root A v * root A v) := by
    rw [root_sq hA hv]
    exact (input_pd hA hv).isUnit
  exact isUnit_of_mul_isUnit_left hu

lemma phi_pos {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) :
    IsPos (phi A v) :=
  fun _i => (root_pd hA hv).diag_pos

lemma continuousOn_phi {A : Mat n} (hA : A.PosDef) :
    ContinuousOn (phi A) {v | IsPos v} := by
  have hd : Continuous (d : (Fin n → ℝ) → Mat n) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · subst j
      simpa [d, Function.comp_def] using Real.continuous_sqrt.comp (continuous_apply i)
    · simpa [d, diagonal_apply_ne _ h] using
        (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ))
  have hf : Continuous (fun v => d v * A * d v) := (hd.mul continuous_const).mul hd
  have hr : ContinuousOn (root A) {v | IsPos v} :=
    CFC.continuousOn_sqrt.comp hf.continuousOn fun v hv =>
      nonneg_iff_posSemidef.mpr (input_pd hA hv).posSemidef
  intro v hv
  apply tendsto_pi_nhds.mpr
  intro i
  exact ((continuous_apply i).comp (continuous_apply i)).continuousAt.tendsto.comp (hr v hv)

lemma diag_sq_le {S : Mat n} (hS : S.IsHermitian) (i : Fin n) :
    S i i ^ 2 ≤ (S * S) i i := by
  rw [pow_two, Matrix.mul_apply]
  have hsym (j : Fin n) : S j i = S i j := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      congrArg (fun M : Mat n => M i j) hS.eq
  simp only [hsym]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (S i j)) (Finset.mem_univ i)

lemma upper_phi {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) (i : Fin n) :
    phi A v i ≤ Real.sqrt (A i i * v i) := by
  apply (Real.le_sqrt (phi_pos hA hv i).le (mul_nonneg hA.diag_pos.le (hv i).le)).mpr
  change root A v i i ^ 2 ≤ _
  calc
    _ ≤ _ := diag_sq_le (root_pd hA hv).isHermitian i
    _ = _ := by
      rw [root_sq hA hv]
      unfold d
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_comm (Real.sqrt (v i)) (A i i), mul_assoc, Real.mul_self_sqrt (hv i).le]

lemma diag_inv_bound {S : Mat n} (hS : S.PosDef) (i : Fin n) :
    1 ≤ S i i * S⁻¹ i i := by
  let t : ℝ := (S⁻¹ i i)⁻¹
  have hp : 0 < S⁻¹ i i := hS.inv.diag_pos
  have ht : t * S⁻¹ i i = 1 := inv_mul_cancel₀ hp.ne'
  have hl := S.nonsing_inv_mul ((isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hr := S.mul_nonsing_inv ((isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hh := (hS.posSemidef.conjTranspose_mul_mul_same (1 - t • S⁻¹)).diag_nonneg (i := i)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_trivial, hS.inv.isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hl, hr] at hh
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, ht] at hh
  have hs : t ≤ S i i := by linarith
  calc
    1 = t * S⁻¹ i i := ht.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hp.le

lemma lower_phi {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) (i : Fin n) :
    Real.sqrt (v i / A⁻¹ i i) ≤ phi A v i := by
  let S := root A v
  have hp : S.PosDef := root_pd hA hv
  have hAi : 0 < A⁻¹ i i := hA.inv.diag_pos
  have hinv := congrArg (fun M : Mat n => M⁻¹) (root_sq hA hv)
  change (S * S)⁻¹ = _ at hinv
  rw [Matrix.mul_inv_rev S S, Matrix.mul_inv_rev (d v * A) (d v),
    Matrix.mul_inv_rev (d v) A, ← mul_assoc] at hinv
  have hd : (d v)⁻¹ = diagonal fun j => (Real.sqrt (v j))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    unfold d
    rw [diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hv j)).ne'
  rw [hd] at hinv
  have he : (S⁻¹ * S⁻¹) i i = A⁻¹ i i / v i := by
    rw [hinv, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
    calc
      _ = A⁻¹ i i * ((Real.sqrt (v i))⁻¹ * (Real.sqrt (v i))⁻¹) := by ring
      _ = _ := by rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (hv i).le]
  have hs := diag_sq_le hp.inv.isHermitian i
  rw [he] at hs
  have ht : S⁻¹ i i ≤ Real.sqrt (A⁻¹ i i / v i) :=
    (Real.le_sqrt hp.inv.diag_pos.le (div_nonneg hAi.le (hv i).le)).2 hs
  have hm := (diag_inv_bound hp i).trans (mul_le_mul_of_nonneg_left ht hp.diag_pos.le)
  change Real.sqrt (v i / A⁻¹ i i) ≤ S i i
  have hx : 0 < Real.sqrt (A⁻¹ i i / v i) := Real.sqrt_pos.2 (div_pos hAi (hv i))
  have hh := (div_le_iff₀ hx).mpr hm
  simpa only [one_div, ← Real.sqrt_inv, inv_div] using hh

noncomputable def energy (A : Mat n) (v : Fin n → ℝ) : ℝ :=
  2 * (root A v).trace - ∑ i, v i

lemma continuousOn_energy {A : Mat n} (hA : A.PosDef) :
    ContinuousOn (energy A) {v | IsPos v} := by
  apply ContinuousOn.sub
  · apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro i _
    change ContinuousOn (fun v => phi A v i) _
    have hh := (continuous_apply (A := fun _ : Fin n => ℝ) i).comp_continuousOn
      (continuousOn_phi hA)
    exact hh
  · exact continuousOn_finsetSum _ (fun i _ => (continuous_apply i).continuousOn)

lemma trace_congr {P S : Mat n} (hP : Pᴴ * P = 1) :
    (P * S * Pᴴ).trace = S.trace := by
  rw [Matrix.trace_mul_comm (P * S), ← mul_assoc, hP, one_mul]

lemma trace_adjoint (M : Mat n) : Mᴴ.trace = M.trace := by
  rw [Matrix.trace_conjTranspose, star_trivial]

lemma compare_roots {S T R : Mat n} (hS : S.PosDef) (hT : T.PosDef)
    (hR : Rᴴ = R) (h : T * T = R * (S * S) * R) :
    2 * (S * R).trace ≤ 2 * T.trace ∧
    2 * T.trace ≤ S.trace + (R * S * R).trace ∧
    (2 * T.trace = S.trace + (R * S * R).trace → R * R = 1) := by
  let Q := S * R * T⁻¹
  have hs := hS.isHermitian.eq
  have ht := hT.isHermitian.eq
  have hi := hT.inv.isHermitian.eq
  have hl := T.nonsing_inv_mul ((isUnit_iff_isUnit_det T).mp hT.isUnit)
  have hr := T.mul_nonsing_inv ((isUnit_iff_isUnit_det T).mp hT.isUnit)
  have hQT : Q * T = S * R := by dsimp only [Q]; rw [mul_assoc, hl, mul_one]
  have hQQ : Qᴴ * Q = 1 := by
    have hh := congrArg (fun M : Mat n => T⁻¹ * M * T⁻¹) h.symm
    simpa only [Q, Matrix.conjTranspose_mul, hs, hR, hi, mul_assoc, hr, hl, one_mul, mul_one] using hh
  have hQQ' := mul_eq_one_comm.mp hQQ
  have hleft : 0 ≤ ((Q - 1) * T * (Q - 1)ᴴ).trace :=
    (hT.posSemidef.mul_mul_conjTranspose_same _).trace_nonneg
  have hright : ((Q - R)ᴴ * S * (Q - R)).PosSemidef :=
    hS.posSemidef.conjTranspose_mul_mul_same _
  have hx : (T * Qᴴ).trace = (S * R).trace := by
    have hh := trace_adjoint (Q * T)
    rw [Matrix.conjTranspose_mul, ht, hQT] at hh
    exact hh
  have hy : Qᴴ * S * R = T := by
    rw [mul_assoc, ← hQT, ← mul_assoc, hQQ, one_mul]
  have hz : R * S * Q = T := by
    have hh := congrArg Matrix.conjTranspose hy
    simpa only [Matrix.conjTranspose_mul, hR, hs, Matrix.conjTranspose_conjTranspose,
      ht, mul_assoc] using hh
  have htr : ((Q - R)ᴴ * S * (Q - R)).trace =
      S.trace - T.trace - (T.trace - (R * S * R).trace) := by
    simp only [Matrix.conjTranspose_sub, hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      hy, hz]
    rw [← trace_congr (P := Qᴴ) (S := S) (by rwa [Matrix.conjTranspose_conjTranspose]),
      Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    one_mul, mul_one, Matrix.trace_sub, hx] at hleft
  rw [trace_congr hQQ, hQT] at hleft
  refine ⟨by linarith, ?_, ?_⟩
  · have hh := hright.trace_nonneg
    rw [htr] at hh
    linarith
  · intro he
    have hzero : (Q - R)ᴴ * S * (Q - R) = 0 := hright.trace_eq_zero_iff.mp (by rw [htr]; linarith)
    let L := CFC.sqrt S
    have hL : L.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
    have hLL : L * L = S := CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.mpr hS.posSemidef)
    have hLu : IsUnit L := isUnit_of_mul_isUnit_left (hLL ▸ hS.isUnit : IsUnit (L * L))
    have hLZ : L * (Q - R) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
      rw [Matrix.conjTranspose_mul, hL.isHermitian.eq, ← mul_assoc, mul_assoc (Q - R)ᴴ, hLL, hzero])
    have heq : Q = R := sub_eq_zero.mp (hLu.mul_left_cancel (hLZ.trans (mul_zero L).symm))
    simpa only [heq, hR] using hQQ

noncomputable def ratio (v w : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (w i) / Real.sqrt (v i)

lemma ratio_mul {v w : Fin n → ℝ} (hv : IsPos v) (i : Fin n) :
    ratio v w i * Real.sqrt (v i) = Real.sqrt (w i) := by
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (hv i)).ne'

lemma ratio_sq_mul {v w : Fin n → ℝ} (hv : IsPos v) (hw : IsPos w) (i : Fin n) :
    ratio v w i ^ 2 * v i = w i := by
  have hh := congrArg (fun x : ℝ => x ^ 2) (ratio_mul (w := w) hv i)
  rwa [mul_pow, Real.sq_sqrt (hv i).le, Real.sq_sqrt (hw i).le] at hh

lemma comparison {A : Mat n} (hA : A.PosDef) {v w : Fin n → ℝ}
    (hv : IsPos v) (hw : IsPos w) :
    (∑ i, 2 * ratio v w i * phi A v i) ≤ 2 * (root A w).trace ∧
    2 * (root A w).trace ≤ (∑ i, (1 + ratio v w i ^ 2) * phi A v i) ∧
    ((2 * (root A w).trace = ∑ i, (1 + ratio v w i ^ 2) * phi A v i) → w = v) := by
  let R : Mat n := diagonal (ratio v w)
  let S := root A v
  let T := root A w
  have he : R * d v = d w := by
    change diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext (ratio_mul hv))
  have he' : d v * R = d w := by
    change diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => (mul_comm _ _).trans (ratio_mul hv i))
  have hR : Rᴴ = R := by simp [R, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hs : T * T = R * (S * S) * R := by
    dsimp only [T, S]
    rw [root_sq hA hw, root_sq hA hv]
    calc
      d w * A * d w = (R * d v) * A * (d v * R) := by rw [he, he']
      _ = _ := by simp only [mul_assoc]
  obtain ⟨hl, hu, heq⟩ := compare_roots (root_pd hA hv) (root_pd hA hw) hR hs
  have ht : 2 * (S * R).trace = ∑ i, 2 * ratio v w i * phi A v i := by
    unfold Matrix.trace Matrix.diag
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change 2 * (S * diagonal (ratio v w)) i i = _
    rw [Matrix.mul_diagonal]
    change 2 * (phi A v i * ratio v w i) = _
    ring
  have ht' : S.trace + (R * S * R).trace = ∑ i, (1 + ratio v w i ^ 2) * phi A v i := by
    unfold Matrix.trace Matrix.diag
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change S i i + (diagonal (ratio v w) * S * diagonal (ratio v w)) i i = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change phi A v i + ratio v w i * phi A v i * ratio v w i = _
    ring
  rw [ht] at hl
  rw [ht'] at hu heq
  refine ⟨hl, hu, fun h => ?_⟩
  have hh := heq h
  funext i
  have hi := congrArg (fun M : Mat n => M i i) hh
  change (diagonal (ratio v w) * diagonal (ratio v w)) i i = _ at hi
  rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, ← pow_two] at hi
  simpa only [hi, one_mul] using (ratio_sq_mul hv hw i).symm

lemma energy_strict {A : Mat n} (hA : A.PosDef) {v w : Fin n → ℝ}
    (hv : IsPos v) (hf : phi A v = v) (hw : IsPos w) (hne : w ≠ v) :
    energy A w < energy A v := by
  obtain ⟨_, hu, heq⟩ := comparison hA hv hw
  have hl := lt_of_le_of_ne hu (fun h => hne (heq h))
  rw [hf] at hl
  have he : (∑ i, (1 + ratio v w i ^ 2) * v i) = (∑ i, v i) + ∑ i, w i := by
    simp only [add_mul, one_mul, ratio_sq_mul hv hw, Finset.sum_add_distrib]
  rw [he] at hl
  have ht : (root A v).trace = ∑ i, v i := congrArg (fun z : Fin n → ℝ => ∑ i, z i) hf
  unfold energy
  linarith

noncomputable def gap (A : Mat n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, (Real.sqrt (phi A v i) - Real.sqrt (v i)) ^ 2

lemma gap_nonneg (A : Mat n) (v : Fin n → ℝ) : 0 ≤ gap A v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuousOn_gap {A : Mat n} (hA : A.PosDef) :
    ContinuousOn (gap A) {v | IsPos v} := by
  unfold gap
  apply continuousOn_finsetSum
  intro i _
  have hh := (continuous_apply (A := fun _ : Fin n => ℝ) i).comp_continuousOn
    (continuousOn_phi hA)
  exact ((Real.continuous_sqrt.comp_continuousOn hh).sub
    ((Real.continuous_sqrt.comp (continuous_apply i)).continuousOn)).pow 2

lemma fixed_of_gap {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v)
    (hg : gap A v = 0) : phi A v = v := by
  funext i
  have hh : (Real.sqrt (phi A v i) - Real.sqrt (v i)) ^ 2 ≤ gap A v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (Real.sqrt (phi A v j) - Real.sqrt (v j)))
      (Finset.mem_univ i)
  rw [hg] at hh
  have he : Real.sqrt (phi A v i) = Real.sqrt (v i) := by nlinarith
  have he' := congrArg (fun x : ℝ => x ^ 2) he
  rwa [Real.sq_sqrt (phi_pos hA hv i).le, Real.sq_sqrt (hv i).le] at he'

lemma energy_step {A : Mat n} (hA : A.PosDef) {v : Fin n → ℝ} (hv : IsPos v) :
    gap A v ≤ energy A (phi A v) - energy A v := by
  let w := phi A v
  have hw : IsPos w := phi_pos hA hv
  have hl := (comparison hA hv hw).1
  have ht : (root A v).trace = ∑ i, w i := rfl
  have hsum : gap A v ≤ ∑ i, (2 * ratio v w i * w i - w i - (2 * w i - v i)) := by
    unfold gap
    apply Finset.sum_le_sum
    intro i _
    let x := Real.sqrt (v i)
    let y := Real.sqrt (w i)
    have hx : 0 < x := Real.sqrt_pos.2 (hv i)
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    have hxx : x ^ 2 = v i := Real.sq_sqrt (hv i).le
    have hyy : y ^ 2 = w i := Real.sq_sqrt (hw i).le
    change (y - x) ^ 2 ≤ 2 * (y / x) * w i - w i - (2 * w i - v i)
    rw [← hxx, ← hyy]
    have he : 2 * (y / x) * y ^ 2 - y ^ 2 - (2 * y ^ 2 - x ^ 2) - (y - x) ^ 2 =
        2 * (y / x) * (y - x) ^ 2 := by
      field_simp
      ring
    have hn : 0 ≤ 2 * (y / x) * (y - x) ^ 2 := by positivity
    linarith
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  change gap A v ≤ energy A w - energy A v
  unfold energy
  rw [ht]
  linarith

lemma fixed_unique {A : Mat n} (hA : A.PosDef) {v w : Fin n → ℝ}
    (hv : IsPos v) (hw : IsPos w) (hf : phi A v = v) (hg : phi A w = w) :
    w = v := by
  by_contra hn
  exact (not_lt_of_ge (energy_strict hA hw hg hv (Ne.symm hn)).le)
    (energy_strict hA hv hf hw hn)

lemma orbit {A : Mat n} (hA : A.PosDef) (v₀ : Fin n → ℝ) (hv₀ : IsPos v₀) :
    ∃ v, IsPos v ∧ phi A v = v ∧
      Tendsto (fun k : ℕ => (phi A)^[k] v₀) atTop (𝓝 v) := by
  let l : Fin n → ℝ := fun i => min (v₀ i) (1 / A⁻¹ i i)
  let u : Fin n → ℝ := fun i => max (v₀ i) (A i i)
  let K := Set.Icc l u
  have hlpos (i : Fin n) : 0 < l i :=
    lt_min (hv₀ i) (one_div_pos.mpr hA.inv.diag_pos)
  have hupos (i : Fin n) : 0 < u i := (hv₀ i).trans_le (le_max_left _ _)
  have hvK : v₀ ∈ K :=
    ⟨fun _ => min_le_left _ _, fun _ => le_max_left _ _⟩
  have hpos {v} (h : v ∈ K) : IsPos v := fun i => (hlpos i).trans_le (h.1 i)
  have hmap {v} (h : v ∈ K) : phi A v ∈ K := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hp : 0 < A⁻¹ i i := hA.inv.diag_pos
      have hh : l i * A⁻¹ i i ≤ 1 := (le_div_iff₀ hp).mp (min_le_right _ _)
      have hd : l i ^ 2 ≤ v i / A⁻¹ i i := (le_div_iff₀ hp).mpr (calc
        l i ^ 2 * A⁻¹ i i = l i * (l i * A⁻¹ i i) := by ring
        _ ≤ l i * 1 := mul_le_mul_of_nonneg_left hh (hlpos i).le
        _ ≤ v i := by simpa only [mul_one] using h.1 i)
      exact ((Real.le_sqrt (hlpos i).le (div_nonneg (hpos h i).le hp.le)).mpr hd).trans
        (lower_phi hA (hpos h) i)
    · apply (upper_phi hA (hpos h) i).trans
      apply Real.sqrt_le_iff.mpr
      refine ⟨(hupos i).le, ?_⟩
      calc
        A i i * v i ≤ u i * u i :=
          mul_le_mul (le_max_right _ _) (h.2 i) (hpos h i).le (hupos i).le
        _ = _ := (pow_two _).symm
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn ⟨v₀, hvK⟩
    ((continuousOn_energy hA).mono fun _ h => hpos h)
  have hmax' {w} (hw : w ∈ K) : energy A w ≤ energy A v := hmax hw
  have hf : phi A v = v := fixed_of_gap hA (hpos hv) (by
    have hh := energy_step hA (hpos hv)
    have hm := hmax' (hmap hv)
    have hn := gap_nonneg A v
    linarith)
  refine ⟨v, hpos hv, hf, ?_⟩
  let x : ℕ → Fin n → ℝ := fun k => (phi A)^[k] v₀
  have hx (k : ℕ) : x (k + 1) = phi A (x k) := Function.iterate_succ_apply' _ _ _
  have hxK (k : ℕ) : x k ∈ K := by
    induction k with
    | zero => exact hvK
    | succ k ih => rw [hx]; exact hmap ih
  let z : ℕ → ℝ := fun k => energy A (x k)
  have hz (k : ℕ) : gap A (x k) ≤ z (k + 1) - z k := by
    dsimp only [z]
    rw [hx]
    exact energy_step hA (hpos (hxK k))
  have hm : Monotone z := monotone_nat_of_le_succ (fun k => by
    have hg := gap_nonneg A (x k)
    have hh := hz k
    linarith)
  have hb : BddAbove (Set.range z) :=
    ⟨energy A v, by rintro _ ⟨k, rfl⟩; exact hmax' (hxK k)⟩
  have ht := tendsto_atTop_ciSup hm hb
  have ht' : Tendsto (fun k => z (k + 1)) atTop (𝓝 (⨆ k, z k)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 ht
  have hg : Tendsto (fun k => gap A (x k)) atTop (𝓝 0) := by
    have ht'' : Tendsto (fun k => z (k + 1) - z k) atTop (𝓝 0) := by
      simpa only [sub_self] using ht'.sub ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht''
      (fun k => gap_nonneg A (x k)) hz
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hxK)
  intro w hw hcl
  obtain ⟨ψ, hψ, hsub⟩ := hcl.tendsto_subseq
  have hwlim : Tendsto (x ∘ ψ) atTop (𝓝[{q | IsPos q}] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub, Eventually.of_forall (fun k => hpos (hxK (ψ k)))⟩
  have hwg := ((continuousOn_gap hA) w (hpos hw)).tendsto.comp hwlim
  have hwg' := hg.comp hψ.tendsto_atTop
  have hzero : gap A w = 0 := tendsto_nhds_unique hwg hwg'
  exact fixed_unique hA (hpos hv) (hpos hw) hf (fixed_of_gap hA (hpos hw) hzero)

end OMA413633

theorem OMA.solution : type_of% @OMA.S_mo_413633.main := by
  intro n A hA
  obtain ⟨v, hv, hf, _⟩ := OMA413633.orbit hA (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨v, hv, hf, fun w hw hg => OMA413633.fixed_unique hA hv hw hf hg, ?_⟩
  intro v₀ hv₀
  obtain ⟨w, hw, hg, ht⟩ := OMA413633.orbit hA v₀ hv₀
  simpa only [OMA413633.fixed_unique hA hv hw hf hg] using ht
