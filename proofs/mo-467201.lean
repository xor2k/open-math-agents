import OMAStatements.S_mo_467201
import Mathlib

open scoped BigOperators
open AddCircle MeasureTheory

namespace OMA.S_mo_467201

variable {T : ℝ} [Fact (0 < T)]

private lemma coeff_dilate_mul (g : AddCircle T → ℂ) (hg : Continuous g) {n : ℤ}
    (hn : n ≠ 0) (k : ℤ) :
    fourierCoeff (fun x => g (n • x)) (n * k) = fourierCoeff g k := by
  have hp := Measure.measurePreserving_zsmul (AddCircle.haarAddCircle (T := T)) hn
  have he (x : AddCircle T) : fourier (-(n * k)) x = fourier (-k) (n • x) := by
    rw [fourier_apply, fourier_apply,
      show -(n * k) = (-k) * n by ring, mul_zsmul]
  simp only [fourierCoeff, he]
  let v : AddCircle T → ℂ := fun y => fourier (-k) y • g y
  have hv : Continuous v := (fourier (-k)).continuous.smul hg
  change (∫ x, v (n • x) ∂haarAddCircle) = ∫ y, v y ∂haarAddCircle
  rw [← integral_map hp.measurable.aemeasurable hv.aestronglyMeasurable, hp.map_eq]

/-- Translation by a point of order `n` annihilates the coefficients at frequencies
that are not multiples of `n`. -/
private lemma coeff_dilate_of_not_dvd (g : AddCircle T → ℂ) {n : ℕ} (hn : 0 < n)
    {k : ℤ} (hk : ¬ (n : ℤ) ∣ k) :
    fourierCoeff (fun x => g ((n : ℤ) • x)) k = 0 := by
  let a : AddCircle T := ((T / (n : ℝ) : ℝ) : AddCircle T)
  have ha : addOrderOf a = n := AddCircle.addOrderOf_period_div hn
  have han : (n : ℤ) • a = 0 := by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ha]
  have hka : (-k) • a ≠ 0 := by
    change ¬ (-k) • a = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ha]
    simpa using hk
  have hχ : fourier (-k) a ≠ 1 := by
    intro he
    apply hka
    apply AddCircle.injective_toCircle (Fact.out : 0 < T).ne'
    apply Subtype.ext
    simpa only [← fourier_apply, AddCircle.toCircle_zero, Circle.coe_one] using he
  let v : AddCircle T → ℂ := fun x => fourier (-k) x * g ((n : ℤ) • x)
  have hshift (x : AddCircle T) : v (x + a) = fourier (-k) a * v x := by
    have hχadd : fourier (-k) (x + a) = fourier (-k) x * fourier (-k) a := by
      rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
        ← fourier_apply, ← fourier_apply]
    simp only [v, hχadd, smul_add, han, add_zero]
    ring
  have hI : fourier (-k) a * (∫ x, v x ∂haarAddCircle) = ∫ x, v x ∂haarAddCircle := by
    rw [← integral_const_mul]
    simp_rw [← hshift]
    exact integral_add_right_eq_self v a
  change (∫ x, v x ∂haarAddCircle) = 0
  exact (mul_eq_zero.mp (show (fourier (-k) a - 1) * (∫ x, v x ∂haarAddCircle) = 0 by
    rw [sub_mul, one_mul, hI, sub_self])).resolve_left (sub_ne_zero.mpr hχ)

private lemma exists_pos_coeff (g : AddCircle T → ℂ) (hg : Continuous g) (hne : g ≠ 0)
    (hzero : fourierCoeff g 0 = 0) {ε : ℂ} (hpar : ∀ x, g (-x) = ε * g x) :
    ∃ d : ℕ, 0 < d ∧ fourierCoeff g (d : ℤ) ≠ 0 := by
  by_contra! h
  have hneg (k : ℤ) : fourierCoeff g (-k) = ε * fourierCoeff g k := by
    have hr := coeff_dilate_mul g hg (n := -1) (by decide) (-k)
    simp only [neg_mul, one_mul, neg_neg, neg_smul, one_zsmul] at hr
    rw [← hr]
    simp_rw [hpar]
    exact fourierCoeff.const_mul g ε k
  have hall (j : ℤ) : fourierCoeff g j = 0 := by
    by_cases hj : j = 0
    · simpa [hj] using hzero
    rcases lt_or_gt_of_ne hj with hj | hj
    · have hpos : 0 < (-j).toNat := by omega
      have hcast : ((-j).toNat : ℤ) = -j := by omega
      rw [← neg_neg j, hneg, ← hcast, h _ hpos, mul_zero]
    · have hpos : 0 < j.toNat := by omega
      simpa [Int.toNat_of_nonneg hj.le] using h _ hpos
  let G : C(AddCircle T, ℂ) := ⟨g, hg⟩
  let G₂ := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := T)) ℂ G
  have ha := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haarAddCircle (T := T)) G
  have hs := hasSum_fourier_series_L2 G₂
  rw [fourierCoeff_congr_ae ha] at hs
  simp only [show ∀ j, fourierCoeff (⇑G) j = 0 from hall, zero_smul] at hs
  have hG₂ : G₂ = 0 := hs.unique (by simp)
  have hG : G = 0 := (ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2)
    (haarAddCircle (T := T))) (by simpa [G₂] using hG₂)
  exact hne (congrArg (fun u : C(AddCircle T, ℂ) => (u : AddCircle T → ℂ)) hG)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → AddCircle T → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) (c : ι → ℂ)
    (h : ∀ x, ∑ i ∈ s, c i * g i x = 0) (k : ℤ) :
    ∑ i ∈ s, c i * fourierCoeff (g i) k = 0 := by
  have hz : (∑ i ∈ s, c i • g i) = (0 : AddCircle T → ℂ) := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h x
  have hc := congrArg (fun u : AddCircle T → ℂ => fourierCoeff u k) hz
  rw [show fourierCoeff (0 : AddCircle T → ℂ) k = 0 by simp [fourierCoeff]] at hc
  rw [fourierCoeff.sum s _ (fun i hi => ?_)] at hc
  · simpa only [Finset.sum_apply, fourierCoeff.const_smul, smul_eq_mul] using hc
  · exact ((hg i hi).const_smul (c i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The least positive frequency of a waveform detects the least dilation in a finite
relation among its positive integer dilations. -/
private lemma positive_dilations (g : AddCircle T → ℂ) (hg : Continuous g)
    (hex : ∃ d : ℕ, 0 < d ∧ fourierCoeff g (d : ℤ) ≠ 0)
    (s : Finset ℕ) (c : ℕ → ℂ)
    (h : ∀ x, ∑ i ∈ s, c i * g (((i : ℤ) + 1) • x) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  by_contra! hc
  let m := Nat.find hc
  let d := Nat.find hex
  have hm : m ∈ s ∧ c m ≠ 0 := Nat.find_spec hc
  have hd : 0 < d ∧ fourierCoeff g (d : ℤ) ≠ 0 := Nat.find_spec hex
  let k := (m + 1) * d
  have hs := coeff_finset_sum s (fun i x => g (((i : ℤ) + 1) • x))
    (fun i _ => hg.comp (continuous_zsmul _)) c h (k : ℤ)
  have hdiag : (k : ℤ) = ((m : ℤ) + 1) * (d : ℤ) := by simp [k]
  have hterm (i : ℕ) (hi : i ∈ s) (him : i ≠ m) :
      c i * fourierCoeff (fun x => g (((i : ℤ) + 1) • x)) (k : ℤ) = 0 := by
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have : c i = 0 := by
        by_contra hne
        exact (Nat.find_min hc hlt) ⟨hi, hne⟩
      rw [this, zero_mul]
    · have hcast : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by simp
      rw [hcast]
      by_cases hdiv : (i + 1) ∣ k
      · obtain ⟨q, hq⟩ := hdiv
        have hprod : (m + 1) * d = (i + 1) * q := hq
        have hq0 : 0 < q := by
          by_contra! hq0
          have hp : 0 < (m + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd.1
          simp [Nat.eq_zero_of_le_zero hq0] at hprod
          omega
        have hqlt : q < d := by
          by_contra! hle
          have hh : (m + 1) * d < (i + 1) * d :=
            Nat.mul_lt_mul_of_pos_right (by omega) hd.1
          exact (hh.trans_le (Nat.mul_le_mul_left _ hle)).ne hprod
        have hz : fourierCoeff g (q : ℤ) = 0 := by
          by_contra hne
          exact (Nat.find_min hex hqlt) ⟨hq0, hne⟩
        have hq' : (k : ℤ) = ((i + 1 : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
        rw [hq', coeff_dilate_mul g hg (by positivity), hz, mul_zero]
      · have hdiv' : ¬ ((i + 1 : ℕ) : ℤ) ∣ (k : ℤ) := by exact_mod_cast hdiv
        rw [coeff_dilate_of_not_dvd g (Nat.succ_pos _) hdiv', mul_zero]
  rw [Finset.sum_eq_single m hterm (fun hm' => (hm' hm.1).elim), hdiag,
    coeff_dilate_mul g hg (by positivity)] at hs
  exact (mul_ne_zero hm.2 hd.2) hs

private lemma int_sign_cases {j : ℤ} (hj : j ≠ 0) :
    (((j.natAbs - 1 : ℕ) : ℤ) + 1 = j) ∨ (-(((j.natAbs - 1 : ℕ) : ℤ) + 1) = j) := by
  rcases lt_or_gt_of_ne hj with h | h
  · have hh := Int.natAbs_of_nonneg (a := -j) (by omega)
    rw [Int.natAbs_neg] at hh
    right
    omega
  · have hh := Int.natAbs_of_nonneg h.le
    left
    omega

private lemma sum_int_pairs (s : Finset ℤ) (a : ℤ → ℂ) (ha : ∀ i ∉ s, a i = 0) :
    ∑ i ∈ s, a i =
      a 0 + ∑ n ∈ Finset.range (s.sup Int.natAbs), (a ((n : ℤ) + 1) + a (-((n : ℤ) + 1))) := by
  let r := Finset.range (s.sup Int.natAbs)
  let p : ℕ → ℤ := fun n => (n : ℤ) + 1
  let m : ℕ → ℤ := fun n => -((n : ℤ) + 1)
  have hp : ∀ n, 0 < p n := fun n => by dsimp [p]; omega
  have hm : ∀ n, m n < 0 := fun n => by dsimp [m]; omega
  have hdis : Disjoint (r.image p) (r.image m) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hj'
    exact (not_lt_of_ge (hp i).le) (hk ▸ hm k)
  have h0 : (0 : ℤ) ∉ r.image p ∪ r.image m := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun n _ h => (hp n).ne' h, fun n _ h => (hm n).ne h⟩
  have hsub : s ⊆ insert 0 (r.image p ∪ r.image m) := by
    intro j hj
    by_cases hj0 : j = 0
    · simp [hj0]
    have hpos : 0 < j.natAbs := Int.natAbs_pos.mpr hj0
    have hle := Finset.le_sup (f := Int.natAbs) hj
    have hmem : j.natAbs - 1 ∈ r := Finset.mem_range.mpr (by omega)
    rw [Finset.mem_insert, Finset.mem_union]
    rcases int_sign_cases hj0 with hp' | hm'
    · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨_, hmem, hp'⟩))
    · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨_, hmem, hm'⟩))
  rw [Finset.sum_subset hsub (fun j _ hj => ha j hj), Finset.sum_insert h0,
    Finset.sum_union hdis, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  · intro j _ k _ h
    dsimp [m] at h
    omega
  · intro j _ k _ h
    dsimp [p] at h
    omega

private lemma coeff_zero_reflect (F : AddCircle T → ℂ) (hF : Continuous F) :
    fourierCoeff (fun x => F (-x)) 0 = fourierCoeff F 0 := by
  simpa only [mul_zero, neg_smul, one_zsmul] using
    coeff_dilate_mul F hF (n := -1) (by decide) 0

private lemma parity_relation (F : AddCircle T → ℂ) (hF : Continuous F)
    (hmean : fourierCoeff F 0 = 0) (s : Finset ℤ) (c : ℤ → ℂ)
    (hs : ∀ j ∉ s, c j = 0) (hc0 : c 0 = 0) (hrel : ∀ x, ∑ j ∈ s, c j * F (j • x) = 0)
    (ε : ℂ) (hε : ε * ε = 1) (hne : (fun x => F x + ε * F (-x)) ≠ 0) :
    ∀ n ∈ Finset.range (s.sup Int.natAbs), c ((n : ℤ) + 1) + ε * c (-((n : ℤ) + 1)) = 0 := by
  let g : AddCircle T → ℂ := fun x => F x + ε * F (-x)
  have hrev : Continuous (fun x => F (-x)) := hF.comp continuous_neg
  have hg : Continuous g := hF.add (continuous_const.mul hrev)
  have hpar (x : AddCircle T) : g (-x) = ε * g x := by
    dsimp [g]
    rw [neg_neg, mul_add, ← mul_assoc, hε, one_mul, add_comm]
  have hmean' : fourierCoeff g 0 = 0 := by
    change fourierCoeff (F + ε • (fun x => F (-x))) 0 = 0
    rw [fourierCoeff.add, Pi.add_apply, fourierCoeff.const_smul, coeff_zero_reflect F hF,
      hmean, smul_zero, add_zero]
    · exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hrev.const_smul ε).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hrel' (x : AddCircle T) : ∑ j ∈ s, c j * g (j • x) = 0 := by
    calc
      _ = (∑ j ∈ s, c j * F (j • x)) + ε * (∑ j ∈ s, c j * F (j • (-x))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [g]
        rw [zsmul_neg]
        ring
      _ = 0 := by rw [hrel x, hrel (-x), mul_zero, add_zero]
  apply positive_dilations g hg (exists_pos_coeff g hg hne hmean' hpar)
  intro x
  have hpairs := sum_int_pairs s (fun j => c j * g (j • x))
    (fun j hj => by rw [hs j hj, zero_mul])
  rw [hrel' x, hc0, zero_mul, zero_add] at hpairs
  calc
    _ = ∑ n ∈ Finset.range (s.sup Int.natAbs),
        (c ((n : ℤ) + 1) * g (((n : ℤ) + 1) • x) +
          c (-((n : ℤ) + 1)) * g ((-((n : ℤ) + 1)) • x)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [neg_zsmul, hpar]
      ring
    _ = 0 := hpairs.symm

end OMA.S_mo_467201

open OMA.S_mo_467201

theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  intro f hf hp hn hi hmean
  let T : ℝ := 2 * Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let F : AddCircle T → ℂ := hp.lift
  have hF : Continuous F := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact hf
  have hF0 : F 0 ≠ 0 := hn 0
  have hmeanF : fourierCoeff F 0 = 0 := by
    have hmean' : (∫ t in (0 : ℝ)..T, f t) = 0 := hmean
    rw [fourierCoeff_eq_intervalIntegral F 0 0]
    simp only [neg_zero, zero_add, fourier_zero, one_smul,
      show (fun x : ℝ => F (x : AddCircle T)) = f from rfl, hmean', smul_zero]
  have heven : (fun x => F x + (1 : ℂ) * F (-x)) ≠ 0 := by
    intro hz
    have he := congrFun hz 0
    simp only [neg_zero, one_mul, Pi.zero_apply, ← two_mul] at he
    exact (mul_ne_zero (by norm_num) hF0) he
  have hodd : (fun x => F x + (-1 : ℂ) * F (-x)) ≠ 0 := by
    intro hz
    have hT : 0 < T := Fact.out
    have hquarter : T / 4 ∈ Set.Ico 0 T := ⟨by linarith, by linarith⟩
    have hthree : 3 * T / 4 ∈ Set.Ico 0 T := ⟨by linarith, by linarith⟩
    have hvalues : f (T / 4) = f (-(T / 4)) := by
      have he := congrFun hz ((T / 4 : ℝ) : AddCircle T)
      change f (T / 4) + (-1 : ℂ) * F (-((T / 4 : ℝ) : AddCircle T)) = 0 at he
      rw [← AddCircle.coe_neg] at he
      change f (T / 4) + (-1 : ℂ) * f (-(T / 4)) = 0 at he
      simpa only [neg_mul, one_mul, ← sub_eq_add_neg, sub_eq_zero] using he
    have hperiod : f (3 * T / 4) = f (-(T / 4)) := by
      rw [show 3 * T / 4 = -(T / 4) + T by ring]
      exact hp _
    have := hi hquarter hthree (hvalues.trans hperiod.symm)
    linarith
  rw [linearIndependent_iff'']
  intro s c hs hr
  have hrel (x : AddCircle T) : ∑ j ∈ s, c j * F (j • x) = 0 := by
    refine QuotientAddGroup.induction_on x fun t => ?_
    have ht := congrFun hr t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    simpa only [← AddCircle.coe_zsmul, zsmul_eq_mul,
      show ∀ y : ℝ, F (y : AddCircle T) = f y from fun _ => rfl] using ht
  have hc0 : c 0 = 0 := by
    have hc := coeff_finset_sum s (fun j x => F (j • x))
      (fun j _ => hF.comp (continuous_zsmul j)) c hrel 0
    have hz (j : ℤ) (hj : j ≠ 0) :
        fourierCoeff (fun x => F (j • x)) 0 = 0 := by
      simpa only [mul_zero, hmeanF] using coeff_dilate_mul F hF hj 0
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hz j hj, mul_zero])
      (fun h => by rw [hs 0 h, zero_mul])] at hc
    have hconst : fourierCoeff (fun _ : AddCircle T => F 0) 0 = F 0 := by
      simp [fourierCoeff, integral_const, probReal_univ]
    simp only [zero_zsmul, hconst] at hc
    exact (mul_eq_zero.mp hc).resolve_right hF0
  have hplus := parity_relation F hF hmeanF s c hs hc0 hrel 1 (by norm_num) heven
  have hminus := parity_relation F hF hmeanF s c hs hc0 hrel (-1) (by norm_num) hodd
  intro j
  by_cases hj : j = 0
  · simpa [hj] using hc0
  by_cases hjmem : j ∈ s
  · have hpos : 0 < j.natAbs := Int.natAbs_pos.mpr hj
    have hle := Finset.le_sup (f := Int.natAbs) hjmem
    have hnmem : j.natAbs - 1 ∈ Finset.range (s.sup Int.natAbs) :=
      Finset.mem_range.mpr (by omega)
    have h₁ := hplus _ hnmem
    have h₂ := hminus _ hnmem
    rcases int_sign_cases hj with hp' | hm'
    · rw [← hp']
      linear_combination (1 / 2 : ℂ) * h₁ + (1 / 2 : ℂ) * h₂
    · rw [← hm']
      linear_combination (1 / 2 : ℂ) * h₁ - (1 / 2 : ℂ) * h₂
  · exact hs j hjmem
