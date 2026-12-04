import OMAStatements.S_mo_368289
open OMA.S_mo_368289
open scoped BigOperators

noncomputable def OMA.mo368289Q {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  ∑ i, f i ^ 2

noncomputable def OMA.mo368289P {n : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a s : ℝ) (f : Fin n → ℝ) : ℝ :=
  s * (∑ i, f i * A f i) - a * OMA.mo368289Q f

lemma OMA.mo368289_shift {n : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a s : ℝ)
    (x v : Fin n → ℝ) (t : ℝ) :
    OMA.mo368289P A a s (x + t • v) + OMA.mo368289P A a s (x - t • v) =
    2 * OMA.mo368289P A a s x + 2 * t ^ 2 * OMA.mo368289P A a s v := by
  simp only [OMA.mo368289P, OMA.mo368289Q, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma OMA.mo368289_card {n : ℕ} (x : Fin n → ℝ) (Y : Finset (Fin n))
    (hY : ∀ i ∈ Y, |x i| = 1) :
    (Y.card : ℝ) ≤ OMA.mo368289Q x := by
  calc
    (Y.card : ℝ) = ∑ i ∈ Y, x i ^ 2 := by
      trans ∑ _i ∈ Y, (1 : ℝ)
      · simp
      · apply Finset.sum_congr rfl
        intro i hi
        rw [← sq_abs, hY i hi]
        norm_num
    _ ≤ OMA.mo368289Q x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
      intro i hi hnot
      exact sq_nonneg _

lemma OMA.mo368289_max {n : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a s : ℝ) :
    ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) ∧
      ∀ y : Fin n → ℝ, (∀ i, |y i| ≤ 1) →
        OMA.mo368289P A a s y ≤ OMA.mo368289P A a s x := by
  let B : Set (Fin n → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have hB (x : Fin n → ℝ) : x ∈ B ↔ ∀ i, |x i| ≤ 1 := by
    change (∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1) ↔ _
    simp only [abs_le, forall_and]
  have hc : IsCompact B := isCompact_Icc
  have hn : B.Nonempty := ⟨0, (hB 0).2 (by simp)⟩
  have hA : Continuous A := A.continuous_of_finiteDimensional
  have hp : Continuous (OMA.mo368289P A a s) := by
    unfold OMA.mo368289P OMA.mo368289Q
    fun_prop
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hn hp.continuousOn
  exact ⟨x, (hB x).1 hx, fun y hy => hm ((hB y).2 hy)⟩

lemma OMA.mo368289_smul {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) :
    avgInner (r • x) (r • y) = r ^ 2 * avgInner x y := by
  unfold avgInner
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma OMA.mo368289_norm {n : ℕ} (x : Fin n → ℝ) :
    avgInner x x = OMA.mo368289Q x / (n : ℝ) := by
  simp only [avgInner, OMA.mo368289Q, pow_two]

lemma OMA.mo368289_large {n : ℕ} (hn : 0 < n) {K a s : ℝ}
    (hK : 0 < K) (hs : |s| = 1)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ f, avgInner f f = 1 → (∀ i, |f i| ≤ K) →
      |avgInner f (A f)| ≤ a)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hxq : (1 / K) ^ 2 ≤ OMA.mo368289Q x / (n : ℝ)) :
    OMA.mo368289P A a s x ≤ 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let r := Real.sqrt (avgInner x x)
  have hk' : 0 < 1 / K := one_div_pos.mpr hK
  have hqr : (1 / K) ^ 2 ≤ avgInner x x := by
    rwa [OMA.mo368289_norm]
  have hr : 1 / K ≤ r := by
    dsimp [r]
    calc
      1 / K = Real.sqrt ((1 / K) ^ 2) := (Real.sqrt_sq hk'.le).symm
      _ ≤ Real.sqrt (avgInner x x) := Real.sqrt_le_sqrt hqr
  have hrp : 0 < r := hk'.trans_le hr
  have hr2 : r ^ 2 = avgInner x x :=
    Real.sq_sqrt ((sq_nonneg (1 / K)).trans hqr)
  let z := r⁻¹ • x
  have hz : avgInner z z = 1 := by
    dsimp [z]
    rw [OMA.mo368289_smul, ← hr2]
    field_simp [hrp.ne']
  have hzK (i : Fin n) : |z i| ≤ K := by
    change |r⁻¹ * x i| ≤ K
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hrp.le)]
    calc
      r⁻¹ * |x i| ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hrp.le)
      _ = 1 / r := by simp [one_div]
      _ ≤ K := (div_le_iff₀ hrp).2 (by
        have hkr := (div_le_iff₀ hK).1 hr
        simpa [mul_comm] using hkr)
  have hzA := h z hz hzK
  have hxz : r • z = x := by
    dsimp [z]
    rw [smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
  have hAx : |avgInner x (A x)| ≤ a * avgInner x x := by
    calc
      |avgInner x (A x)| = r ^ 2 * |avgInner z (A z)| := by
        conv_lhs => rw [← hxz]
        rw [map_smul, OMA.mo368289_smul, abs_mul, abs_of_nonneg (sq_nonneg r)]
      _ ≤ r ^ 2 * a := mul_le_mul_of_nonneg_left hzA (sq_nonneg r)
      _ = a * avgInner x x := by rw [hr2, mul_comm]
  have hsign : s * avgInner x (A x) ≤ a * avgInner x x := by
    calc
      s * avgInner x (A x) ≤ |s * avgInner x (A x)| := le_abs_self _
      _ = |avgInner x (A x)| := by rw [abs_mul, hs, one_mul]
      _ ≤ _ := hAx
  unfold OMA.mo368289P
  rw [OMA.mo368289_norm, avgInner, ← mul_div_assoc, ← mul_div_assoc] at hsign
  exact sub_nonpos.mpr ((div_le_div_iff_of_pos_right hnR).mp hsign)

lemma OMA.mo368289_free {n : ℕ} (hn : 0 < n)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a s : ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hm : ∀ y : Fin n → ℝ, (∀ i, |y i| ≤ 1) →
      OMA.mo368289P A a s y ≤ OMA.mo368289P A a s x)
    (v : Fin n → ℝ) (hv : ∀ i, |x i| = 1 → v i = 0) :
    OMA.mo368289P A a s v ≤ 0 := by
  classical
  let d (i : Fin n) : ℝ := if |x i| = 1 then 1 else (1 - |x i|) / (1 + |v i|)
  have hden (i : Fin n) : 0 < 1 + |v i| := by linarith [abs_nonneg (v i)]
  have hd (i : Fin n) : 0 < d i := by
    dsimp [d]
    split_ifs with he
    · norm_num
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx i) he)) (hden i)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin n)) d Finset.univ_nonempty
  let t := d j
  have ht : 0 < t := hd j
  have hb (i : Fin n) : |x i| + |t * v i| ≤ 1 := by
    by_cases he : |x i| = 1
    · simp [hv i he, he]
    · have hti : t ≤ d i := hjmin i (Finset.mem_univ _)
      have hd' : d i = (1 - |x i|) / (1 + |v i|) := if_neg he
      rw [hd'] at hti
      have hh := (le_div_iff₀ (hden i)).mp hti
      rw [abs_mul, abs_of_pos ht]
      linarith only [hh, ht]
  have hp (i : Fin n) : |(x + t • v) i| ≤ 1 := by
    exact (abs_add_le (x i) (t * v i)).trans (hb i)
  have hq (i : Fin n) : |(x - t • v) i| ≤ 1 := by
    change |x i - t * v i| ≤ 1
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    simpa only [abs_neg] using hb i
  have hshift := OMA.mo368289_shift A a s x v t
  by_contra! hpos
  have hprod := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos ht)) hpos
  linarith only [hm _ hp, hm _ hq, hshift, hprod]

lemma OMA.mo368289_one_side {n : ℕ} (hn : 0 < n) {K a s : ℝ}
    (hK : 0 < K) (hs : |s| = 1)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ f, avgInner f f = 1 → (∀ i, |f i| ≤ K) →
      |avgInner f (A f)| ≤ a) :
    ∃ Y : Finset (Fin n), (Y.card : ℝ) / (n : ℝ) ≤ (1 / K) ^ 2 ∧
      ∀ v : Fin n → ℝ, (∀ i ∈ Y, v i = 0) →
        s * avgInner v (A v) ≤ a * avgInner v v := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx, hm⟩ := OMA.mo368289_max A a s
  have hsmall : ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ 1) ∧
      (∀ y : Fin n → ℝ, (∀ i, |y i| ≤ 1) →
        OMA.mo368289P A a s y ≤ OMA.mo368289P A a s w) ∧
      OMA.mo368289Q w / (n : ℝ) ≤ (1 / K) ^ 2 := by
    by_cases hq : (1 / K) ^ 2 ≤ OMA.mo368289Q x / (n : ℝ)
    · have hle := OMA.mo368289_large hn hK hs A h x hx hq
      have hzero : OMA.mo368289P A a s 0 = 0 := by
        simp [OMA.mo368289P, OMA.mo368289Q]
      refine ⟨0, by simp, ?_, ?_⟩
      · intro y hy
        rw [hzero]
        exact (hm y hy).trans hle
      · simpa [OMA.mo368289Q] using sq_nonneg (1 / K)
    · exact ⟨x, hx, hm, le_of_lt (lt_of_not_ge hq)⟩
  obtain ⟨w, hw, hwm, hwq⟩ := hsmall
  let Y : Finset (Fin n) := Finset.univ.filter (fun i => |w i| = 1)
  have hY (i : Fin n) : i ∈ Y ↔ |w i| = 1 := by simp [Y]
  refine ⟨Y, ?_, ?_⟩
  · have hc := OMA.mo368289_card w Y (fun i hi => (hY i).mp hi)
    exact ((div_le_div_iff_of_pos_right hnR).mpr hc).trans hwq
  · intro v hv
    have hh := OMA.mo368289_free hn A a s w hw hwm v
      (fun i hi => hv i ((hY i).mpr hi))
    have hle := sub_nonpos.mp hh
    rw [OMA.mo368289_norm, avgInner, ← mul_div_assoc, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hnR).mpr hle

theorem OMA.solution : type_of% @OMA.S_mo_368289.main := by
  classical
  refine ⟨2, by norm_num, 1, by norm_num, ?_⟩
  intro K hK n hn A a _ _ h
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a := by
    have hf : avgInner (fun _ : Fin n => 1) (fun _ => 1) = 1 := by
      simp [avgInner, hnR.ne']
    exact (abs_nonneg _).trans (h _ hf (by intro i; simpa using hK))
  obtain ⟨Yp, hcp, hp⟩ := OMA.mo368289_one_side hn hKp
    (show |(1 : ℝ)| = 1 by norm_num) A h
  obtain ⟨Ym, hcm, hm⟩ := OMA.mo368289_one_side hn hKp
    (show |(-1 : ℝ)| = 1 by norm_num) A h
  refine ⟨Yp ∪ Ym, ?_, ?_⟩
  · have hc : ((Yp ∪ Ym).card : ℝ) ≤ (Yp.card : ℝ) + (Ym.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Yp Ym
    have hk1 : 1 / K ≤ 1 := (div_le_iff₀ hKp).mpr (by simpa using hK)
    have hk2 : (1 / K) ^ 2 ≤ 1 / K := by
      rw [pow_two]
      simpa using mul_le_mul_of_nonneg_left hk1 (one_div_nonneg.mpr hKp.le)
    calc
      ((Yp ∪ Ym).card : ℝ) / (n : ℝ) ≤
          ((Yp.card : ℝ) + (Ym.card : ℝ)) / (n : ℝ) :=
        (div_le_div_iff_of_pos_right hnR).mpr hc
      _ = (Yp.card : ℝ) / (n : ℝ) + (Ym.card : ℝ) / (n : ℝ) := add_div _ _ _
      _ ≤ (1 / K) ^ 2 + (1 / K) ^ 2 := add_le_add hcp hcm
      _ ≤ 1 / K + 1 / K := add_le_add hk2 hk2
      _ = 2 / K := by rw [← add_div]; norm_num
  · intro f hf g
    have hg (i : Fin n) (hi : i ∈ Yp ∪ Ym) : g i = 0 := if_pos hi
    have hpg := hp g (fun i hi => hg i (Finset.mem_union.mpr (Or.inl hi)))
    have hmg := hm g (fun i hi => hg i (Finset.mem_union.mpr (Or.inr hi)))
    have hgg : avgInner g g ≤ 1 := by
      rw [← hf, OMA.mo368289_norm, OMA.mo368289_norm]
      apply (div_le_div_iff_of_pos_right hnR).mpr
      unfold OMA.mo368289Q
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : i ∈ Yp ∪ Ym
      · simpa [hg i he] using sq_nonneg (f i)
      · rw [show g i = f i from if_neg he]
    have hbound : a * avgInner g g ≤ a := by
      simpa using mul_le_mul_of_nonneg_left hgg ha
    apply abs_le.mpr
    constructor <;> linarith only [hpg, hmg, hbound, ha]
