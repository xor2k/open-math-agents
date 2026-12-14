import OMAStatements.S_mo_375916

namespace OMA.Helper

open MeasureTheory OMA.S_mo_375916 Filter

variable {α ι β : Type} [MeasurableSpace α] [Fintype ι] [Fintype β]
  {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
  {f : ι → α → ℝ} {P : α → β}

lemma weight_le (hf : IsPartitionOfUnity f) (i : ι) (x : α) : f i x ≤ 1 := by
  have h := Finset.single_le_sum (fun j _ ↦ hf.2.1 j x) (Finset.mem_univ i)
  rwa [hf.2.2 x] at h

lemma block_ok (hT : Measurable T) (hf : IsPartitionOfUnity f) (k : ℕ) :
    IsPartitionOfUnity (block T f k) := by
  refine ⟨fun a ↦ ?_, fun a x ↦ ?_, fun x ↦ ?_⟩
  · exact Finset.measurable_prod _ fun t _ ↦ (hf.1 (a t)).comp (hT.iterate t.val)
  · exact Finset.prod_nonneg fun t _ ↦ hf.2.1 (a t) _
  · unfold block
    rw [← Fintype.prod_sum (fun (t : Fin k) (i : ι) ↦ f i ((T^[t.val]) x))]
    simp [hf.2.2]

omit [Fintype β] in
lemma word_ok (hT : Measurable T) (hP : IsObservation P) (k : ℕ) :
    IsObservation (word T P k) := by
  intro w
  have e : word T P k ⁻¹' {w} = ⋂ t : Fin k, (T^[t.val]) ⁻¹' (P ⁻¹' {w t}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  rw [e]
  exact MeasurableSet.iInter fun t ↦ (hP _).preimage (hT.iterate t.val)

lemma average (μ : Measure α) [IsProbabilityMeasure μ] (hP : IsObservation P) (d : β → ℝ) :
    Integrable (fun x ↦ d (P x)) μ ∧
    (∫ x, d (P x) ∂μ) = ∑ w, μ.real (P ⁻¹' {w}) * d w := by
  classical
  let g := fun w ↦ (P ⁻¹' {w}).indicator (fun _ ↦ d w)
  have hg (w) (_ : w ∈ Finset.univ) : Integrable (g w) μ :=
    (integrable_const _).indicator (hP w)
  have e : (fun x ↦ d (P x)) = fun x ↦ ∑ w, g w x := by
    funext x
    simp [g, Set.indicator, Finset.sum_ite_eq]
  rw [e]
  refine ⟨integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun w _ ↦ by
    unfold g
    rw [integral_indicator (hP w), setIntegral_const, smul_eq_mul]

lemma log_bound {b p q r c : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (h : q * b ≤ Real.exp c * r) :
    p * (b / p * Real.log (b / p)) ≤ b * (c - Real.log q) + b * (r / p - 1) := by
  rcases hb.eq_or_lt with h0 | hpos
  · simp [← h0]
  have hr : 0 < r := pos_of_mul_pos_right ((mul_pos hq hpos).trans_le h) (Real.exp_pos _).le
  have hl := Real.log_le_log (mul_pos hq hpos) h
  rw [Real.log_mul hq.ne' hpos.ne', Real.log_mul (Real.exp_pos c).ne' hr.ne',
    Real.log_exp] at hl
  have hd := Real.log_le_sub_one_of_pos (div_pos hr hp)
  rw [Real.log_div hr.ne' hp.ne'] at hd
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne', Real.log_div hpos.ne' hp.ne', ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hb

lemma one_bound {b D : α → ℝ} (hb : Measurable b) (hb0 : ∀ x, 0 ≤ b x)
    (hb1 : ∀ x, b x ≤ 1) (hD : Integrable D μ) {r : ℝ} (hr : 0 ≤ r)
    (h : 0 < mass μ b → ∀ᵐ x ∂μ, mass μ b * (b x / mass μ b * Real.log (b x / mass μ b)) ≤
      b x * D x + b x * (r / mass μ b - 1)) :
    mass μ b * (∫ x, b x / mass μ b * Real.log (b x / mass μ b) ∂μ) ≤
      (∫ x, b x * D x ∂μ) + r - mass μ b := by
  have hi : Integrable b μ := Integrable.of_mem_Icc 0 1 hb.aemeasurable
    (ae_of_all _ fun x ↦ ⟨hb0 x, hb1 x⟩)
  have hiD : Integrable (fun x ↦ b x * D x) μ :=
    hD.bdd_mul (c := 1) hb.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hb0 x)] using hb1 x)
  set p := mass μ b
  have hp : 0 ≤ p := integral_nonneg hb0
  rcases hp.eq_or_lt with h0 | hpos
  · have hz : b =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hb0 hi).mp h0.symm
    have hz' : (fun x ↦ b x * D x) =ᵐ[μ] 0 := hz.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hz', ← h0]
    simpa using hr
  let G := fun u : ℝ ↦ p * (u / p * Real.log (u / p))
  have hG : Continuous G :=
    continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const p))
  obtain ⟨l, hl⟩ := isCompact_Icc.bddBelow_image (K := Set.Icc (0 : ℝ) 1) hG.continuousOn
  obtain ⟨u, hu⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 1) hG.continuousOn
  have hint : Integrable (fun x ↦ G (b x)) μ := by
    refine Integrable.of_mem_Icc l u (hG.measurable.comp hb).aemeasurable ?_
    exact ae_of_all _ fun x ↦ ⟨hl ⟨_, ⟨hb0 x, hb1 x⟩, rfl⟩, hu ⟨_, ⟨hb0 x, hb1 x⟩, rfl⟩⟩
  have hle := integral_mono_ae hint (hiD.add (hi.mul_const (r / p - 1))) (h hpos)
  dsimp only [G, Pi.add_apply] at hle
  rw [integral_const_mul, integral_add hiD (hi.mul_const _), integral_mul_const] at hle
  change _ ≤ _ + p * (r / p - 1) at hle
  rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one, ← add_sub_assoc] at hle
  exact hle

lemma entropy_bound (μ : Measure α) [IsProbabilityMeasure μ]
    (hf : IsPartitionOfUnity f) (hP : IsObservation P)
    (C : β → ι → ℝ) (c : ℝ) (hC : ∀ w i, 0 ≤ C w i)
    (hdom : ∀ x i, f i x ≤ C (P x) i)
    (hs : ∀ x, ∑ i, C (P x) i ≤ Real.exp c) :
    entropy μ f ≤ observationEntropy μ P + c := by
  classical
  let q := fun w ↦ μ.real (P ⁻¹' {w})
  have hq (w) : 0 ≤ q w := measureReal_nonneg
  have hpos : ∀ᵐ x ∂μ, 0 < q (P x) := by
    have h : ∀ᵐ x ∂μ, ∀ w, P x = w → 0 < q w := by
      refine ae_all_iff.mpr fun w ↦ ?_
      rcases (hq w).eq_or_lt with hz | hp
      · have hnull : μ (P ⁻¹' {w}) = 0 := (measureReal_eq_zero_iff (by finiteness)).mp hz.symm
        have hn : ∀ᵐ x ∂μ, x ∉ P ⁻¹' {w} := by rw [ae_iff]; simp only [not_not]; exact hnull
        exact hn.mono fun x hx e ↦ False.elim (hx e)
      · exact ae_of_all _ fun _ _ ↦ hp
    exact h.mono fun x hx ↦ hx _ rfl
  let r := fun i ↦ (∑ w, q w * C w i) / Real.exp c
  have hr (i) : 0 ≤ r i := div_nonneg
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hq w) (hC w i)) (Real.exp_pos _).le
  have hr_sum : ∑ i, r i ≤ 1 := by
    unfold r
    rw [← Finset.sum_div, div_le_one (Real.exp_pos _), Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have ha := average μ hP (fun w ↦ ∑ i, C w i)
    rw [← show (∫ x, ∑ i, C (P x) i ∂μ) = ∑ w, q w * ∑ i, C w i from ha.2]
    simpa using integral_mono ha.1 (integrable_const (Real.exp c)) hs
  let D := fun x ↦ c - Real.log (q (P x))
  have hav := average μ hP (fun w ↦ Real.log (q w))
  have hD : Integrable D μ := (integrable_const c).sub hav.1
  have hcost : (∫ x, D x ∂μ) = observationEntropy μ P + c := by
    unfold D
    rw [integral_sub (integrable_const c) hav.1, hav.2]
    simp [q, observationEntropy, shannon, sub_eq_add_neg, add_comm]
  have hi (i) : Integrable (f i) μ := Integrable.of_mem_Icc 0 1 (hf.1 i).aemeasurable
    (ae_of_all _ fun x ↦ ⟨hf.2.1 i x, weight_le hf i x⟩)
  have hiD (i) : Integrable (fun x ↦ f i x * D x) μ :=
    hD.bdd_mul (c := 1) (hf.1 i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.2.1 i x)] using weight_le hf i x)
  have hsum : ∑ i, mass μ (f i) = 1 := by
    unfold mass
    rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
    simp [hf.2.2]
  have hsumD : ∑ i, ∫ x, f i x * D x ∂μ = observationEntropy μ P + c := by
    rw [← integral_finsetSum _ (fun i _ ↦ hiD i)]
    simpa only [← Finset.sum_mul, hf.2.2, one_mul] using hcost
  unfold entropy
  refine le_trans (b := ∑ i, ((∫ x, f i x * D x ∂μ) + r i - mass μ (f i))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ ↦ one_bound (hf.1 i) (hf.2.1 i)
      (weight_le hf i) hD (hr i) fun hp ↦ ?_
    filter_upwards [hpos] with x hx
    refine log_bound (hf.2.1 i x) hp hx ?_
    unfold r
    rw [mul_div_cancel₀ _ (Real.exp_pos c).ne']
    exact (mul_le_mul_of_nonneg_left (hdom x i) hx.le).trans
      (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hq w) (hC w i)) (Finset.mem_univ _))
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hsumD]
    linarith

lemma rounding {n : ℕ} {u : Fin n → α → ℝ} (hu : IsPartitionOfUnity u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (Q : α → Fin m) (C : Fin m → Fin n → ℝ), IsObservation Q ∧
      (∀ w i, 0 ≤ C w i) ∧ (∀ x i, u i x ≤ C (Q x) i) ∧
      (∀ x, ∑ i, C (Q x) i ≤ Real.exp ε) := by
  let δ := ε / (n + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  let N := ⌊1 / δ⌋₊ + 1
  let A : α → Fin n → Fin N := fun x i ↦
    ⟨⌊u i x / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (weight_le hu i x) hd.le))⟩
  let e := Fintype.equivFin (Fin n → Fin N)
  let C := fun w i ↦ (((e.symm w i).val : ℝ) + 1) * δ
  refine ⟨_, fun x ↦ e (A x), C, ?_, ?_, ?_, ?_⟩
  · intro w
    have he : (fun x ↦ e (A x)) ⁻¹' {w} =
        ⋂ i, (fun x ↦ ⌊u i x / δ⌋₊) ⁻¹' {(e.symm w i).val} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        ← Equiv.eq_symm_apply, funext_iff, Fin.ext_iff]
      rfl
    rw [he]
    exact MeasurableSet.iInter fun i ↦ ((hu.1 i).div_const δ).nat_floor
      (measurableSet_singleton _)
  · intro w i
    unfold C
    positivity
  · intro x i
    simp only [C, Equiv.symm_apply_apply, A]
    exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u i x / δ))).le
  · intro x
    have hc (i) : C (e (A x)) i ≤ u i x + δ := by
      simp only [C, Equiv.symm_apply_apply, A, add_mul, one_mul]
      exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le
        (div_nonneg (hu.2.1 i x) hd.le))) _
    refine (Finset.sum_le_sum (fun i _ ↦ hc i)).trans ?_
    rw [Finset.sum_add_distrib, hu.2.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hδ : ((n : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith [Real.add_one_le_exp ε]

lemma compare_block (μ : Measure α) [IsProbabilityMeasure μ] (hT : Measurable T)
    (hf : IsPartitionOfUnity f) (hP : IsObservation P) {C : β → ι → ℝ} {ε : ℝ}
    (hC : ∀ w i, 0 ≤ C w i) (hd : ∀ x i, f i x ≤ C (P x) i)
    (hs : ∀ x, ∑ i, C (P x) i ≤ Real.exp ε) (k : ℕ) :
    entropy μ (block T f k) ≤ observationEntropy μ (word T P k) + k * ε := by
  refine entropy_bound μ (block_ok hT hf k) (word_ok hT hP k)
    (fun w a ↦ ∏ t, C (w t) (a t)) _ (fun w a ↦ Finset.prod_nonneg fun t _ ↦ hC _ _) ?_ ?_
  · intro x a
    exact Finset.prod_le_prod (fun t _ ↦ hf.2.1 (a t) _) (fun t _ ↦ hd _ (a t))
  · intro x
    rw [← Fintype.prod_sum (fun (t : Fin k) (i : ι) ↦ C (word T P k x t) i)]
    refine (Finset.prod_le_prod (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ hC _ _)
      (fun t _ ↦ hs ((T^[t.val]) x))).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]

lemma upper (μ : Measure α) [IsProbabilityMeasure μ] (hT : Measurable T)
    {n : ℕ} {u : Fin n → α → ℝ} (hu : IsPartitionOfUnity u) :
    noisyRate μ T u ≤ ordinaryKS μ T := by
  by_contra! h
  obtain ⟨b, hb, hbn⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨a, ha, hab⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  obtain ⟨m, Q, C, hQ, hC, hd, hs⟩ := rounding hu
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab))
  have hQle : ordinaryRate μ T Q ≤ ordinaryKS μ T :=
    le_iSup_of_le m (le_iSup_of_le Q (le_iSup_of_le hQ le_rfl))
  have hev := eventually_lt_of_limsup_lt (hQle.trans_lt ha)
  apply hbn.not_ge
  unfold noisyRate
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with k hk
  apply EReal.coe_le_coe_iff.mpr
  have hk' := EReal.coe_lt_coe_iff.mp hk
  have hcomp := compare_block μ hT hu hQ hC hd hs (k + 1)
  rw [Nat.cast_add, Nat.cast_one] at hcomp
  have hpos : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hlt := (div_lt_iff₀ hpos).mp hk'
  linarith

noncomputable def crisp (P : α → β) (w : β) :=
  (P ⁻¹' {w}).indicator (fun _ ↦ (1 : ℝ))

lemma crisp_ok (hP : IsObservation P) : IsPartitionOfUnity (crisp P) := by
  classical
  refine ⟨fun w ↦ measurable_const.indicator (hP w),
    fun w x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, fun x ↦ ?_⟩
  simp [crisp, Set.indicator]

lemma crisp_entropy (μ : Measure α) [IsProbabilityMeasure μ] (hP : IsObservation P) :
    entropy μ (crisp P) = observationEntropy μ P := by
  unfold entropy observationEntropy shannon
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hm : mass μ (crisp P w) = μ.real (P ⁻¹' {w}) := integral_indicator_one (hP w)
  rw [hm]
  set p := μ.real (P ⁻¹' {w})
  have he : (fun x ↦ crisp P w x / p * Real.log (crisp P w x / p)) =
      (P ⁻¹' {w}).indicator (fun _ ↦ 1 / p * Real.log (1 / p)) := by
    funext x
    by_cases hx : x ∈ P ⁻¹' {w} <;> simp only [crisp, Set.indicator, hx, ↓reduceIte,
      zero_div, zero_mul]
  rw [he, integral_indicator (hP w), setIntegral_const, smul_eq_mul, one_div, Real.log_inv, ← one_div p]
  change p * (p * (1 / p * -Real.log p)) = -(p * Real.log p)
  by_cases hp : p = 0
  · simp [hp]
  rw [← mul_assoc p (1 / p), mul_div_cancel₀ _ hp, one_mul, mul_neg]

lemma lower (μ : Measure α) [IsProbabilityMeasure μ] (hT : Measurable T)
    {n : ℕ} {Q : α → Fin n} (hQ : IsObservation Q) :
    ordinaryRate μ T Q ≤ noisyKS μ T := by
  have he (k : ℕ) : block T (crisp Q) k = crisp (word T Q k) := by
    funext w x
    by_cases hx : word T Q k x = w
    · unfold crisp block
      rw [Set.indicator_of_mem (show x ∈ word T Q k ⁻¹' {w} from hx)]
      exact Finset.prod_eq_one fun t _ ↦ Set.indicator_of_mem
        (show (T^[t.val]) x ∈ Q ⁻¹' {w t} from congrFun hx t) _
    · unfold crisp block
      rw [Set.indicator_of_notMem (show x ∉ word T Q k ⁻¹' {w} from hx)]
      obtain ⟨t, ht⟩ := not_forall.mp (mt funext hx)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (Set.indicator_of_notMem
        (show (T^[t.val]) x ∉ Q ⁻¹' {w t} from ht) _)
  have he' (k : ℕ) : entropy μ (block T (crisp Q) k) =
      observationEntropy μ (word T Q k) := by
    rw [he, crisp_entropy μ (word_ok hT hQ k)]
  refine le_iSup_of_le n (le_iSup_of_le (crisp Q) (le_iSup_of_le (crisp_ok hQ) ?_))
  simp only [ordinaryRate, noisyRate, he', le_refl]

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_375916.main := by
  intro α _ μ _ T hT
  apply le_antisymm
  · exact iSup_le fun n ↦ iSup_le fun f ↦ iSup_le fun hf ↦
      OMA.Helper.upper μ hT.measurable hf
  · exact iSup_le fun n ↦ iSup_le fun P ↦ iSup_le fun hP ↦
      OMA.Helper.lower μ hT.measurable hP
