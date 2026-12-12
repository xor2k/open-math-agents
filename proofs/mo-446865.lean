import OMAStatements.S_mo_446865

open Set Filter Topology Function
open scoped symmDiff InnerProductSpace

namespace OMA.Mo446865Aux

private lemma indicator_eq_of_not_mem_symmDiff {X : Type*} {U K : Set X} {x : X}
    (hx : x ∉ U ∆ K) :
    K.indicator (fun _ => (1 : ℂ)) x = U.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hu : x ∈ U <;> by_cases hk : x ∈ K <;>
    simp_all [Set.mem_symmDiff]

private lemma norm_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℕ → H) (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) (s : Finset ℕ) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : ⟪f i, ∑ j ∈ s, f j⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => horth i j (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

private lemma summable_of_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : ℕ → H) (C : ℝ)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0)
    (hC : ∀ s : Finset ℕ, ∑ n ∈ s, ‖f n‖ ^ 2 ≤ C) :
    Summable f := by
  have hsq : Summable (fun n => ‖f n‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hC
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  obtain ⟨t, ht⟩ := (cauchySeq_finset_iff_vanishing_norm.mp
    (summable_iff_cauchySeq_finset.mp hsq)) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨t, fun s hs => ?_⟩
  have h := ht s hs
  have hnonneg : 0 ≤ ∑ n ∈ s, ‖f n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg, ← norm_sum_sq f horth s] at h
  nlinarith [norm_nonneg (∑ n ∈ s, f n)]

end OMA.Mo446865Aux

theorem OMA.solution : type_of% @OMA.S_mo_446865.main := by
  classical
  intro H X _ _ _ _ _ _ A Γ T μ hΓ hA hμ M hM hdisj
  let p : ℕ → A := fun n => μ (M n)
  let P : A := μ (⋃ n, M n)
  obtain ⟨K, hK, hKm, hKi⟩ := hμ _ (MeasurableSet.iUnion hM)
  choose L hL hLm hLi using fun n => hμ (M n) (hM n)
  let E : Set X := ((Γ T ⁻¹' (⋃ n, M n)) ∆ K) ∪ ⋃ n, ((Γ T ⁻¹' M n) ∆ L n)
  have hE : IsMeagre E := hKm.union (isMeagre_iUnion hLm)
  have hd : Dense Eᶜ := dense_of_mem_residual hE
  have sep {a b : A} (h : ∀ x ∈ Eᶜ, Γ a x = Γ b x) : a = b := by
    apply hΓ
    apply ContinuousMap.ext
    intro x
    exact closure_minimal h (isClosed_eq (Γ a).continuous (Γ b).continuous) (hd x)
  have hpval (n : ℕ) (x : X) (hx : x ∈ Eᶜ) :
      Γ (p n) x = (Γ T ⁻¹' M n).indicator (fun _ => (1 : ℂ)) x := by
    rw [show Γ (p n) x = _ from hLi n x]
    exact OMA.Mo446865Aux.indicator_eq_of_not_mem_symmDiff
      (fun he => hx (Or.inr (mem_iUnion.mpr ⟨n, he⟩)))
  have hPval (x : X) (hx : x ∈ Eᶜ) :
      Γ P x = (Γ T ⁻¹' (⋃ n, M n)).indicator (fun _ => (1 : ℂ)) x := by
    rw [show Γ P x = _ from hKi x]
    exact OMA.Mo446865Aux.indicator_eq_of_not_mem_symmDiff (fun he => hx (Or.inl he))
  have hstar (i : ℕ) : star (p i) = p i := by
    apply sep
    intro x hx
    simp only [map_star, ContinuousMap.star_apply, hpval i x hx]
    by_cases h : x ∈ Γ T ⁻¹' M i <;> simp [h]
  have hidem (i : ℕ) : p i * p i = p i := by
    apply sep
    intro x hx
    simp only [map_mul, ContinuousMap.mul_apply, hpval i x hx]
    by_cases h : x ∈ Γ T ⁻¹' M i <;> simp [h]
  have hzero (i j : ℕ) (hij : i ≠ j) : p i * p j = 0 := by
    apply sep
    intro x hx
    simp only [map_mul, ContinuousMap.mul_apply, map_zero, ContinuousMap.zero_apply,
      hpval i x hx, hpval j x hx]
    by_cases hi : x ∈ Γ T ⁻¹' M i
    · have hj : x ∉ Γ T ⁻¹' M j := fun hj => Set.disjoint_left.mp (hdisj hij) hi hj
      simp [hi, hj]
    · simp [hi]
  have hPp (i : ℕ) : P * p i = p i := by
    apply sep
    intro x hx
    simp only [map_mul, ContinuousMap.mul_apply, hpval i x hx, hPval x hx]
    by_cases hi : x ∈ Γ T ⁻¹' M i
    · have hu : x ∈ Γ T ⁻¹' (⋃ n, M n) := mem_iUnion.mpr ⟨i, hi⟩
      rw [indicator_of_mem (s := Γ T ⁻¹' (⋃ n, M n)) hu]
      simp [hi]
    · simp [hi]
  let S : Finset ℕ → A := fun s => ∑ n ∈ s, p n
  have hsum (s : Finset ℕ) (v : H) :
      A.subtype (S s) v = ∑ n ∈ s, A.subtype (p n) v := by
    simp only [S, map_sum, sum_apply]
  have hmulSum (i : ℕ) (s : Finset ℕ) (hi : i ∈ s) : p i * S s = p i := by
    rw [show S s = ∑ n ∈ s, p n from rfl, Finset.mul_sum, Finset.sum_eq_single i]
    · exact hidem i
    · exact fun j _ hji => hzero i j hji.symm
    · exact fun h => (h hi).elim
  have hbound (s : Finset ℕ) (v : H) : ‖A.subtype (S s) v‖ ≤ 1 * ‖v‖ := by
    have hs : star (S s) = S s := by simp [S, hstar]
    have he : S s * S s = S s := by
      conv_lhs => rw [show S s = ∑ n ∈ s, p n from rfl]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => hmulSum i s hi
    have hproj : IsStarProjection (A.subtype (S s)) := by
      constructor
      · change A.subtype (S s) * A.subtype (S s) = A.subtype (S s)
        rw [← map_mul, he]
      · change star (A.subtype (S s)) = A.subtype (S s)
        rw [← map_star, hs]
    exact ((A.subtype (S s)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hproj.norm_le (norm_nonneg v))
  have horth (v : H) (i j : ℕ) (hij : i ≠ j) :
      ⟪A.subtype (p i) v, A.subtype (p j) v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, hstar, ← mul_apply_eq_comp, ← map_mul, hzero i j hij, map_zero]
    simp
  have hsumm (v : H) : Summable (fun n => A.subtype (p n) v) := by
    refine OMA.Mo446865Aux.summable_of_orthogonal _ (‖v‖ ^ 2) (horth v) fun s => ?_
    rw [← OMA.Mo446865Aux.norm_sum_sq _ (horth v) s, ← hsum]
    have hb := hbound s v
    rw [one_mul] at hb
    nlinarith [norm_nonneg (A.subtype (S s) v), norm_nonneg v]
  let F : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' n, A.subtype (p n) v
      map_add' := by
        intro u v
        simp only [map_add]
        exact (hsumm u).tsum_add (hsumm v)
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply, map_smul]
        exact (hsumm v).tsum_const_smul c }
  have hlim (v : H) : Tendsto (fun k => A.subtype (S (Finset.range k)) v) atTop (𝓝 (F v)) := by
    change Tendsto _ _ (𝓝 (∑' n, A.subtype (p n) v))
    simpa only [hsum] using (hsumm v).hasSum.tendsto_sum_nat
  have hF (v : H) : ‖F v‖ ≤ 1 * ‖v‖ :=
    le_of_tendsto (hlim v).norm (Eventually.of_forall fun k => hbound (Finset.range k) v)
  let Q : H →L[ℂ] H := F.mkContinuous 1 hF
  let q : A := ⟨Q, hA (fun k => S (Finset.range k)) Q hlim⟩
  have hleft (a b : A) (R : ℕ → A)
      (hR : ∀ v : H, Tendsto (fun k => A.subtype (R k) v) atTop (𝓝 (A.subtype b v)))
      (he : ∀ᶠ k in atTop, a * S (Finset.range k) = R k) : a * q = b := by
    apply Subtype.ext
    change A.subtype (a * q) = A.subtype b
    apply ContinuousLinearMap.ext
    intro v
    change A.subtype a (F v) = A.subtype b v
    have h := ((A.subtype a).continuous.tendsto (F v)).comp (hlim v)
    have hb : Tendsto (fun k => A.subtype a (A.subtype (S (Finset.range k)) v))
        atTop (𝓝 (A.subtype b v)) := by
      refine (hR v).congr' ?_
      filter_upwards [he] with k hk
      rw [← mul_apply_eq_comp, ← map_mul, hk]
    exact tendsto_nhds_unique h hb
  have hpq (i : ℕ) : p i * q = p i :=
    hleft (p i) (p i) (fun _ => p i) (fun _ => tendsto_const_nhds)
      ((eventually_gt_atTop i).mono fun k hk =>
        hmulSum i (Finset.range k) (Finset.mem_range.mpr hk))
  have hPq : P * q = q := by
    refine hleft P q (fun k => S (Finset.range k)) hlim (Eventually.of_forall fun k => ?_)
    simp [S, Finset.mul_sum, hPp]
  have hqP : q = P := by
    apply sep
    intro x hx
    by_cases hu : x ∈ Γ T ⁻¹' (⋃ n, M n)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      have hv : Γ (p i) x = 1 := by
        rw [hpval i x hx, indicator_of_mem (s := Γ T ⁻¹' M i) hi]
      rw [hPval x hx, indicator_of_mem (s := Γ T ⁻¹' (⋃ n, M n)) hu]
      have he := congrArg (fun a : A => Γ a x) (hpq i)
      simpa only [map_mul, ContinuousMap.mul_apply, hv, one_mul] using he
    · have hv : Γ P x = 0 := by
        rw [hPval x hx, indicator_of_notMem (s := Γ T ⁻¹' (⋃ n, M n)) hu]
      have he := congrArg (fun a : A => Γ a x) hPq
      simpa only [map_mul, ContinuousMap.mul_apply, hv, zero_mul] using he.symm
  have hhas (v : H) : HasSum (fun n => A.subtype (μ (M n)) v) (A.subtype P v) := by
    rw [← hqP]
    exact (hsumm v).hasSum
  have huniq (R : H →L[ℂ] H)
      (hR : ∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
        atTop (𝓝 (R v))) : R = A.subtype P := by
    apply ContinuousLinearMap.ext
    intro v
    exact tendsto_nhds_unique (hR v) (hhas v).tendsto_sum_nat
  refine ⟨hhas, huniq, ?_⟩
  intro R hR
  have he : R = P := Subtype.ext (huniq (A.subtype R) hR)
  rw [he]
  exact ⟨K, hK, hKm, hKi⟩
