import OMAStatements.S_arxiv_2311_02464

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2311_02464

namespace RenewalExample

noncomputable section

def ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure ν := by
  rw [isProbabilityMeasure_iff, ν, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

abbrev Ω := ℕ → ℝ

def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

lemma coord (i : ℕ) : MeasurePreserving (fun ω : Ω => ω i) μ ν :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i

abbrev H : Set ℝ := Ioc (0 : ℝ) (1 / 2)

lemma mH : MeasurableSet H := measurableSet_Ioc

lemma half : ν H = ENNReal.ofReal (1 / 2) := by
  have hs : H ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc le_rfl (by norm_num)
  rw [ν, Measure.restrict_apply mH, inter_eq_left.mpr hs, H, Real.volume_Ioc, sub_zero]

def step (n u : ℝ) : ℝ := if u ∈ H then 3 / (2*n) else 1 / (2*n)

lemma mstep (n : ℝ) : Measurable (step n) :=
  Measurable.ite mH measurable_const measurable_const

def θ (n : ℝ) (i : ℕ) (ω : Ω) : ℝ := step n (ω i)

lemma mθ (n : ℝ) (i : ℕ) : Measurable (θ n i) :=
  (mstep n).comp (coord i).measurable

lemma indep (n : ℝ) : iIndepFun (θ n) μ :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => step n) (fun _ => mstep n)

lemma law (n : ℝ) (i : ℕ) : μ.map (θ n i) = ν.map (step n) := by
  change μ.map (step n ∘ fun ω : Ω => ω i) = _
  rw [← Measure.map_map (mstep n) (coord i).measurable, (coord i).map_eq]

lemma mean (n : ℝ) (i : ℕ) : ∫ ω, θ n i ω ∂μ = 1 / n := by
  change ∫ ω : Ω, step n (ω i) ∂μ = _
  rw [← integral_map (coord i).measurable.aemeasurable (mstep n).aestronglyMeasurable,
    (coord i).map_eq]
  change ∫ u, H.piecewise (fun _ => 3 / (2*n)) (fun _ => 1 / (2*n)) u ∂ν = _
  have hh : ν.real H = 1 / 2 := by rw [Measure.real, half, ENNReal.toReal_ofReal (by norm_num)]
  rw [integral_piecewise mH (integrable_const _).integrableOn (integrable_const _).integrableOn,
      setIntegral_const, setIntegral_const, measureReal_compl mH, probReal_univ, hh]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

lemma bounds {n : ℝ} (hn : 0 < n) (i : ℕ) (ω : Ω) :
    1 / (2*n) ≤ θ n i ω ∧ θ n i ω ≤ 2 / n := by
  unfold θ step
  split <;> constructor <;> field_simp <;> norm_num

lemma increasing {n : ℝ} (hn : 0 < n) (ω : Ω) :
    Monotone (fun j => arrival (θ n) j ω) := by
  apply monotone_nat_of_le_succ
  intro j
  simp only [arrival, Finset.sum_range_succ, le_add_iff_nonneg_right]
  exact le_trans (by positivity) (bounds hn j ω).1

lemma count {n : ℝ} (hn : 2 ≤ n) :
    ∃ M : Ω → ℕ, Measurable M ∧ ∀ ω, 0 < M ω ∧
      arrival (θ n) (M ω) ω ≤ 1 ∧ 1 < arrival (θ n) (M ω + 1) ω := by
  have hn' : 0 < n := by linarith
  have ex (ω : Ω) : ∃ j : ℕ, 1 < arrival (θ n) (j + 1) ω := by
    obtain ⟨j, hj⟩ := exists_nat_gt (2*n)
    refine ⟨j, ?_⟩
    calc
      1 < (j : ℝ) * (1 / (2*n)) := by field_simp; linarith
      _ = ∑ _i ∈ Finset.range j, 1 / (2*n) := by simp [nsmul_eq_mul]
      _ ≤ arrival (θ n) j ω := Finset.sum_le_sum fun i _ => (bounds hn' i ω).1
      _ ≤ _ := increasing hn' ω (Nat.le_succ j)
  let M := fun ω => Nat.find (ex ω)
  refine ⟨M, measurable_find ex ?_, fun ω => ?_⟩
  · intro j
    apply measurableSet_lt measurable_const
    exact Finset.measurable_sum _ fun i _ => mθ n i
  · have hnext : 1 < arrival (θ n) (M ω + 1) ω := Nat.find_spec (ex ω)
    have hpos : 0 < M ω := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hnext
      simp [arrival] at hnext
      exact hnext.not_ge ((bounds hn' 0 ω).2.trans ((div_le_one hn').mpr hn))
    refine ⟨hpos, ?_, hnext⟩
    have hprev : ¬ 1 < arrival (θ n) (M ω - 1 + 1) ω :=
      Nat.find_min (ex ω) (show M ω - 1 < M ω by omega)
    rw [Nat.sub_add_cancel hpos] at hprev
    exact le_of_not_gt hprev

def target (k i : ℕ) : Set ℝ := if i < k then H else Hᶜ

lemma mt (k i : ℕ) : MeasurableSet (target k i) := by
  unfold target
  split
  · exact mH
  · exact mH.compl

lemma target_mass (k i : ℕ) : ν.real (target k i) = 1 / 2 := by
  have hh : ν.real H = 1 / 2 := by rw [Measure.real, half, ENNReal.toReal_ofReal (by norm_num)]
  unfold target
  split
  · exact hh
  · rw [measureReal_compl mH, probReal_univ, hh]
    norm_num

def E (k : ℕ) : Set Ω := Set.pi (Finset.range (2*k) : Set ℕ) (target k)

lemma mE (k : ℕ) : MeasurableSet (E k) :=
  MeasurableSet.pi (Finset.range (2*k)).countable_toSet fun i _ => mt k i

def p (k : ℕ) : ℝ := (1/2 : ℝ) ^ (2*k)

lemma pp (k : ℕ) : 0 < p k := by unfold p; positivity

lemma mass (k : ℕ) : μ.real (E k) = p k := by
  rw [Measure.real, μ, E, Measure.infinitePi_pi _ (fun i _ => mt k i), ENNReal.toReal_prod]
  change ∏ i ∈ Finset.range (2*k), ν.real (target k i) = _
  simp [target_mass, p]

lemma joint (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real (E k ∩ {ω | ω (2*k) ∈ s}) = ν.real s * p k := by
  let t : ℕ → Set ℝ := fun i => if i = 2*k then s else target k i
  have ht (i : ℕ) : MeasurableSet (t i) := by
    unfold t
    split
    · exact hs
    · exact mt k i
  have heq : E k ∩ {ω | ω (2*k) ∈ s} = Set.pi (Finset.range (2*k+1) : Set ℕ) t := by
    ext ω
    constructor
    · rintro ⟨he, hw⟩ i hi
      have hi' : i < 2*k+1 := Finset.mem_range.mp hi
      by_cases h : i = 2*k
      · subst i
        simpa [t] using (show ω (2*k) ∈ s from hw)
      · rw [show t i = target k i from if_neg h]
        exact he i (Finset.mem_range.mpr (by omega))
    · intro hw
      constructor
      · intro i hi
        have hi' : i < 2*k := Finset.mem_range.mp hi
        have hi'' := hw i (Finset.mem_range.mpr (by omega))
        rwa [show t i = target k i from if_neg hi'.ne] at hi''
      · have hx := hw (2*k) (Finset.mem_range.mpr (by omega))
        simpa [t] using hx
  rw [heq, Measure.real, μ, Measure.infinitePi_pi _ (fun i _ => ht i), ENNReal.toReal_prod,
    Finset.prod_range_succ, mul_comm]
  have hprod : ∏ i ∈ Finset.range (2*k), ν.real (t i) = p k := by
    calc
      _ = ∏ _i ∈ Finset.range (2*k), (1/2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [show t i = target k i from if_neg (Finset.mem_range.mp hi).ne, target_mass]
      _ = _ := by simp [p]
  change ν.real (t (2*k)) * (∏ i ∈ Finset.range (2*k), ν.real (t i)) = _
  rw [hprod, show t (2*k) = s from if_pos rfl]

lemma location {k : ℕ} (hk : 0 < k) {ω : Ω} (he : ω ∈ E k)
    {m : ℕ} (hm : 1 < arrival (θ (2*k)) (m+1) ω) :
    3/4 ≤ arrival (θ (2*k)) ((m-1)/2+1) ω := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have first : arrival (θ (2*k)) k ω = 3/4 := by
    unfold arrival
    calc
      _ = ∑ _i ∈ Finset.range k, (3 : ℝ) / (2*(2*k)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := Finset.mem_range.mp hi
        have hi' := he i (Finset.mem_range.mpr (by omega))
        rw [target, if_pos h] at hi'
        exact if_pos hi'
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; norm_num
  have total : arrival (θ (2*k)) (2*k) ω = 1 := by
    rw [two_mul k, arrival, Finset.sum_range_add]
    change arrival (θ (2*k)) k ω + _ = _
    have last : ∑ i ∈ Finset.range k, θ (2*k) (k+i) ω =
        ∑ _i ∈ Finset.range k, (1 : ℝ) / (2*(2*k)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have hi' := he (k+i) (Finset.mem_range.mpr (by omega))
      rw [target, if_neg (by omega : ¬ k+i < k)] at hi'
      exact if_neg hi'
    rw [first, last, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have mono := increasing (show (0 : ℝ) < 2*k by positivity) ω
  have hmk : 2*k < m+1 := by
    by_contra! h
    exact hm.not_ge ((mono h).trans total.le)
  exact first.ge.trans (mono (by omega : k ≤ (m-1)/2+1))

def U (x : ℝ) : ℝ := if x ∈ Ioc (0 : ℝ) 1 then x else 1

lemma mU : Measurable U := Measurable.ite measurableSet_Ioc measurable_id measurable_const

lemma U_mem (x : ℝ) : U x ∈ Ioc (0 : ℝ) 1 := by
  unfold U
  split
  · assumption
  · exact ⟨one_pos, le_rfl⟩

lemma U_bound {a b : ℝ} (hab : a ≤ b) : ν.real (U ⁻¹' Ioc a b) ≤ b - a := by
  have hsub : (U ⁻¹' Ioc a b) ∩ Ioc (0 : ℝ) 1 ⊆ Ioc a b := by
    rintro x ⟨hx, hx'⟩
    change U x ∈ Ioc a b at hx
    rwa [U, if_pos hx'] at hx
  rw [Measure.real, ν, Measure.restrict_apply (measurableSet_Ioc.preimage mU)]
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hab)
    ((measure_mono hsub).trans_eq Real.volume_Ioc)

open scoped Classical

def Y (k : ℕ) (ω : Ω) : ℝ :=
  if ω ∈ E k then U (ω (2*k)) - 1 else 5 + U (ω (2*k)) / p k

lemma mY (k : ℕ) : Measurable (Y k) := by
  have hu := mU.comp (coord (2*k)).measurable
  exact Measurable.ite (mE k) (hu.sub measurable_const)
    (measurable_const.add (hu.div_const _))

lemma density (k : ℕ) (u v : ℝ) (huv : u ≤ v) :
    μ.real {ω | Y k ω ∈ Ioc u v} ≤ (2 * p k) * (v-u) := by
  have hp := pp k
  let s := U ⁻¹' Ioc (u+1) (v+1)
  let t := U ⁻¹' Ioc ((u-5)*p k) ((v-5)*p k)
  have hsub : {ω | Y k ω ∈ Ioc u v} ⊆
      (E k ∩ {ω | ω (2*k) ∈ s}) ∪ {ω | ω (2*k) ∈ t} := by
    intro ω hw
    change Y k ω ∈ Ioc u v at hw
    unfold Y at hw
    split at hw
    · refine Or.inl ⟨by assumption, ?_⟩
      change U (ω (2*k)) ∈ Ioc (u+1) (v+1)
      constructor <;> linarith [hw.1, hw.2]
    · apply Or.inr
      change U (ω (2*k)) ∈ Ioc ((u-5)*p k) ((v-5)*p k)
      exact ⟨(lt_div_iff₀ hp).mp (by linarith [hw.1]), (div_le_iff₀ hp).mp (by linarith [hw.2])⟩
  have ht : μ.real {ω | ω (2*k) ∈ t} = ν.real t :=
    (coord (2*k)).measureReal_preimage (measurableSet_Ioc.preimage mU).nullMeasurableSet
  have h1 : ν.real s ≤ v+1-(u+1) := U_bound (by linarith)
  have h2 : ν.real t ≤ (v-5)*p k - (u-5)*p k :=
    U_bound (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [joint k (measurableSet_Ioc.preimage mU), ht]
  exact (add_le_add (mul_le_mul_of_nonneg_right h1 hp.le) h2).trans_eq (by ring)

def X (k : ℕ) (z : ℝ × Ω) : ℝ := Y k z.2 + 8 * (z.1 - 1/2)

lemma mX (k : ℕ) : Measurable (X k) :=
  ((mY k).comp measurable_snd).add (measurable_const.mul (measurable_fst.sub measurable_const))

lemma bounded (k : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (ω : Ω) :
    |X k (r,ω)| ≤ 10 + 1 / p k := by
  have hp := pp k
  have hu := U_mem (ω (2*k))
  have hl := div_pos hu.1 hp
  have hh := div_le_div_of_nonneg_right hu.2 hp.le
  simp only [X, Y, abs_le]
  split <;> constructor <;> linarith [hr.1, hr.2, hu.1, hu.2]

lemma lip (k : ℕ) (r t : ℝ) (ω : Ω) :
    |X k (r,ω) - X k (t,ω)| ≤ 8 * |r-t| := by
  have h : X k (r,ω) - X k (t,ω) = 8 * (r-t) := by simp only [X]; ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]

lemma middle (k : ℕ) : cdf μ (fun ω => X k (1/2,ω)) 0 = p k := by
  have h : {ω | X k (1/2,ω) ≤ 0} = E k := by
    ext ω
    have hu := U_mem (ω (2*k))
    simp only [mem_ofPred, X, sub_self, mul_zero, add_zero, Y]
    split
    · exact iff_of_true (by linarith [hu.2]) (by assumption)
    · exact iff_of_false (by linarith [div_pos hu.1 (pp k)]) (by assumption)
  rw [OMA.S_arxiv_2311_02464.cdf, h, mass]

lemma sample {k : ℕ} (hk : 0 < k) (M : Ω → ℕ)
    (hm : ∀ ω, 1 < arrival (θ (2*k)) (M ω+1) ω) :
    cdf μ (fun ω => X k (arrival (θ (2*k)) ((M ω-1)/2+1) ω,ω)) 0 = 0 := by
  have h : {ω | X k (arrival (θ (2*k)) ((M ω-1)/2+1) ω,ω) ≤ 0} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω
    have hu := U_mem (ω (2*k))
    simp only [mem_ofPred, not_le, X, Y]
    split
    · next he => linarith [hu.1, location hk he (hm ω)]
    · have hpos : (0 : ℝ) < 2*k := by positivity
      have h0 : 0 ≤ arrival (θ (2*k)) ((M ω-1)/2+1) ω := by
        simpa [arrival] using increasing hpos ω (Nat.zero_le ((M ω-1)/2+1))
      linarith [div_pos hu.1 (pp k)]
  rw [OMA.S_arxiv_2311_02464.cdf, h, measureReal_empty]

lemma small {C n : ℝ} (hc : 0 ≤ C) (hn : 20000 + 2*C ≤ n) :
    8 * (2/n) * Real.sqrt ((n+1)/4+C) ≤ 1/8 := by
  have hn' : 0 < n := by linarith
  have hs : Real.sqrt ((n+1)/4+C) ≤ n / 128 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right (show 20000 ≤ n by linarith) hn'.le]
  calc
    _ ≤ 8 * (2/n) * (n/128) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp; norm_num

lemma violation {A q : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 1/8) (hq : 0 < q) (hq' : q ≤ 1) :
    A^2 / (1/q)^2 + 2 * (2*q) * A < q := by
  have hsq : A^2 ≤ 1/64 := by nlinarith
  have hq2 : q^2 ≤ q := by nlinarith
  rw [div_pow, one_pow, one_div, div_inv_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg q),
    mul_le_mul_of_nonneg_left ha' hq.le]

end
end RenewalExample

open RenewalExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_02464.main) := by
  rintro ⟨C, hc, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (10000 + C)
  have hk' : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  let n : ℝ := 2*k
  have hn : 20000 + 2*C ≤ n := by unfold n; linarith
  have hn' : 0 < n := by linarith
  obtain ⟨M, hM, spec⟩ := count (n := n) (by linarith)
  have hp := pp k
  have hd : ∀ u v : ℝ, u ≤ v →
      μ.real {ω | X k (1/2,ω) ∈ Ioc u v} ≤ 2*p k * (v-u) := by
    intro u v huv
    simpa only [X, sub_self, mul_zero, add_zero] using density k u v huv
  have hb := h Ω μ n 8 (2*p k) (10 + 1/p k) (θ n) M (X k)
    hn' (by norm_num) (by positivity) (by positivity)
    (mθ n) (indep n) (fun i => (law n i).trans (law n 0).symm) (mean n)
    (fun i ω => ⟨lt_of_lt_of_le (by positivity) (bounds hn' i ω).1, (bounds hn' i ω).2⟩)
    hM spec (mX k) (bounded k) (fun r _ t _ => lip k r t) hd 0 (1/p k) (by positivity)
  have hz := sample hk' M (fun ω => (spec ω).2.2)
  dsimp only [n] at hb
  rw [middle, hz, sub_zero, abs_of_pos hp] at hb
  exact (violation (by positivity) (small hc hn) hp
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).not_ge hb
