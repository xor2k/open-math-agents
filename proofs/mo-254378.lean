import OMAStatements.S_mo_254378
open OMA.S_mo_254378
open Set MeasureTheory Filter Topology

namespace OMA254378

noncomputable def weight (M C : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * M * |t|)^n / (n.factorial : ℝ) * C

lemma weight_nonneg {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (n : ℕ) (t : ℝ) :
    0 ≤ weight M C n t := by unfold weight; positivity

lemma weight_mono {M C s t : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h : |s| ≤ |t|) (n : ℕ) : weight M C n s ≤ weight M C n t := by
  unfold weight
  gcongr

lemma weight_sum (M C t : ℝ) : Summable (fun n => weight M C n t) :=
  (Real.summable_pow_div_factorial (2 * M * |t|)).mul_right C

lemma row_bound {a b u v M W : ℝ} (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hu : ‖u‖ ≤ W) (hv : ‖v‖ ≤ W) :
    ‖a*u+b*v‖ ≤ 2*M*W := by
  calc
    ‖a*u+b*v‖ ≤ ‖a*u‖ + ‖b*v‖ := norm_add_le _ _
    _ ≤ M*W + M*W := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha hu (norm_nonneg _) hM)
        (mul_le_mul hb hv (norm_nonneg _) hM)
    _ = _ := by ring

lemma integral_bound {f : ℝ → ℝ} {M C t : ℝ} (hf : Continuous f)
    (n : ℕ) (h : ∀ s ∈ uIcc 0 t, ‖f s‖ ≤ 2*M*weight M C n s) :
    ‖∫ s in 0..t, f s‖ ≤ weight M C (n+1) t := by
  let k := (2*M)^(n+1) / (n.factorial : ℝ) * C
  have he (s : ℝ) : 2*M*weight M C n s = k*|s|^n := by
    unfold weight k
    rw [mul_pow, pow_succ]
    ring
  have hcalc (q : ℝ) (hq : 0 ≤ q) :
      (∫ s in 0..q, k*s^n) = weight M C (n+1) q := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [weight, abs_of_nonneg hq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_pow, sub_zero, k]
    have hn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hz : (0 : ℝ) ^ (n + 1) = 0 := by simp
    rw [hz, sub_zero]
    field_simp
    <;> ring
  by_cases ht : 0 ≤ t
  · rw [uIcc_of_le ht] at h
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    rw [← hcalc t ht]
    refine intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro s hs
    simpa [he, abs_of_nonneg hs.1] using h s hs
  · have ht' : 0 ≤ -t := by linarith
    have hneg : (∫ s in 0.. -t, f (-s)) = -(∫ s in 0..t, f s) := by
      rw [intervalIntegral.integral_comp_neg]
      simp only [neg_neg, neg_zero]
      exact intervalIntegral.integral_symm (f := f) 0 t
    rw [← norm_neg (∫ s in 0..t, f s), ← hneg]
    refine (intervalIntegral.norm_integral_le_integral_norm ht').trans ?_
    have hwt : weight M C (n+1) (-t) = weight M C (n+1) t := by simp [weight]
    rw [← hwt, ← hcalc (-t) ht']
    refine intervalIntegral.integral_mono_on ht'
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro s hs
    have hmem : -s ∈ uIcc 0 t := by
      rw [uIcc_of_ge (le_of_not_ge ht)]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [he, abs_of_nonneg hs.1] using h (-s) hmem

lemma compact_bound {J X : Type*} [Finite J] [TopologicalSpace X]
    {D : Set X} (hD : IsCompact D) (f : J → X → ℝ)
    (hf : ∀ j, ContinuousOn (f j) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ D → ‖f j x‖ ≤ C := by
  classical
  letI := Fintype.ofFinite J
  choose c hc using fun j => hD.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max 0 (c j), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro j x hx
  exact (hc j x hx).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (f := fun j => max 0 (c j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ j)))

abbrev Path := I → ℝ → ℝ → ℝ
abbrev MatrixField := I → I → ℝ × ℝ → ℝ

def applyRow (W : MatrixField) (F : Field) (i : I) (z : ℝ × ℝ) : ℝ :=
  W i 0 z * F 0 z + W i 1 z * F 1 z

noncomputable def iter (P : Path) (W : MatrixField) (G : Trace) : ℕ → Field
  | 0, i, z => G i (P i (-z.1) z.2)
  | n+1, i, z => ∫ s in 0..z.1, applyRow W (iter P W G n) i (s,P i (s-z.1) z.2)

lemma row_cont {W : MatrixField} {F : Field}
    (hW : ∀ i j, Continuous (W i j)) (hF : ∀ i, Continuous (F i)) (i : I) :
    Continuous (applyRow W F i) := by unfold applyRow; fun_prop

lemma iter_cont {P : Path} {W : MatrixField} {G : Trace}
    (hP : ∀ i, Continuous (fun z : ℝ × ℝ => P i z.1 z.2))
    (hW : ∀ i j, Continuous (W i j)) (hG : ∀ i, Continuous (G i)) :
    ∀ n i, Continuous (iter P W G n i) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [iter]
    exact (hG i).comp ((hP i).comp (show Continuous (fun z : ℝ × ℝ => (-z.1,z.2)) by fun_prop))
  | succ n ih =>
    intro i
    simp only [iter]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_fst
    change Continuous (fun z : (ℝ × ℝ) × ℝ =>
      applyRow W (iter P W G n) i (z.2,P i (z.2-z.1.1) z.1.2))
    exact (row_cont hW ih i).comp (continuous_snd.prodMk
      ((hP i).comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.2-z.1.1,z.1.2)) by fun_prop)))

lemma iter_bound {P : Path} {W : MatrixField} {G : Trace} {M C : ℝ}
    (hP : ∀ i, Continuous (fun z : ℝ × ℝ => P i z.1 z.2))
    (hW : ∀ i j, Continuous (W i j)) (hG : ∀ i, Continuous (G i))
    (hM : 0 ≤ M) (hWB : ∀ i j z, ‖W i j z‖ ≤ M)
    (hGB : ∀ i x, ‖G i x‖ ≤ C) :
    ∀ n i z, ‖iter P W G n i z‖ ≤ weight M C n z.1 := by
  intro n
  induction n with
  | zero =>
    intro i z
    simpa [iter, weight] using hGB i (P i (-z.1) z.2)
  | succ n ih =>
    intro i z
    simp only [iter]
    have hc : Continuous (fun s : ℝ => (s,P i (s-z.1) z.2)) :=
      continuous_id.prodMk ((hP i).comp
        (show Continuous (fun s : ℝ => (s-z.1,z.2)) by fun_prop))
    refine integral_bound ((row_cont hW (iter_cont hP hW hG n) i).comp hc) n ?_
    intro s _
    exact row_bound hM (hWB i 0 _) (hWB i 1 _) (ih 0 _) (ih 1 _)

lemma abs_le_endpoint {s t : ℝ} (h : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  by_cases ht : 0 ≤ t
  · rw [uIcc_of_le ht] at h
    simpa [abs_of_nonneg h.1, abs_of_nonneg ht] using h.2
  · have ht' := le_of_not_ge ht
    rw [uIcc_of_ge ht'] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos ht']
    linarith [h.1]

lemma swap_integral_ordered {f : ℕ → ℝ → ℝ} {a b : ℝ} {q : ℕ → ℝ}
    (hab : a ≤ b) (hf : ∀ n, Continuous (f n)) (hq : Summable q)
    (hb : ∀ n s, s ∈ Icc a b → ‖f n s‖ ≤ q n) :
    (∑' n, ∫ s in a..b, f n s) = ∫ s in a..b, ∑' n, f n s := by
  simp only [intervalIntegral.integral_of_le hab]
  have hi (n : ℕ) : IntegrableOn (f n) (Ioc a b) := ((hf n).intervalIntegrable a b).1
  apply integral_tsum_of_summable_integral_norm hi
  refine (hq.mul_left ((volume : Measure ℝ).real (Ioc a b))).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro n
  calc
    (∫ s in Ioc a b, ‖f n s‖) ≤ ∫ _ in Ioc a b, q n :=
      setIntegral_mono_on (hi n).norm (integrableOn_const (measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun s hs => hb n s ⟨hs.1.le, hs.2⟩)
    _ = _ := by rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]; rfl

lemma swap_integral {f : ℕ → ℝ → ℝ} {t : ℝ} {q : ℕ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hq : Summable q)
    (hb : ∀ n s, s ∈ uIcc 0 t → ‖f n s‖ ≤ q n) :
    (∑' n, ∫ s in 0..t, f n s) = ∫ s in 0..t, ∑' n, f n s := by
  by_cases ht : 0 ≤ t
  · exact swap_integral_ordered ht hf hq (by simpa only [uIcc_of_le ht] using hb)
  · have ht' := le_of_not_ge ht
    have H := swap_integral_ordered ht' hf hq (by simpa only [uIcc_of_ge ht'] using hb)
    simp only [intervalIntegral.integral_symm t 0, tsum_neg]
    rw [H]

lemma sum_cont {F : ℕ → Field} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hc : ∀ n i, Continuous (F n i))
    (hb : ∀ n i z, ‖F n i z‖ ≤ weight M C n z.1) (i : I) :
    Continuous (fun z => ∑' n, F n i z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let R := |z.1| + 1
  let D := {w : ℝ × ℝ | |w.1| < R}
  have hD : IsOpen D := isOpen_lt (continuous_fst.abs) continuous_const
  have hz : z ∈ D := by change |z.1| < |z.1| + 1; linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply ContinuousOn.continuousAt _ (hD.mem_nhds hz)
  refine continuousOn_tsum (fun n => (hc n i).continuousOn) (weight_sum M C R) ?_
  intro n w hw
  exact (hb n i w).trans (weight_mono hM hC (by simpa [abs_of_nonneg hR] using hw.le) n)

lemma deriv_integral {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in 0..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma series_data {P : Path} {W : MatrixField} {G : Trace} {M C : ℝ}
    (hP : ∀ i, Continuous (fun z : ℝ × ℝ => P i z.1 z.2))
    (hzero : ∀ i x, P i 0 x = x)
    (hadd : ∀ i s t x, P i s (P i t x) = P i (s+t) x)
    (hW : ∀ i j, Continuous (W i j)) (hG : ∀ i, Continuous (G i))
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hWB : ∀ i j z, ‖W i j z‖ ≤ M)
    (hGB : ∀ i x, ‖G i x‖ ≤ C) :
    let F := iter P W G
    let S : Field := fun i z => ∑' n, F n i z
    (∀ n i z, ‖F n i z‖ ≤ weight M C n z.1) ∧
    (∀ i z, Summable (fun n => F n i z)) ∧
    (∀ i, Continuous (S i)) ∧
    (∀ i x, S i (0,x) = G i x) ∧
    (∀ i x t, HasDerivAt (fun s => S i (s,P i s x))
      (applyRow W S i (t,P i t x)) t) := by
  dsimp only
  let F := iter P W G
  let S : Field := fun i z => ∑' n, F n i z
  have hc : ∀ n i, Continuous (F n i) := iter_cont hP hW hG
  have hb : ∀ n i z, ‖F n i z‖ ≤ weight M C n z.1 := iter_bound hP hW hG hM hWB hGB
  have hs (i : I) (z : ℝ × ℝ) : Summable (fun n => F n i z) :=
    (weight_sum M C z.1).of_norm_bounded (fun n => hb n i z)
  have hS (i : I) : Continuous (S i) := sum_cont hM hC hc hb i
  change _ ∧ _ ∧ (∀ i, Continuous (S i)) ∧ _ ∧ _
  refine ⟨hb, hs, hS, ?_, ?_⟩
  · intro i x
    change (∑' n, F n i (0,x)) = _
    rw [(hs i (0,x)).tsum_eq_zero_add]
    simp [F, iter, hzero]
  · intro i x t
    let γ : ℝ → ℝ × ℝ := fun s => (s,P i s x)
    have hγ : Continuous γ := continuous_id.prodMk ((hP i).comp
      (show Continuous (fun s : ℝ => (s,x)) by fun_prop))
    have hEq (u : ℝ) : S i (γ u) = G i x +
        ∫ s in 0..u, applyRow W S i (γ s) := by
      change (∑' n, F n i (γ u)) = _
      rw [(hs i (γ u)).tsum_eq_zero_add]
      have hbase : F 0 i (γ u) = G i x := by simp [F, γ, iter, hadd, hzero]
      rw [hbase]
      congr 1
      have hsucc (n : ℕ) : F (n+1) i (γ u) =
          ∫ s in 0..u, applyRow W (F n) i (γ s) := by
        change (∫ s in 0..u, applyRow W (F n) i (s,P i (s-u) (P i u x))) = _
        simp [γ, hadd]
      simp only [hsucc]
      rw [swap_integral (f := fun n s => applyRow W (F n) i (γ s))
        (fun n => (row_cont hW (hc n) i).comp hγ)
        ((weight_sum M C u).mul_left (2*M)) (fun n s hsu =>
          (row_bound hM (hWB i 0 (γ s)) (hWB i 1 (γ s))
            (hb n 0 (γ s)) (hb n 1 (γ s))).trans
            (mul_le_mul_of_nonneg_left (weight_mono hM hC (abs_le_endpoint hsu) n)
              (by positivity)))]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [applyRow, S]
      rw [((hs 0 (γ s)).mul_left _).tsum_add ((hs 1 (γ s)).mul_left _),
        tsum_mul_left, tsum_mul_left]
    change HasDerivAt (fun s => S i (γ s)) (applyRow W S i (γ t)) t
    simp_rw [hEq]
    exact (deriv_integral ((row_cont hW hS i).comp hγ) t).const_add _

lemma clip_mem {l r : ℝ} (hlr : l ≤ r) (x : ℝ) : clip l r x ∈ Icc l r :=
  ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩

lemma clip_eq {l r x : ℝ} (hx : x ∈ Icc l r) : clip l r x = x := by
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

lemma clip_cont (l r : ℝ) : Continuous (clip l r) := by
  unfold clip
  fun_prop

lemma velo_cont (a p : ℝ) (i : I) : Continuous (velo a p i) := by
  unfold velo
  split <;> fun_prop

lemma flow_cont (a p : ℝ) (i : I) :
    Continuous (fun z : ℝ × ℝ => flow a p i z.1 z.2) := by
  unfold flow
  split <;> fun_prop

lemma flow_zero (a p : ℝ) (i : I) (x : ℝ) : flow a p i 0 x = x := by
  unfold flow
  split <;> simp <;> ring

lemma flow_add (a p : ℝ) (i : I) (s t x : ℝ) :
    flow a p i s (flow a p i t x) = flow a p i (s+t) x := by
  by_cases hi : i = 0
  · simp only [flow, if_pos hi, mul_add, Real.exp_add]
    ring
  · simp only [flow, if_neg hi, neg_add, Real.exp_add]
    ring

lemma flow_deriv (a p : ℝ) (i : I) (t x : ℝ) :
    HasDerivAt (fun s => flow a p i s x) (velo a p i (flow a p i t x)) t := by
  by_cases hi : i = 0
  · simp only [flow, velo, if_pos hi]
    have h : HasDerivAt (fun s : ℝ => Real.exp (-(1+a)*s)*x)
        ((Real.exp (-(1+a)*t) * (-(1+a))) * x) t :=
      by simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (-(1+a))).exp.mul_const x)
    rw [show -(1+a)*(Real.exp (-(1+a)*t)*x) =
      (Real.exp (-(1+a)*t) * (-(1+a))) * x by ring]
    exact h
  · simp only [flow, velo, if_neg hi]
    have h : HasDerivAt (fun s : ℝ => p+Real.exp (-s)*(x-p))
        ((Real.exp (-t) * (-1)) * (x-p)) t :=
      (((hasDerivAt_id t).neg.exp.mul_const (x-p)).const_add p)
    rw [show p-(p+Real.exp (-t)*(x-p)) =
      (Real.exp (-t) * (-1)) * (x-p) by ring]
    exact h

lemma term_iter (a p : ℝ) (A : Coeff) (G : Trace) (n : ℕ) :
    term a p A G n = iter (flow a p) (fun i j z => A i j z.2) G n := by
  induction n with
  | zero => funext i z; rcases z with ⟨t,x⟩; rfl
  | succ n ih =>
    funext i z
    rcases z with ⟨t,x⟩
    simp [term, iter, ih, row, applyRow]

lemma rational_cont {l r : ℝ} {b c d e : I → I → ℝ}
    (hd : ∀ i j x, x ∈ Icc l r → d i j*x+e i j ≠ 0) (i j : I) :
    ContinuousOn (rationalCoeff b c d e i j) (Icc l r) := by
  unfold rationalCoeff
  exact (Continuous.continuousOn (by fun_prop)).div
    (Continuous.continuousOn (by fun_prop)) (hd i j)

lemma char_chain {U : Field} {a p : ℝ} {i : I} {ξ t : ℝ}
    (h : DifferentiableAt ℝ (U i) (t,flow a p i t ξ)) :
    HasDerivAt (fun s => U i (s,flow a p i s ξ))
      (fderiv ℝ (U i) (t,flow a p i t ξ) (1,velo a p i (flow a p i t ξ))) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (flow_deriv a p i t ξ))

lemma mode_iter (B : Coeff) (v : I → ℝ) (n : ℕ) (i : I) (z : ℝ × ℝ) :
    iter (fun _ _ x => x) (fun i j z => B i j z.1) (fun i _ => v i) n i z =
      modeTerm B v n i z.1 := by
  induction n generalizing i z with
  | zero => rfl
  | succ n ih => simp [iter, applyRow, ih, modeTerm]

lemma uniqueness {a p : ℝ} {A : Coeff} {U S : Field} {M : ℝ}
    (hA : ∀ i j, Continuous (A i j)) (hM : 0 ≤ M)
    (hAB : ∀ i j x, ‖A i j x‖ ≤ M)
    (hU : ∀ i, Continuous (U i)) (hS : ∀ i, Continuous (S i))
    (hSD : ∀ i ξ t, HasDerivAt (fun s => S i (s,flow a p i s ξ))
      (row A S i (t,flow a p i t ξ)) t)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (htD : ∀ z ∈ D, 0 ≤ z.1)
    (hcl : ∀ z ∈ D, ∀ i s, s ∈ Icc 0 z.1 →
      (s,flow a p i (s-z.1) z.2) ∈ D)
    (hinit : ∀ i x, (0,x) ∈ D → U i (0,x) = S i (0,x))
    (hUD : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
      fderiv ℝ (U i) z (1,velo a p i z.2) = row A U i z) :
    ∀ i z, z ∈ D → U i z = S i z := by
  let W : Field := fun i z => U i z - S i z
  have hc (i : I) : Continuous (W i) := (hU i).sub (hS i)
  obtain ⟨C, hC, hB⟩ := compact_bound hD W (fun i => (hc i).continuousOn)
  have heq (i : I) (z : ℝ × ℝ) (hz : z ∈ D) :
      W i z = ∫ s in 0..z.1, row A W i (s,flow a p i (s-z.1) z.2) := by
    let ξ := flow a p i (-z.1) z.2
    let γ : ℝ → ℝ × ℝ := fun s => (s,flow a p i s ξ)
    have hγeq (s : ℝ) : γ s = (s,flow a p i (s-z.1) z.2) := by
      simp [γ, ξ, flow_add, sub_eq_add_neg]
    have hγmem (s : ℝ) (hs : s ∈ uIcc 0 z.1) : γ s ∈ D := by
      rw [hγeq]
      exact hcl z hz i s (by simpa only [uIcc_of_le (htD z hz)] using hs)
    have hγ : Continuous γ := continuous_id.prodMk ((flow_cont a p i).comp
      (show Continuous (fun s : ℝ => (s,ξ)) by fun_prop))
    have hr : Continuous (fun s => row A W i (γ s)) :=
      (row_cont (W := fun i j z => A i j z.2) (fun i j => (hA i j).comp continuous_snd)
        hc i).comp hγ
    have hd (s : ℝ) (hs : s ∈ uIcc 0 z.1) :
        HasDerivAt (fun u => W i (γ u)) (row A W i (γ s)) s := by
      obtain ⟨hd, he⟩ := hUD (γ s) (hγmem s hs) i
      have hh := char_chain (a := a) (p := p) (ξ := ξ) hd
      change fderiv ℝ (U i) (s,flow a p i s ξ)
        (1,velo a p i (flow a p i s ξ)) = _ at he
      rw [he] at hh
      have hrow : row A W i (γ s) = row A U i (γ s) - row A S i (γ s) := by
        unfold row W
        ring
      rw [hrow]
      exact hh.sub (hSD i ξ s)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hr.intervalIntegrable _ _)
    have ht : γ z.1 = z := by rw [hγeq, sub_self, flow_zero]
    have h0 : W i (γ 0) = 0 := by
      have hm := hγmem 0 (left_mem_uIcc : 0 ∈ uIcc 0 z.1)
      change (0,flow a p i 0 ξ) ∈ D at hm
      exact sub_eq_zero.mpr (hinit i _ hm)
    rw [ht, h0, sub_zero] at H
    simpa only [hγeq] using H.symm
  have hb (n : ℕ) : ∀ i z, z ∈ D → ‖W i z‖ ≤ weight M C n z.1 := by
    induction n with
    | zero => simpa [weight] using hB
    | succ n ih =>
      intro i z hz
      rw [heq i z hz]
      have hp : Continuous (fun s : ℝ => (s, flow a p i (s-z.1) z.2)) :=
        continuous_id.prodMk ((flow_cont a p i).comp
          (show Continuous (fun s : ℝ => (s-z.1,z.2)) by fun_prop))
      have hr : Continuous (fun s => row A W i (s,flow a p i (s-z.1) z.2)) :=
        (row_cont (W := fun i j z => A i j z.2)
          (fun i j => (hA i j).comp continuous_snd) hc i).comp hp
      refine integral_bound hr n ?_
      intro s hs
      have hm := hcl z hz i s (by simpa only [uIcc_of_le (htD z hz)] using hs)
      exact row_bound hM (hAB i 0 _) (hAB i 1 _) (ih 0 _ hm) (ih 1 _ hm)
  intro i z hz
  have H := le_of_tendsto ((weight_sum M C z.1).tendsto_atTop_zero.neg.add_const ‖W i z‖)
    (Eventually.of_forall (fun n => show -weight M C n z.1 + ‖W i z‖ ≤ 0 by
      linarith [hb n i z hz]))
  have hzero : ‖W i z‖ = 0 := le_antisymm (by simpa using H) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

lemma mode_data (B : Coeff) (v : I → ℝ)
    (hB : ∀ i j, Continuous (B i j)) {M : ℝ} (hM : 0 ≤ M)
    (hBM : ∀ i j s, ‖B i j s‖ ≤ M) :
    let H : I → ℝ → ℝ := fun i s => ∑' n, modeTerm B v n i s
    (∀ i s, Summable (fun n => modeTerm B v n i s)) ∧
    (∀ i, H i 0 = v i) ∧
    (∀ i s, HasDerivAt (H i) (B i 0 s * H 0 s + B i 1 s * H 1 s) s) := by
  let C := ‖v 0‖ + ‖v 1‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv (i : I) (x : ℝ) : ‖v i‖ ≤ C := by
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨_, hs, _, hz, hd⟩ :=
    series_data (P := fun _ _ x => x) (W := fun i j z => B i j z.1)
      (G := fun i _ => v i) (fun _ => continuous_snd) (by intros; rfl)
      (by intros; rfl) (fun i j => (hB i j).comp continuous_fst)
      (fun _ => continuous_const) hM hC (fun i j z => hBM i j z.1) hv
  dsimp only
  refine ⟨fun i s => ?_, fun i => ?_, fun i s => ?_⟩
  · simpa only [mode_iter] using hs i (s,0)
  · simpa only [mode_iter] using hz i 0
  · simpa only [applyRow, mode_iter] using hd i 0 s

lemma mode_equation (a p l r σ ξ : ℝ) (A : Coeff) (v : I → ℝ)
    (hlr : l ≤ r) (hA : ∀ i j, ContinuousOn (A i j) (Icc l r))
    (hvel : ∀ i x, x ∈ Icc l r → velo a p i x ≠ 0) :
    let B : Coeff := fun i j s =>
      (A i j (clip l r (ξ+s)) - (if i=j then σ else 0)) /
        velo a p i (clip l r (ξ+s))
    let V : Field := fun i z => Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ)
    (∀ i x, Summable (fun n => modeTerm B v n i (x-ξ))) ∧
    (∀ i, V i (0,ξ) = v i) ∧
    (∀ i t x, x ∈ Icc l r → DifferentiableAt ℝ (V i) (t,x) ∧
        fderiv ℝ (V i) (t,x) (1,velo a p i x) = row A V i (t,x)) := by
  dsimp only
  let R : Coeff := fun i j x => (A i j x - (if i=j then σ else 0)) / velo a p i x
  let B : Coeff := fun i j s => R i j (clip l r (ξ+s))
  let H : I → ℝ → ℝ := fun i s => ∑' n, modeTerm B v n i s
  let V : Field := fun i z => Real.exp (σ*z.1) * H i (z.2-ξ)
  have hc (i j : I) : ContinuousOn (R i j) (Icc l r) :=
    ((hA i j).sub continuousOn_const).div (velo_cont a p i).continuousOn (hvel i)
  have hB (i j : I) : Continuous (B i j) :=
    (hc i j).comp_continuous ((clip_cont l r).comp
      (show Continuous (fun s : ℝ => ξ+s) by fun_prop)) (fun s => clip_mem hlr _)
  obtain ⟨M, hM, hm⟩ := compact_bound (J := I × I) isCompact_Icc
    (fun ij => R ij.1 ij.2) (fun ij => hc ij.1 ij.2)
  obtain ⟨hs, hz, hd⟩ := mode_data B v hB hM
    (fun i j s => hm (i,j) _ (clip_mem hlr _))
  change _ ∧ (∀ i, V i (0,ξ) = v i) ∧ _
  refine ⟨fun i x => hs i (x-ξ), fun i => ?_, ?_⟩
  · simp [V, H, hz]
  · intro i t x hx
    change DifferentiableAt ℝ (V i) (t,x) ∧
      fderiv ℝ (V i) (t,x) (1,velo a p i x) = row A V i (t,x)
    have hdiff : DifferentiableAt ℝ (V i) (t,x) := by
      have hsp : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2 - ξ) (t,x) :=
        differentiableAt_snd.sub_const ξ
      have hsp' : DifferentiableAt ℝ (H i ∘ fun z : ℝ × ℝ => z.2 - ξ) (t,x) :=
        (hd i (x-ξ)).differentiableAt.comp (t,x) hsp
      unfold V
      exact ((differentiableAt_fst.const_mul σ).exp).mul hsp'
    refine ⟨hdiff, ?_⟩
    let k := velo a p i x
    let γ : ℝ → ℝ × ℝ := fun s => (t+s,x+k*s)
    have hγ : HasDerivAt γ (1,k) 0 := by
      simpa only [γ, id_eq, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (((hasDerivAt_id (0 : ℝ)).const_mul k).const_add x)
    have hγ0 : γ 0 = (t,x) := by simp [γ]
    have hlin : HasFDerivAt (V i) (fderiv ℝ (V i) (t,x)) (γ 0) := by
      rw [hγ0]
      exact hdiff.hasFDerivAt
    have hchain := hlin.comp_hasDerivAt 0 hγ
    let L := B i 0 (x-ξ)*H 0 (x-ξ) + B i 1 (x-ξ)*H 1 (x-ξ)
    have hleft : HasDerivAt (fun s : ℝ => Real.exp (σ*(t+s))) (Real.exp (σ*t)*σ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add t).const_mul σ).exp
    have hright : HasDerivAt (fun s : ℝ => H i (x+k*s-ξ)) (L*k) 0 := by
      have hh : HasDerivAt (fun s : ℝ => x+k*s-ξ) k 0 := by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id (0 : ℝ)).const_mul k).const_add x).sub_const ξ
      have h := hd i (x-ξ)
      have h' : HasDerivAt (H i) L ((fun s : ℝ => x+k*s-ξ) 0) := by
        simpa [L, H] using h
      exact h'.comp 0 hh
    have hprod : HasDerivAt (V i ∘ γ)
        ((Real.exp (σ*t)*σ)*H i (x-ξ) + Real.exp (σ*t)*(L*k)) 0 := by
      simpa [V, γ, Function.comp_def, Pi.mul_def] using hleft.mul hright
    rw [hchain.unique hprod]
    have hcancel (j : I) : B i j (x-ξ)*k = A i j x - (if i=j then σ else 0) := by
      dsimp [B, R, k]
      rw [show ξ+(x-ξ) = x by ring, clip_eq hx]
      exact div_mul_cancel₀ _ (hvel i x hx)
    have hrel : L*k + σ*H i (x-ξ) =
        A i 0 x * H 0 (x-ξ) + A i 1 x * H 1 (x-ξ) := by
      unfold L
      rw [show (B i 0 (x-ξ)*H 0 (x-ξ) + B i 1 (x-ξ)*H 1 (x-ξ))*k =
          (B i 0 (x-ξ)*k)*H 0 (x-ξ) + (B i 1 (x-ξ)*k)*H 1 (x-ξ) by ring,
        hcancel, hcancel]
      fin_cases i <;> norm_num <;> ring
    calc
      _ = Real.exp (σ*t)*(L*k + σ*H i (x-ξ)) := by ring
      _ = _ := by rw [hrel]; unfold row V; dsimp; ring

end OMA254378

open OMA254378

theorem OMA.solution : type_of% @OMA.S_mo_254378.main := by
  intro a p l r b c d e g hlr hpoles hg
  dsimp only
  let A₀ := rationalCoeff b c d e
  let A : Coeff := fun i j x => A₀ i j (clip l r x)
  let G : Trace := fun i x => g i (clip l r x)
  let S := series a p A G
  have hc (i j : I) : ContinuousOn (A₀ i j) (Icc l r) := rational_cont hpoles i j
  have hA (i j : I) : Continuous (A i j) :=
    (hc i j).comp_continuous (clip_cont l r) (clip_mem hlr)
  have hG (i : I) : Continuous (G i) :=
    (hg i).comp_continuous (clip_cont l r) (clip_mem hlr)
  obtain ⟨M, hM, hMb⟩ := compact_bound (J := I × I) isCompact_Icc
    (fun ij => A₀ ij.1 ij.2) (fun ij => hc ij.1 ij.2)
  obtain ⟨C, hC, hCb⟩ := compact_bound isCompact_Icc g hg
  have hAB (i j : I) (x : ℝ) : ‖A i j x‖ ≤ M := hMb (i,j) _ (clip_mem hlr x)
  have hGB (i : I) (x : ℝ) : ‖G i x‖ ≤ C := hCb i _ (clip_mem hlr x)
  obtain ⟨hb, hs, hS, h0, hd⟩ := series_data (P := flow a p)
    (W := fun i j z => A i j z.2) (G := G) (flow_cont a p) (flow_zero a p)
    (flow_add a p) (fun i j => (hA i j).comp continuous_snd) hG hM hC
    (fun i j z => hAB i j z.2) hGB
  simp only [← term_iter] at hb hs hS h0 hd
  have hcont (i : I) : Continuous (S i) := hS i
  have hinit (i : I) (x : ℝ) : S i (0,x) = G i x := h0 i x
  have hderiv (i : I) (ξ t : ℝ) :
      HasDerivAt (fun s => S i (s,flow a p i s ξ))
        (row A S i (t,flow a p i t ξ)) t := hd i ξ t
  have hrow (U : Field) (i : I) (z : ℝ × ℝ) (hz : z.2 ∈ Icc l r) :
      row A U i z = row A₀ U i z := by simp [row, A, clip_eq hz]
  refine ⟨⟨2*M, C, by positivity, hC, fun n i t x => hb n i (t,x)⟩,
    hs, hcont, hinit, hderiv, ?_, ?_, ?_⟩
  · intro i t x hx hf
    let ξ := flow a p i (-t) x
    have hξ : flow a p i t ξ = x := by simp [ξ, flow_add, flow_zero]
    have hf' : DifferentiableAt ℝ (S i) (t,flow a p i t ξ) := by rwa [hξ]
    have hh := (char_chain hf').unique (hderiv i ξ t)
    rw [hξ, hrow S i (t,x) hx] at hh
    exact hh
  · intro D hD hregion hcl U hU hU0 hUD
    apply uniqueness hA hM hAB hU hcont hderiv hD (fun z hz => (hregion z hz).1) hcl
    · intro i x hx
      rw [hU0 i x hx, hinit]
      exact (congrArg (g i) (clip_eq (hregion (0,x) hx).2)).symm
    · intro z hz i
      rw [hrow U i z (hregion z hz).2]
      exact hUD z hz i
  · intro σ ξ v hξ hvel
    exact mode_equation a p l r σ ξ A₀ v hlr hc hvel
