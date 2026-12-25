import OMAStatements.S_mo_165477

noncomputable section
open OMA.S_mo_165477
open Finset MeasureTheory
open scoped Classical
namespace TVS
variable {n m : ℕ}
theorem mass_nn (q : Dist n) (x : Obs n m) : 0 ≤ mass q x :=
  prod_nonneg fun _ _ => q.property.1 _


/-- Separation from the target orthant gives a nonnegative prior. -/
theorem prior_sep {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (hc : Convex ℝ S)
    (hk : IsCompact S) (c : ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      ∃ v ∈ S, (∑ i, w i * c) ≤ ∑ i, w i * v i) :
    ∃ v ∈ S, ∀ i, c ≤ v i := by
  classical
  by_contra hn
  let d : ι → ℝ := fun _ => c
  have hd : Disjoint S (Set.Ici d) :=
    Set.disjoint_left.mpr fun x hx hx' => hn ⟨x, hx, hx'⟩
  obtain ⟨f, a, b, ha, hab, hb⟩ :=
    geometric_hahn_banach_compact_closed hc hk (convex_Ici d) isClosed_Ici hd
  have hbd : b < f d := hb d Set.self_mem_Ici
  let E : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  let w : ι → ℝ := fun i => f (E i)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_contra! hi
    let t := (b - f d) / w i
    have ht : 0 ≤ t := (div_pos_of_neg_of_neg (sub_neg.mpr hbd) hi).le
    have hmem : d + t • E i ∈ Set.Ici d := by
      intro j
      change d j ≤ d j + t * E i j
      exact le_add_of_nonneg_right (mul_nonneg ht (by unfold E; split <;> norm_num))
    have hlt := hb _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    change b < f d + (b - f d) / w i * w i at hlt
    rw [div_mul_cancel₀ _ hi.ne] at hlt
    linarith only [hlt]
  have dot (v : ι → ℝ) : (∑ i, w i * v i) = f v := by
    have hv : (∑ i, v i • E i) = v := by
      ext j
      simp [Finset.sum_apply, E]
    calc
      _ = f (∑ i, v i • E i) := by simp [map_sum, map_smul, w, mul_comm]
      _ = f v := congrArg f hv
  obtain ⟨v, hv, hle⟩ := h w hw
  change (∑ i, w i * d i) ≤ ∑ i, w i * v i at hle
  rw [dot, dot] at hle
  exact (not_lt_of_ge hle) (((ha v hv).trans hab).trans hbd)

theorem closed_win {X : Type} [Fintype X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (A : Set I) (hA : IsClosed A) (c : ℝ) :
    IsClosed {μ : X → ProbabilityMeasure I | c ≤ ∑ x, a x * ((μ x : Measure I).real A)} := by
  have hu (x : X) :
      UpperSemicontinuous (fun μ : X → ProbabilityMeasure I => (μ x : Measure I).real A) := by
    intro μ b hb
    have heval : Continuous (fun ν : X → ProbabilityMeasure I => ν x) := continuous_apply x
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (heval.tendsto μ) hA
    have hlt : (μ x : Measure I) A < ENNReal.ofReal b :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hb
    exact (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hlt)).mono
      (fun _ h => ENNReal.toReal_lt_of_lt_ofReal h)
  have hw (x : X) :
      UpperSemicontinuous (fun μ : X → ProbabilityMeasure I =>
        a x * (μ x : Measure I).real A) :=
    (show Continuous (fun t : ℝ => a x * t) from continuous_const.mul continuous_id)
      |>.comp_upperSemicontinuous (hu x) (fun _ _ h => mul_le_mul_of_nonneg_left h (ha x))
  exact (upperSemicontinuous_sum (a := Finset.univ)
    (f := fun x (μ : X → ProbabilityMeasure I) => a x * (μ x : Measure I).real A)
    (fun x _ => hw x)).isClosed_preimage c

theorem mass_sum (q : Dist n) (m : ℕ) : ∑ x : Obs n m, mass q x = 1 := by
  simpa [mass, q.property.2] using
    (Fintype.prod_sum (κ := fun _ : Fin m => Fin n) (fun _ a => q.val a)).symm

theorem tv_mem (p q : Dist n) : tv p q ∈ Set.Icc (0:ℝ) 1 := by
  unfold tv
  refine ⟨by positivity, ?_⟩
  have h : ∑ i, |p.val i - q.val i| ≤ ∑ i, (p.val i + q.val i) := by
    apply Finset.sum_le_sum
    intro i _
    exact abs_le.mpr ⟨by linarith [p.property.1 i], by linarith [q.property.1 i]⟩
  rw [sum_add_distrib, p.property.2, q.property.2] at h
  linarith

private def residual (q : Dist n) (x : Obs n m) (i : Fin n) : ℝ :=
  ∑ k, ((if x k = i then (1:ℝ) else 0) - q.val i)

private lemma one_draw (q : Dist n) (i : Fin n) (u : ℝ) :
    (∑ a, q.val a * (((if a = i then (1:ℝ) else 0) - q.val i) + u)^2) =
      u^2 + (q.val i - q.val i ^ 2) := by
  calc
    _ = ∑ a, (q.val a * (u - q.val i)^2 +
        (if a = i then q.val i * (1 + 2 * (u - q.val i)) else 0)) := by
      apply sum_congr rfl
      intro a _
      by_cases ha : a = i
      · subst a
        simp
        ring
      · simp only [if_neg ha]
        ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, q.property.2]
      simp
      ring

private lemma residual_second (q : Dist n) (i : Fin n) (m : ℕ) :
    (∑ x : Obs n m, mass q x * residual q x i ^ 2) =
      (m : ℝ) * (q.val i - q.val i ^ 2) := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    let E : (Fin n × Obs n m) ≃ Obs n (m+1) :=
      Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
    have h₁ (a : Fin n) (x : Obs n m) : mass q (E (a,x)) = q.val a * mass q x := by
      simp only [mass, E, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h₂ (a : Fin n) (x : Obs n m) : residual q (E (a,x)) i =
        ((if a = i then (1:ℝ) else 0) - q.val i) + residual q x i := by
      simp only [residual, E, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← E.sum_comp (fun x => mass q x * residual q x i ^ 2), Fintype.sum_prod_type_right]
    calc
      _ = ∑ x : Obs n m, (mass q x * residual q x i ^ 2 +
          mass q x * (q.val i - q.val i ^ 2)) := by
        apply sum_congr rfl
        intro x _
        rw [← mul_add, ← one_draw q i (residual q x i), mul_sum]
        apply sum_congr rfl
        intro a _
        rw [h₁, h₂]
        ring
      _ = _ := by
        rw [sum_add_distrib, ih, ← sum_mul, mass_sum, Nat.cast_succ]
        ring

private def frequencies (hm : 0 < m) (x : Obs n m) : Dist n :=
  ⟨fun i => (∑ k, if x k = i then (1:ℝ) else 0) / (m:ℝ),
   fun _ => div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg m),
   by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [Finset.sum_comm]
    have h : (m:ℝ) ≠ 0 := by positivity
    simp [h]⟩

private lemma tv_residual_bound (p q : Dist n) (hm : 0 < m) (x : Obs n m) :
    4 * (m:ℝ)^2 * |tv p (frequencies hm x) - tv p q|^2 ≤
      (n:ℝ) * ∑ i, residual q x i ^ 2 := by
  let r := frequencies hm x
  have h : 2 * (m:ℝ) * |tv p r - tv p q| ≤ ∑ i, |residual q x i| := by
    rw [show 2 * (m:ℝ) * |tv p r - tv p q| = |2 * (m:ℝ) * (tv p r - tv p q)| by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * (m:ℝ) by positivity)]]
    have hsum : 2 * (m:ℝ) * (tv p r - tv p q) =
        ∑ i, (m:ℝ) * (|p.val i - r.val i| - |p.val i - q.val i|) := by
      rw [← mul_sum, sum_sub_distrib]
      unfold tv
      ring
    rw [hsum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    refine (mul_le_mul_of_nonneg_left
      (abs_abs_sub_abs_le_abs_sub _ _) (Nat.cast_nonneg m)).trans ?_
    rw [show ∀ a : ℝ, (m:ℝ) * |a| = |(m:ℝ) * a| from
      fun a => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]]
    have hi : (m:ℝ) * (p.val i - r.val i - (p.val i - q.val i)) = -residual q x i := by
      have hm' : (m:ℝ) ≠ 0 := by positivity
      simp only [r, frequencies, residual, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [hi, abs_neg]
  have hc : (∑ i, |residual q x i|)^2 ≤
      (univ : Finset (Fin n)).card * ∑ i, |residual q x i|^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [card_univ, Fintype.card_fin] at hc
  simp only [sq_abs] at hc
  calc
    _ = (2 * (m:ℝ) * |tv p r - tv p q|)^2 := by dsimp [r]; ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) h 2).trans hc

theorem empirical (p : Dist n) (e : ℝ) (he : 0 < e) (hm : 0 < m)
    (hb : 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e^2) :
    ∃ f : Obs n m → Set.Icc (0:ℝ) 1, ∀ q : Dist n, (2:ℝ)/3 ≤
      ∑ x : Obs n m, mass q x * (if |(f x).val - tv p q| ≤ e then 1 else 0) := by
  refine ⟨fun x => ⟨tv p (frequencies hm x), tv_mem _ _⟩, ?_⟩
  intro q
  let good (x : Obs n m) : ℝ := if |tv p (frequencies hm x) - tv p q| ≤ e then 1 else 0
  let C := 4 * (m:ℝ)^2 * e^2
  have hC : 0 < C := by unfold C; positivity
  have h : C * (1 - ∑ x, mass q x * good x) ≤ (n:ℝ) * m := by
    calc
      _ = ∑ x : Obs n m, mass q x * (C * (1 - good x)) := by
        conv_lhs => rw [← mass_sum q m, ← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x : Obs n m, mass q x * ((n:ℝ) * ∑ i, residual q x i ^ 2) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (mass_nn q x)
        unfold good
        split
        · rw [sub_self, mul_zero]
          positivity
        · rename_i hfail
          rw [sub_zero, mul_one]
          exact le_trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ he.le (le_of_not_ge hfail) 2) (by positivity))
            (tv_residual_bound p q hm x)
      _ = (n:ℝ) * ∑ i, (m:ℝ) * (q.val i - q.val i ^ 2) := by
        simp_rw [mul_left_comm (mass q (_ : Obs n m)) (n:ℝ)]
        rw [← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        simp_rw [residual_second]
      _ ≤ _ := by
        rw [← mul_sum, sum_sub_distrib, q.property.2]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (sub_le_self _ (by positivity))) (by positivity)
  change (2:ℝ)/3 ≤ ∑ x, mass q x * good x
  apply le_of_mul_le_mul_left _ hC
  have hb' : 3 * (n:ℝ) * m ≤ C := by
    unfold C
    exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m : (0:ℝ) ≤ m)).trans
      (le_of_eq (by ring))
  linarith

lemma hit_closed (p q : Dist n) (e : ℝ) : IsClosed (hit p q e) :=
  isClosed_le (by fun_prop) continuous_const

def atom (z : I) : ProbabilityMeasure I := ⟨Measure.dirac z, inferInstance⟩

lemma atom_real (z : I) (A : Set I) :
    (atom z : Measure I).real A = A.indicator (fun _ => (1:ℝ)) z := by
  change (Measure.dirac z).real A = _
  by_cases h : z ∈ A <;> simp [measureReal_def, Measure.dirac_apply, Set.indicator, h]

lemma blend (μ ν : ProbabilityMeasure I) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∃ ρ : ProbabilityMeasure I, ∀ A : Set I,
      (ρ : Measure I).real A = a * (μ : Measure I).real A + b * (ν : Measure I).real A := by
  let ρ := ENNReal.ofReal a • (μ : Measure I) + ENNReal.ofReal b • (ν : Measure I)
  have hp : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add ha hb, hab]
  refine ⟨⟨ρ,hp⟩, fun A => ?_⟩
  change ρ.real A = _
  unfold ρ
  rw [measureReal_add_apply (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

variable (p : Dist n) (e : ℝ) (s : Finset (Dist n))

def score (w : s → ℝ) (x : Obs n m) (z : I) : ℝ :=
  ∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1:ℝ)) z

lemma finite_score (w : s → ℝ) (x : Obs n m) :
    (Set.range (score p e s w x)).Finite := by
  refine (Set.finite_range (fun b : s → Bool =>
    ∑ q : s, (w q * mass q.val x) * (if b q then (1:ℝ) else 0))).subset ?_
  rintro _ ⟨z,rfl⟩
  refine ⟨fun q => decide (z ∈ hit p q.val e), ?_⟩
  simp [score, Set.indicator]

lemma avg_le (w : s → ℝ) (x : Obs n m) (μ : ProbabilityMeasure I) :
    (∑ q : s, (w q * mass q.val x) * (μ : Measure I).real (hit p q.val e)) ≤
      peak p e s w x := by
  let g := fun (q : s) (z : I) =>
    (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1:ℝ)) z
  have hi : ∀ q ∈ univ, Integrable (g q) (μ : Measure I) :=
    fun q _ => ((integrable_const _).indicator (hit_closed p q.val e).measurableSet).const_mul _
  have h : (∫ z, ∑ q, g q z ∂(μ : Measure I)) ≤
      ∫ _ : I, peak p e s w x ∂(μ : Measure I) :=
    integral_mono (integrable_finsetSum _ hi) (integrable_const _) fun z =>
      le_csSup (finite_score p e s w x).bddAbove (Set.mem_range_self z)
  rw [integral_finsetSum _ hi] at h
  simpa [g, integral_const_mul, integral_indicator_const, (hit_closed p _ e).measurableSet] using h


lemma necessary (h : sufficient p e m) : passes p e m := by
  obtain ⟨μ,hμ⟩ := h
  intro t w hw
  calc
    _ ≤ ∑ q : t, w q * (∑ x, mass q.val x * (μ x : Measure I).real (hit p q.val e)) :=
      sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hμ _) (hw q)
    _ ≤ _ := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      exact sum_le_sum fun x _ => avg_le p e t w x (μ x)

def perf (μ : Obs n m → ProbabilityMeasure I) (q : s) :=
  ∑ x, mass q.val x * (μ x : Measure I).real (hit p q.val e)

def purePerf (f : Obs n m → I) := perf p e s (fun x => atom (f x))

lemma finite_perf : (Set.range (purePerf (m := m) p e s)).Finite := by
  refine (Set.finite_range (fun b : Obs n m → s → Bool => fun q : s =>
    ∑ x, mass q.val x * (if b x q then (1:ℝ) else 0))).subset ?_
  rintro _ ⟨f,rfl⟩
  refine ⟨fun x q => decide (f x ∈ hit p q.val e), ?_⟩
  funext q
  simp only [purePerf, perf, atom_real, Set.indicator, decide_eq_true_eq]

lemma perf_convex : Convex ℝ (Set.range (perf (m := m) p e s)) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hab
  choose ρ hρ using fun x => blend (μ x) (ν x) a b ha hb hab
  refine ⟨ρ, ?_⟩
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perf, hρ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma finite_game (h : passes p e m) :
    ∃ μ : Obs n m → ProbabilityMeasure I, ∀ q : s, (2:ℝ)/3 ≤ perf p e s μ q := by
  let D := Set.range (purePerf (m := m) p e s)
  have hs : convexHull ℝ D ⊆ Set.range (perf (m := m) p e s) := by
    apply convexHull_min _ (perf_convex p e s)
    rintro _ ⟨f,rfl⟩
    exact ⟨fun x => atom (f x),rfl⟩
  suffices ∃ v ∈ convexHull ℝ D, ∀ q, (2:ℝ)/3 ≤ v q by
    obtain ⟨v,hv,hw⟩ := this
    obtain ⟨μ,rfl⟩ := hs hv
    exact ⟨μ,hw⟩
  apply prior_sep _ (convex_convexHull ℝ D) ((finite_perf p e s).isCompact_convexHull ℝ)
  intro w hw
  have hx (x : Obs n m) : ∃ z : I, score p e s w x z = peak p e s w x :=
    (Set.range_nonempty (score p e s w x)).csSup_mem (finite_score p e s w x)
  choose f hf using hx
  refine ⟨purePerf p e s f, subset_convexHull ℝ D (Set.mem_range_self f), ?_⟩
  apply (h s w hw).trans
  simp only [purePerf, perf, atom_real, mul_sum, ← mul_assoc]
  rw [sum_comm (s := (univ : Finset s))]
  exact sum_le_sum fun x _ => (hf x).symm.le

lemma enough (h : passes p e m) : sufficient p e m := by
  let T := fun q : Dist n => {μ : Obs n m → ProbabilityMeasure I |
    (2:ℝ)/3 ≤ ∑ x, mass q x * (μ x : Measure I).real (hit p q e)}
  have hc : ∀ q, IsClosed (T q) := fun q =>
    closed_win _ (mass_nn q) _ (hit_closed p q e) _
  have hf (t : Finset (Dist n)) : (⋂ q ∈ t, T q).Nonempty := by
    obtain ⟨μ,hμ⟩ := finite_game p e t h
    exact ⟨μ, Set.mem_iInter₂.mpr fun q hq => hμ ⟨q,hq⟩⟩
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨μ, Set.mem_iInter.mp hμ⟩


lemma extra (h : sufficient p e m) : sufficient p e (m+1) := by
  obtain ⟨μ,hμ⟩ := h
  let E : (Fin n × Obs n m) ≃ Obs n (m+1) :=
    Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
  refine ⟨fun x => μ (E.symm x).2, fun q => (hμ q).trans (le_of_eq ?_)⟩
  symm
  rw [← E.sum_comp (fun x => mass q x * (μ (E.symm x).2 : Measure I).real (hit p q e)),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro x _
  have h₁ (a : Fin n) : mass q (E (a,x)) = q.val a * mass q x := by
    simp only [mass, E, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [E.symm_apply_apply, h₁, ← sum_mul, q.property.2, one_mul]

lemma upper (he : 0 < e) (hm : 0 < m) (hb : 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e^2) :
    sufficient p e m := by
  obtain ⟨f,hf⟩ := empirical p e he hm hb
  refine ⟨fun x => atom (f x), fun q => ?_⟩
  simpa only [atom_real, Set.indicator, hit, Set.mem_ofPred_eq] using hf q

end TVS
open TVS

theorem OMA.solution : type_of% @OMA.S_mo_165477.main := by
  intro n p e he
  refine ⟨fun m => ⟨necessary p e, enough p e⟩, fun m => upper p e he, ?_⟩
  have hn : {k | passes p e k}.Nonempty := by
    obtain ⟨k,hk⟩ := exists_nat_gt (3 * (n:ℝ) / (4 * e^2))
    refine ⟨k+1, necessary p e (upper p e he (Nat.succ_pos _) ?_)⟩
    rw [Nat.cast_succ]
    nlinarith [(div_lt_iff₀ (show 0 < 4 * e^2 by positivity)).mp hk, sq_nonneg e]
  intro m
  constructor
  · exact fun h => Nat.sInf_le (s := {k | passes p e k}) (necessary p e h)
  · intro h
    induction h with
    | refl => exact enough p e (Nat.sInf_mem hn)
    | step _ ih => exact extra p e ih
