import OMAStatements.S_mo_470307

open OMA.S_mo_470307
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Mo470307

private noncomputable abbrev unitPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => unitMeasure)

private local instance : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Icc]⟩

private lemma intBound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hb : ∀ x, |f x| ≤ c) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

private lemma integralBound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → ℝ} {c : ℝ}
    (hb : ∀ᵐ x ∂ν, |f x| ≤ c) : |∫ x, f x ∂ν| ≤ c := by
  simpa [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := c) (by
      simpa only [Real.norm_eq_abs] using hb))

private lemma abs_sub_bound {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma rectBound {D : ℝ → ℝ → ℝ} (hb : ∀ x y, |D x y| ≤ 1)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ p in S ×ˢ T, D p.1 p.2 ∂(unitMeasure.prod unitMeasure)| ≤ cutNorm D := by
  apply le_csSup
  · use 1
    rintro r ⟨S, T, hS, hT, rfl⟩
    rw [← integral_indicator (hS.prod hT)]
    apply integralBound
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ S ×ˢ T <;> simp [hp, hb]
  · exact ⟨S, T, hS, hT, rfl⟩

/-- Integrating level sets extends a bound for threshold indicators to a bound
for weights with values in the unit interval. -/
private lemma levelBound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {w : X → ℝ} (hw : Measurable w)
    (hwI : ∀ x, w x ∈ Icc 0 1) {c : ℝ}
    (hc : ∀ t : ℝ, |∫ x in {x | t < w x}, f x ∂ν| ≤ c) :
    |∫ x, f x * w x ∂ν| ≤ c := by
  classical
  let F : X × ℝ → ℝ := fun p => if p.2 < w p.1 then f p.1 else 0
  have hm : Measurable F := Measurable.ite (measurableSet_lt measurable_snd
    (hw.comp measurable_fst)) (hf.comp measurable_fst) measurable_const
  have hi : Integrable F (ν.prod unitMeasure) := intBound hm (c := M) (fun p => by
    have h0 := (abs_nonneg (f p.1)).trans (hM p.1)
    by_cases h : p.2 < w p.1 <;> simp [F, h, hM, h0])
  have he (x : X) : (∫ t, F (x,t) ∂unitMeasure) = f x * w x := by
    have hset : Iio (w x) ∩ Icc (0 : ℝ) 1 = Ico 0 (w x) := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (hwI x).2⟩⟩
    calc
      (∫ t, F (x,t) ∂unitMeasure) = ∫ t in Iio (w x), f x ∂unitMeasure := by
        rw [← integral_indicator measurableSet_Iio]
        rfl
      _ = f x * w x := by
        rw [unitMeasure, Measure.restrict_restrict measurableSet_Iio, hset]
        simp [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (hwI x).1, mul_comm]
  simp_rw [← he]
  rw [integral_integral_swap (f := fun x t => F (x,t)) hi]
  apply integralBound
  refine ae_of_all _ fun t => ?_
  have h := hc t
  rw [← integral_indicator (measurableSet_lt (measurable_const (a := t)) hw)] at h
  convert h using 3
  funext x
  by_cases hx : t < w x <;> simp [F, hx]

private lemma weightedCut {D : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry D))
    (hb : ∀ x y, |D x y| ≤ 1) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb' : Measurable b)
    (haI : ∀ x, a x ∈ Icc 0 1) (hbI : ∀ x, b x ∈ Icc 0 1) :
    |∫ p, D p.1 p.2 * a p.1 * b p.2 ∂(unitMeasure.prod unitMeasure)| ≤ cutNorm D := by
  classical
  let X := ℝ × ℝ
  have hma : Measurable (fun p : X => a p.1) := ha.comp measurable_fst
  have hmb : Measurable (fun p : X => b p.2) := hb'.comp measurable_snd
  refine levelBound (hm.mul hma) (M := 1) (fun p => ?_) hmb (fun p => hbI p.2) ?_
  · change |D p.1 p.2 * a p.1| ≤ 1
    rw [abs_mul, abs_of_nonneg (haI p.1).1]
    exact mul_le_one₀ (hb p.1 p.2) (haI p.1).1 (haI p.1).2
  · intro t
    let T := {y | t < b y}
    have hT : MeasurableSet T := measurableSet_lt measurable_const hb'
    have hT' : MeasurableSet {p : X | t < b p.2} := measurableSet_lt measurable_const hmb
    rw [← integral_indicator hT']
    have hmul : {p : X | t < b p.2}.indicator (Function.uncurry D * fun p => a p.1) =
        fun p => ({p : X | t < b p.2}.indicator (Function.uncurry D) p) * a p.1 := by
      funext p
      by_cases hp : t < b p.2 <;> simp [hp, Function.uncurry]
    rw [hmul]
    refine levelBound (hm.indicator hT') (M := 1) (fun p => ?_) hma (fun p => haI p.1) ?_
    · change |{p : X | t < b p.2}.indicator (Function.uncurry D) p| ≤ 1
      by_cases hp : t < b p.2 <;> simp [Set.indicator, hp, Function.uncurry, hb]
    · intro s
      let S := {x | s < a x}
      have hS : MeasurableSet S := measurableSet_lt measurable_const ha
      rw [← integral_indicator (measurableSet_lt (measurable_const (a := s)) hma)]
      have hh := rectBound hb hS hT
      rw [← integral_indicator (hS.prod hT)] at hh
      convert hh using 3
      rw [Set.indicator_indicator]
      rfl

private def merge {ι : Type*} [DecidableEq ι] (i j : ι)
    (p : (ℝ × ℝ) × ({a : ι // a ≠ i ∧ a ≠ j} → ℝ)) (a : ι) : ℝ :=
  if hi : a = i then p.1.1 else if hj : a = j then p.1.2 else p.2 ⟨a, hi, hj⟩

private lemma measurable_merge {ι : Type*} [DecidableEq ι] (i j : ι) :
    Measurable (merge i j) := by
  apply measurable_pi_iff.mpr
  intro a
  by_cases hi : a = i
  · simpa only [merge, dif_pos hi, Function.comp_def] using measurable_fst.comp measurable_fst
  by_cases hj : a = j
  · simpa only [merge, dif_neg hi, dif_pos hj, Function.comp_def] using measurable_snd.comp measurable_fst
  · simpa only [merge, dif_neg hi, dif_neg hj, Function.comp_def] using
      (measurable_pi_apply (⟨a, hi, hj⟩ : {a : ι // a ≠ i ∧ a ≠ j})).comp measurable_snd

private lemma measurePreserving_merge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) :
    MeasurePreserving (merge i j)
      ((unitMeasure.prod unitMeasure).prod (unitPi {a : ι // a ≠ i ∧ a ≠ j})) (unitPi ι) := by
  refine ⟨measurable_merge i j, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply (measurable_merge i j) (MeasurableSet.univ_pi hs)]
  have he : merge i j ⁻¹' (univ.pi s) =
      (s i ×ˢ s j) ×ˢ (univ.pi fun a : {a : ι // a ≠ i ∧ a ≠ j} => s a) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨⟨by simpa [merge] using h i, by simpa [merge, Ne.symm hij] using h j⟩,
        fun a => by simpa [merge, a.2.1, a.2.2] using h a⟩
    · rintro ⟨⟨hi, hj⟩, h⟩ a
      by_cases hai : a = i
      · subst a
        simpa [merge] using hi
      by_cases haj : a = j
      · subst a
        simpa [merge, Ne.symm hij] using hj
      · simpa [merge, hai, haj] using h ⟨a, hai, haj⟩
  rw [he, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.prod_subtype ((Finset.univ.erase i).erase j) (by simp [and_comm])
    (fun a => unitMeasure (s a))]
  have hj : j ∈ (Finset.univ : Finset ι).erase i := by simp [Ne.symm hij]
  rw [mul_assoc, Finset.mul_prod_erase _ (fun a => unitMeasure (s a)) hj,
    Finset.mul_prod_erase _ (fun a => unitMeasure (s a)) (Finset.mem_univ i)]

private lemma prod_mem_unit {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Icc 0 1) : (∏ i ∈ s, f i) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (hf i hi).1),
    Finset.prod_le_one (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2)⟩

private lemma measurable_edge {k : ℕ} {L : ℝ → ℝ → ℝ}
    (hL : Measurable (Function.uncurry L)) (e : Fin k × Fin k) :
    Measurable (fun x : Fin k → ℝ => L (x e.1) (x e.2)) := by
  simpa only [Function.comp_def, Function.uncurry, Prod.mk.eta] using
    hL.comp ((measurable_pi_apply (X := fun _ : Fin k => ℝ) e.1).prodMk (measurable_pi_apply e.2))

private lemma edgeIntegral {k : ℕ} (e : Fin k × Fin k) (he : e.1 < e.2)
    (s : Finset (Fin k × Fin k)) (hs : ∀ d ∈ s, d.1 < d.2) (hes : e ∉ s)
    {D : ℝ → ℝ → ℝ} (hD : Measurable (Function.uncurry D)) (hDb : ∀ x y, |D x y| ≤ 1)
    (K : Fin k × Fin k → ℝ → ℝ → ℝ)
    (hK : ∀ d, Measurable (Function.uncurry (K d)))
    (hKb : ∀ d x y, K d x y ∈ Icc 0 1) :
    |∫ x, D (x e.1) (x e.2) * (∏ d ∈ s, K d (x d.1) (x d.2)) ∂(unitPi (Fin k))|
      ≤ cutNorm D := by
  classical
  let Z := {a : Fin k // a ≠ e.1 ∧ a ≠ e.2} → ℝ
  let M := merge e.1 e.2
  let F : (Fin k → ℝ) → ℝ :=
    fun x => D (x e.1) (x e.2) * ∏ d ∈ s, K d (x d.1) (x d.2)
  have hF : Measurable F := (measurable_edge hD e).mul
    (Finset.measurable_prod _ fun d _ => measurable_edge (hK d) d)
  have hb (x : Fin k → ℝ) : |F x| ≤ 1 := by
    have hh := prod_mem_unit s (fun d _ => hKb d (x d.1) (x d.2))
    unfold F
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_one₀ (hDb _ _) hh.1 hh.2
  have hM := measurePreserving_merge e.1 e.2 he.ne
  change |∫ x, F x ∂(unitPi (Fin k))| ≤ _
  rw [← hM.map_eq, integral_map hM.aemeasurable hF.aestronglyMeasurable,
    integral_prod_symm (fun p => F (M p))
      (intBound (hF.comp hM.measurable) fun p => hb (M p))]
  apply integralBound
  refine ae_of_all _ fun z => ?_
  let mentions (d : Fin k × Fin k) := d.1 = e.2 ∨ d.2 = e.2
  let a (x : ℝ) := ∏ d ∈ s.filter (fun d => ¬ mentions d),
    K d (M ((x, 0), z) d.1) (M ((x, 0), z) d.2)
  let b (y : ℝ) := ∏ d ∈ s.filter mentions,
    K d (M ((0, y), z) d.1) (M ((0, y), z) d.2)
  have ha : Measurable a := Finset.measurable_prod _ fun d _ =>
    (measurable_edge (hK d) d).comp (hM.measurable.comp (by fun_prop))
  have hb' : Measurable b := Finset.measurable_prod _ fun d _ =>
    (measurable_edge (hK d) d).comp (hM.measurable.comp (by fun_prop))
  convert weightedCut hD hDb ha hb'
    (fun x => prod_mem_unit _ fun d _ => hKb d _ _)
    (fun y => prod_mem_unit _ fun d _ => hKb d _ _) using 3
  funext p
  have havoid (d : Fin k × Fin k) (hd : d ∈ s) (hm : mentions d) :
      d.1 ≠ e.1 ∧ d.2 ≠ e.1 := by
    have hlt := hs d hd
    rcases d with ⟨u, v⟩
    change u = e.2 ∨ v = e.2 at hm
    change u ≠ e.1 ∧ v ≠ e.1
    change u < v at hlt
    rcases hm with rfl | rfl
    · exact ⟨he.ne', (he.trans hlt).ne'⟩
    · refine ⟨?_, he.ne'⟩
      rintro rfl
      exact hes hd
  have ha' (d : Fin k × Fin k) (hd : d ∈ s.filter (fun d => ¬ mentions d)) :
      K d (M (p,z) d.1) (M (p,z) d.2) =
      K d (M ((p.1, 0),z) d.1) (M ((p.1, 0),z) d.2) := by
    have hh : d.1 ≠ e.2 ∧ d.2 ≠ e.2 := not_or.mp (Finset.mem_filter.mp hd).2
    simp only [M, merge, dif_neg hh.1, dif_neg hh.2]
  have hb'' (d : Fin k × Fin k) (hd : d ∈ s.filter mentions) :
      K d (M (p,z) d.1) (M (p,z) d.2) =
      K d (M ((0, p.2),z) d.1) (M ((0, p.2),z) d.2) := by
    have hm := Finset.mem_filter.mp hd
    have hh := havoid d hm.1 hm.2
    simp only [M, merge, dif_neg hh.1, dif_neg hh.2]
  change D (M (p,z) e.1) (M (p,z) e.2) * (∏ d ∈ s, K d (M (p,z) d.1) (M (p,z) d.2))
    = D p.1 p.2 * a p.1 * b p.2
  rw [← Finset.prod_filter_not_mul_prod_filter s mentions, mul_assoc]
  simp only [M, merge, dif_neg he.ne']
  congr 1
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl ha') (Finset.prod_congr rfl hb'')

private def edgeWeight (H : FinGraph) (W : ℝ → ℝ → ℝ)
    (e : Fin H.1 × Fin H.1) (x y : ℝ) : ℝ :=
  if graphAdj H e.1.1 e.2.1 then W x y else 1 - W x y

private lemma edgeWeight_measurable (H : FinGraph) {W : ℝ → ℝ → ℝ}
    (hW : Measurable (Function.uncurry W)) (e : Fin H.1 × Fin H.1) :
    Measurable (Function.uncurry (edgeWeight H W e)) := by
  change Measurable (fun p : ℝ × ℝ =>
    if graphAdj H e.1.1 e.2.1 then W p.1 p.2 else 1 - W p.1 p.2)
  split
  · exact hW
  · exact (measurable_const (a := (1 : ℝ))).sub hW

private lemma edgeWeight_mem (H : FinGraph) {W : ℝ → ℝ → ℝ}
    (hW : ∀ x y, W x y ∈ Icc 0 1) (e : Fin H.1 × Fin H.1) (x y : ℝ) :
    edgeWeight H W e x y ∈ Icc 0 1 := by
  unfold edgeWeight
  split
  · exact hW x y
  · exact ⟨sub_nonneg.mpr (hW x y).2, sub_le_self _ (hW x y).1⟩

private lemma sample_measurable (H : FinGraph) {W : ℝ → ℝ → ℝ}
    (hW : Measurable (Function.uncurry W)) :
    Measurable (fun x : Fin H.1 → ℝ =>
      ∏ e ∈ edgePairs H.1, edgeWeight H W e (x e.1) (x e.2)) :=
  Finset.measurable_prod _ fun e _ => measurable_edge (edgeWeight_measurable H hW e) e

/-- Changing one factor at a time gives the counting bound for labeled samples. -/
private lemma sample_cutNorm (H : FinGraph) {U V : ℝ → ℝ → ℝ}
    (hmU : Measurable (Function.uncurry U)) (hmV : Measurable (Function.uncurry V))
    (hU : ∀ x y, U x y ∈ Icc 0 1) (hV : ∀ x y, V x y ∈ Icc 0 1) :
    |sampleProb H U - sampleProb H V| ≤
      ((edgePairs H.1).card : ℝ) * cutNorm (fun x y => U x y - V x y) := by
  classical
  let E := edgePairs H.1
  let D (x y : ℝ) := U x y - V x y
  let K (t : Finset (Fin H.1 × Fin H.1)) (e : Fin H.1 × Fin H.1) :=
    if e ∈ t then edgeWeight H U e else edgeWeight H V e
  let P (t : Finset (Fin H.1 × Fin H.1)) (x : Fin H.1 → ℝ) :=
    ∏ e ∈ E, K t e (x e.1) (x e.2)
  let A (t : Finset (Fin H.1 × Fin H.1)) := ∫ x, P t x ∂(unitPi (Fin H.1))
  have hD : Measurable (Function.uncurry D) := hmU.sub hmV
  have hDb (x y : ℝ) : |D x y| ≤ 1 := abs_sub_bound (hU x y) (hV x y)
  have hKm (t) (e) : Measurable (Function.uncurry (K t e)) := by
    by_cases h : e ∈ t
    · simpa only [K, if_pos h] using edgeWeight_measurable H hmU e
    · simpa only [K, if_neg h] using edgeWeight_measurable H hmV e
  have hKb (t) (e) (x y : ℝ) : K t e x y ∈ Icc 0 1 := by
    by_cases h : e ∈ t
    · simpa only [K, if_pos h] using edgeWeight_mem H hU e x y
    · simpa only [K, if_neg h] using edgeWeight_mem H hV e x y
  have hP (t) : Integrable (P t) (unitPi (Fin H.1)) :=
    intBound (Finset.measurable_prod _ fun e _ => measurable_edge (hKm t e) e)
      (fun x => by
        have hh := prod_mem_unit E (fun e _ => hKb t e (x e.1) (x e.2))
        exact (abs_of_nonneg hh.1).trans_le hh.2)
  have hstep (t) (e) (he : e ∉ t) (heE : e ∈ E) :
      |A (insert e t) - A t| ≤ cutNorm D := by
    let c : ℝ := if graphAdj H e.1.1 e.2.1 then 1 else -1
    have hc : |c| = 1 := by unfold c; split <;> norm_num
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp heE).2
    have heq (x : Fin H.1 → ℝ) :
        P (insert e t) x - P t x =
          c * (D (x e.1) (x e.2) * ∏ d ∈ E.erase e, K t d (x d.1) (x d.2)) := by
      have hh : (∏ d ∈ E.erase e, K (insert e t) d (x d.1) (x d.2)) =
          ∏ d ∈ E.erase e, K t d (x d.1) (x d.2) := by
        apply Finset.prod_congr rfl
        intro d hd
        simp [K, (Finset.mem_erase.mp hd).1]
      unfold P
      rw [← Finset.mul_prod_erase _ _ heE, ← Finset.mul_prod_erase _ _ heE, hh, ← sub_mul]
      simp only [K, Finset.mem_insert_self, if_true, if_neg he]
      have hdiff : edgeWeight H U e (x e.1) (x e.2) -
          edgeWeight H V e (x e.1) (x e.2) = c * D (x e.1) (x e.2) := by
        unfold c edgeWeight D
        split <;> ring
      rw [hdiff, mul_assoc]
    simp only [A, ← integral_sub (hP (insert e t)) (hP t), heq, integral_const_mul,
      abs_mul, hc, one_mul]
    exact edgeIntegral e hlt (E.erase e)
      (fun d hd => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).2)
      (Finset.notMem_erase _ _) hD hDb (K t) (hKm t) (hKb t)
  have htel (t) (ht : t ⊆ E) : |A t - A ∅| ≤ (t.card : ℝ) * cutNorm D := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert e t he ih =>
      have heE := ht (Finset.mem_insert_self e t)
      have htE := (Finset.subset_insert e t).trans ht
      calc
        |A (insert e t) - A ∅| ≤ |A (insert e t) - A t| + |A t - A ∅| := by
          simpa using abs_sub_le (A (insert e t)) (A t) (A ∅)
        _ ≤ cutNorm D + (t.card : ℝ) * cutNorm D := add_le_add (hstep t e he heE) (ih htE)
        _ = ((insert e t).card : ℝ) * cutNorm D := by
          rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
          ring
  have hAE : A E = sampleProb H U := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => Finset.prod_congr rfl (fun e he => ?_)
    change e ∈ E at he
    simp only [K, if_pos he, edgeWeight]
  have hA0 : A ∅ = sampleProb H V := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => Finset.prod_congr rfl (fun e _ => ?_)
    simp only [K, Finset.notMem_empty, if_false, edgeWeight]
  rw [← hAE, ← hA0]
  exact htel E (Finset.Subset.refl _)

private lemma sample_relabel (H : FinGraph) {W : ℝ → ℝ → ℝ}
    (hW : Measurable (Function.uncurry W)) {φ : ℝ → ℝ}
    (hφ : MeasurePreserving φ unitMeasure unitMeasure) :
    sampleProb H (fun x y => W (φ x) (φ y)) = sampleProb H W := by
  have hp := measurePreserving_pi (fun _ : Fin H.1 => unitMeasure)
    (fun _ : Fin H.1 => unitMeasure) (fun _ => hφ)
  have hi := integral_map hp.aemeasurable (sample_measurable H hW).aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm

private lemma sample_cutDist (H : FinGraph) {U V : ℝ → ℝ → ℝ}
    (hU : IsGraphon U) (hV : IsGraphon V) :
    |sampleProb H U - sampleProb H V| ≤ ((edgePairs H.1).card : ℝ) * cutDist U V := by
  by_cases hc : (edgePairs H.1).card = 0
  · have he := Finset.card_eq_zero.mp hc
    simp [sampleProb, he]
  have hp : (0 : ℝ) < (edgePairs H.1).card := by exact_mod_cast Nat.pos_of_ne_zero hc
  rw [mul_comm]
  apply (div_le_iff₀ hp).mp
  apply le_csInf
  · exact ⟨_, id, ⟨bijOn_id _, MeasurePreserving.id _⟩, rfl⟩
  · rintro d ⟨φ, hφ, rfl⟩
    rw [div_le_iff₀ hp, mul_comm, ← sample_relabel H hV.1 hφ.2]
    exact sample_cutNorm H hU.1 (hV.1.comp (hφ.2.measurable.prodMap hφ.2.measurable))
      hU.2.2 (fun x y => hV.2.2 (φ x) (φ y))

private lemma floor_index_measurable (n : ℕ) :
    Measurable (fun x : ℝ => Int.toNat ⌊(n : ℝ) * x⌋) :=
  (measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp
    (measurable_const.mul measurable_id))

private lemma step_isGraphon (G : FinGraph) : IsGraphon (stepGraphon G) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurable_of_countable (fun p : ℕ × ℕ =>
      if graphAdj G p.1 p.2 then (1 : ℝ) else 0)).comp
      ((floor_index_measurable G.1).prodMap (floor_index_measurable G.1))
  · intro x y
    have h (u v : ℕ) : graphAdj G u v = graphAdj G v u := by
      unfold graphAdj
      congr 1
      grind
    simp only [stepGraphon, h (Int.toNat ⌊(G.1 : ℝ) * x⌋) (Int.toNat ⌊(G.1 : ℝ) * y⌋)]
  · intro x y
    unfold stepGraphon
    split <;> norm_num

private def assignments (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap (fun v => (assignments n k).map (List.cons v))

private lemma assignments_nodup (n k : ℕ) : (assignments n k).Nodup := by
  induction k with
  | zero => simp [assignments]
  | succ k ih =>
    rw [assignments, List.nodup_flatMap]
    refine ⟨fun v _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply (List.nodup_range (n := n)).imp
    intro u v huv
    simp only [List.disjoint_left, List.mem_map]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
    exact huv (List.cons.inj hab).1.symm

private lemma mem_assignments {n k : ℕ} (a : List ℕ) :
    a ∈ assignments n k ↔ ∃ f : Fin k → Fin n, List.ofFn (fun i => (f i).val) = a := by
  induction k generalizing a with
  | zero =>
    simp [assignments, List.ofFn_zero, exists_const]
  | succ k ih =>
    simp only [assignments, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨v, hv, _, ⟨f, rfl⟩, rfl⟩
      exact ⟨Fin.cons ⟨v, hv⟩ f, by simp [List.ofFn_succ]⟩
    · rintro ⟨f, rfl⟩
      exact ⟨(f 0).val, (f 0).isLt, _, ⟨fun i => f i.succ, rfl⟩, by
        rw [List.ofFn_succ]⟩

private def agrees (H G : FinGraph) (a : List ℕ) : Prop :=
  ∀ u < H.1, ∀ v < H.1, u < v →
    graphAdj H u v = graphAdj G (a.getD u 0) (a.getD v 0)

private noncomputable def goodCount (H G : FinGraph) : ℕ := by
  classical
  exact ((assignments G.1 H.1).filter (fun a => decide (agrees H G a))).length

private lemma agrees_ofFn (H G : FinGraph) (f : Fin H.1 → Fin G.1) :
    agrees H G (List.ofFn fun i => (f i).val) ↔
      ∀ e ∈ edgePairs H.1, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).val (f e.2).val := by
  have hget (u : Fin H.1) :
      (List.ofFn fun i => (f i).val).getD u.val 0 = (f u).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp
  constructor
  · intro h e he
    simpa only [hget] using h e.1.val e.1.isLt e.2.val e.2.isLt (Finset.mem_filter.mp he).2
  · intro h u hu v hv huv
    simpa only [hget ⟨u, hu⟩, hget ⟨v, hv⟩] using h (⟨u, hu⟩, ⟨v, hv⟩)
      (by simp [edgePairs, show (⟨u, hu⟩ : Fin H.1) < ⟨v, hv⟩ from huv])

open scoped Classical in
private lemma goodCount_eq (H G : FinGraph) :
    goodCount H G = (Finset.univ.filter fun f : Fin H.1 → Fin G.1 =>
      agrees H G (List.ofFn fun i => (f i).val)).card := by
  classical
  let l := (assignments G.1 H.1).filter (fun a => decide (agrees H G a))
  let s := Finset.univ.filter fun f : Fin H.1 → Fin G.1 => agrees H G (List.ofFn fun i => (f i).val)
  let F (f : Fin H.1 → Fin G.1) := List.ofFn fun i => (f i).val
  have hF : Function.Injective F := fun _ _ h => funext fun i =>
    Fin.ext (congrFun (List.ofFn_injective h) i)
  have he : l.toFinset = s.image F := by
    ext a
    simp [l, s, F, mem_assignments]
    exact ⟨fun ⟨⟨f, hf⟩, ha⟩ => ⟨f, hf ▸ ha, hf⟩,
      fun ⟨f, hp, hf⟩ => ⟨⟨f, hf⟩, hf ▸ hp⟩⟩
  change l.length = s.card
  rw [← List.toFinset_card_of_nodup ((assignments_nodup G.1 H.1).filter _),
    he, Finset.card_image_of_injective _ hF]

private noncomputable def cellIndex (n : ℕ) (hn : 0 < n) (x : ℝ) : Fin n :=
  if h : Int.toNat ⌊(n : ℝ) * x⌋ < n then ⟨_, h⟩ else ⟨0, hn⟩

private lemma cellIndex_measurable (n : ℕ) (hn : 0 < n) : Measurable (cellIndex n hn) := by
  let f (m : ℕ) : Fin n := if h : m < n then ⟨m, h⟩ else ⟨0, hn⟩
  exact (measurable_of_countable f).comp (floor_index_measurable n)

private lemma cellIndex_val {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico 0 1) :
    (cellIndex n hn x).val = Int.toNat ⌊(n : ℝ) * x⌋ := by
  have h : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx.1
  have hlt : Int.toNat ⌊(n : ℝ) * x⌋ < n := by
    change ⌊(n : ℝ) * x⌋₊ < n
    exact (Nat.floor_lt h).mpr (by simpa using mul_lt_mul_of_pos_left hx.2 (Nat.cast_pos.mpr hn))
  simp [cellIndex, hlt]

private lemma unitMeasure_Ico : unitMeasure = volume.restrict (Ico (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ico_ae_eq_Icc.symm

private lemma cellIndex_mass {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (Measure.map (cellIndex n hn) unitMeasure) {i} = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpre :
      (cellIndex n hn ⁻¹' {i}) ∩ Ico (0 : ℝ) 1 =
        Ico ((i.val : ℝ) / n) (((i.val : ℝ) + 1) / n) := by
    have hu : ((i.val : ℝ) + 1) / n ≤ 1 :=
      (div_le_iff₀ hp).mpr (by simpa using (by exact_mod_cast i.isLt : (i.val : ℝ) + 1 ≤ n))
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ico]
    have hfloor (hx : x ∈ Ico (0 : ℝ) 1) :
        cellIndex n hn x = i ↔ (i.val : ℝ) / n ≤ x ∧ x < ((i.val : ℝ) + 1) / n := by
      rw [Fin.ext_iff, cellIndex_val hn hx]
      change ⌊(n : ℝ) * x⌋₊ = i.val ↔ _
      rw [Nat.floor_eq_iff (mul_nonneg hp.le hx.1), div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm x]
    exact ⟨fun h => (hfloor h.2).mp h.1, fun h =>
      have hx : x ∈ Ico (0 : ℝ) 1 := ⟨(by positivity : 0 ≤ (i.val : ℝ) / n).trans h.1,
        h.2.trans_le hu⟩
      ⟨(hfloor hx).mpr h, hx⟩⟩
  rw [Measure.map_apply (cellIndex_measurable n hn) (measurableSet_singleton i),
    unitMeasure_Ico, Measure.restrict_apply ((cellIndex_measurable n hn) (measurableSet_singleton i)),
    hpre, Real.volume_Ico]
  congr 1
  ring

/-- The step graphon samples independent uniform vertices with replacement. -/
private lemma step_sample (H G : FinGraph) (hn : 0 < G.1) :
    sampleProb H (stepGraphon G) = (goodCount H G : ℝ) / G.1 ^ H.1 := by
  classical
  let E := edgePairs H.1
  let ν := Measure.map (cellIndex G.1 hn) unitMeasure
  let F (f : Fin H.1 → Fin G.1) : ℝ :=
    if agrees H G (List.ofFn fun i => (f i).val) then 1 else 0
  let mapCell (x : Fin H.1 → ℝ) (i : Fin H.1) := cellIndex G.1 hn (x i)
  have hmp : MeasurePreserving mapCell (unitPi (Fin H.1)) (Measure.pi fun _ : Fin H.1 => ν) :=
    measurePreserving_pi _ _ (fun _ => ⟨cellIndex_measurable G.1 hn, rfl⟩)
  have hI : ∀ᵐ x ∂(unitPi (Fin H.1)), ∀ i : Fin H.1, x i ∈ Ico (0 : ℝ) 1 := by
    have h_one : ∀ᵐ x ∂unitMeasure, x ∈ Ico (0 : ℝ) 1 := by
      rw [unitMeasure_Ico]
      exact ae_restrict_mem measurableSet_Ico
    exact ae_all_iff.mpr (fun i => (measurePreserving_eval _ i).quasiMeasurePreserving.ae h_one)
  have hprod (f : Fin H.1 → Fin G.1) :
      (∏ e ∈ E, if graphAdj H e.1.val e.2.val then
        (if graphAdj G (f e.1).val (f e.2).val then (1 : ℝ) else 0) else
        1 - (if graphAdj G (f e.1).val (f e.2).val then 1 else 0)) = F f := by
    let m (e : Fin H.1 × Fin H.1) :=
      graphAdj H e.1.val e.2.val = graphAdj G (f e.1).val (f e.2).val
    have he (e) : (if graphAdj H e.1.val e.2.val then
        (if graphAdj G (f e.1).val (f e.2).val then (1 : ℝ) else 0) else
        1 - (if graphAdj G (f e.1).val (f e.2).val then 1 else 0))
        = if m e then 1 else 0 := by
      unfold m
      cases graphAdj H e.1.val e.2.val <;> cases graphAdj G (f e.1).val (f e.2).val <;> norm_num
    simp_rw [he]
    rw [show (∏ e ∈ E, ite (m e) (1 : ℝ) 0) = if ∀ e ∈ E, m e then 1 else 0 from by
      split_ifs with h
      · exact Finset.prod_eq_one (fun e he => if_pos (h e he))
      · push Not at h
        obtain ⟨e, he, hn⟩ := h
        exact Finset.prod_eq_zero he (if_neg hn)]
    unfold F
    rw [agrees_ofFn]
    simp [E, m]
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (cellIndex_measurable G.1 hn).aemeasurable
  have hi : Integrable F (Measure.pi fun _ : Fin H.1 => ν) :=
    intBound (measurable_of_countable F) (c := 1) (fun f => by unfold F; split <;> norm_num)
  calc
    sampleProb H (stepGraphon G) = ∫ x, F (mapCell x) ∂(unitPi (Fin H.1)) := by
      apply integral_congr_ae
      filter_upwards [hI] with x hx
      simp only [stepGraphon, ← cellIndex_val hn (hx _)]
      exact hprod (mapCell x)
    _ = ∫ f, F f ∂(Measure.pi fun _ : Fin H.1 => ν) := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
    _ = (goodCount H G : ℝ) / G.1 ^ H.1 := by
      rw [integral_fintype hi]
      have hmass (f : Fin H.1 → Fin G.1) :
          (Measure.pi fun _ : Fin H.1 => ν).real {f} = ((G.1 : ℝ)⁻¹) ^ H.1 := by
        rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
        simp only [ν, cellIndex_mass hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ (G.1 : ℝ)⁻¹)]
      simp only [hmass, smul_eq_mul, ← Finset.mul_sum, goodCount_eq]
      rw [show (∑ f, F f) =
          ((Finset.univ.filter fun f : Fin H.1 → Fin G.1 =>
            agrees H G (List.ofFn fun i => (f i).val)).card : ℝ) by simp [F, Finset.sum_boole]]
      rw [inv_pow, div_eq_mul_inv, mul_comm]

open Primrec in
private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (nat_rec (const (1 : ℕ)) (nat_mul.comp₂ (snd.comp₂ Primrec₂.right) Primrec₂.left)).of_eq
    (fun n k => by induction k <;> simp [pow_succ, *])

open Primrec in
private lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have hdvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
    (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  let P (p : ℕ × ℕ) (k : ℕ) := k ∣ p.1 ∧ k ∣ p.2
  have hP : PrimrecRel P :=
    (hdvd.comp snd (fst.comp fst)).and (hdvd.comp snd (snd.comp fst))
  refine (nat_findGreatest (nat_max.comp fst snd) hP).to₂.of_eq (fun m n => ?_)
  by_cases hm : m = 0
  · subst m
    simp [P, Nat.findGreatest_eq]
  have hg : Nat.gcd m n ≤ max m n :=
    (Nat.gcd_le_left n (Nat.pos_of_ne_zero hm)).trans (le_max_left _ _)
  have hPg : P (m,n) (Nat.gcd m n) := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have h := Nat.findGreatest_spec hg hPg
  exact le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm))
    (Nat.dvd_gcd h.1 h.2)) (Nat.le_findGreatest hg hPg)

private def rawRatCode (q : ℚ) : ℕ := @Encodable.encode ℚ Rat.instEncodable q

private lemma rawRatCode_eq (q : ℚ) :
    rawRatCode q = Nat.pair (Encodable.encode q.num) q.den := by
  cases q
  rfl

/-- The signed integer code alternates nonnegative and negative integers.
See also BranchingVAS.reachability_decidable.R1.H1. -/
private lemma intAbs_code (z : ℤ) : (Encodable.encode z + 1) / 2 = z.natAbs := by
  cases z with
  | ofNat m =>
    change (2 * m + 1) / 2 = m
    omega
  | negSucc m =>
    change (2 * m + 1 + 1) / 2 = m + 1
    omega

open Primrec in
private lemma primrec_rawRat_range : PrimrecPred (fun n => n ∈ Set.range rawRatCode) := by
  let P (n : ℕ) := 0 < n.unpair.2 ∧ ((n.unpair.1 + 1) / 2).Coprime n.unpair.2
  have h₁ : Primrec (fun n : ℕ => (n.unpair.1 + 1) / 2) :=
    nat_div.comp (Primrec.succ.comp (fst.comp unpair)) (const 2)
  have h₂ : Primrec (fun n : ℕ => n.unpair.2) := snd.comp unpair
  have hP : PrimrecPred P := (nat_lt.comp (const 0) h₂).and
    (Primrec.eq.comp (primrec_gcd.comp h₁ h₂) (const 1))
  refine hP.of_eq fun n => ⟨?_, ?_⟩
  · rintro ⟨hd, hc⟩
    let z := Denumerable.ofNat ℤ n.unpair.1
    have hz : Encodable.encode z = n.unpair.1 := Denumerable.encode_ofNat _
    have hred : z.natAbs.Coprime n.unpair.2 := by rwa [← intAbs_code z, hz]
    refine ⟨⟨z, n.unpair.2, hd.ne', hred⟩, ?_⟩
    rw [rawRatCode_eq]
    change Nat.pair (Encodable.encode z) n.unpair.2 = n
    rw [hz, Nat.pair_unpair]
  · rintro ⟨q, rfl⟩
    simpa [rawRatCode_eq, P, Nat.unpair_pair, intAbs_code] using
      And.intro q.den_pos q.reduced

open Primrec in
private lemma primrec_raw_mkRat :
    Primrec₂ (fun n d : ℕ => rawRatCode (mkRat (n : ℤ) d)) := by
  have hg : Primrec (fun p : ℕ × ℕ => Nat.gcd p.2 p.1) := primrec_gcd.comp snd fst
  have h : Primrec (fun p : ℕ × ℕ =>
      if p.2 = 0 then Nat.pair 0 1 else Nat.pair (2 * (p.1 / p.2.gcd p.1)) (p.2 / p.2.gcd p.1)) :=
    ite (Primrec.eq.comp snd (const 0)) (const (Nat.pair 0 1))
      (Primrec₂.natPair.comp (nat_double.comp (nat_div.comp fst hg)) (nat_div.comp snd hg))
  exact h.to₂.of_eq (fun n d => by
    rw [rawRatCode_eq, Rat.num_mkRat, Rat.den_mkRat]
    by_cases hd : d = 0
    · simp [hd]
      rfl
    · simp only [hd, if_false, Int.natAbs_natCast, ← Int.natCast_ediv]
      rfl)

open Primrec in
/-- The denumerable rational code is the rank of the raw code among valid codes. -/
private lemma primrec_mkRat : Primrec₂ (fun n d : ℕ => mkRat (n : ℤ) d) := by
  classical
  have h : Primrec (fun k : ℕ => ((List.range k).filter
      (fun a => decide (a ∈ Set.range rawRatCode))).length) :=
    list_length.comp ((Primrec.listFilter primrec_rawRat_range).comp list_range)
  apply Primrec₂.encode_iff.mp
  refine (h.comp₂ primrec_raw_mkRat).of_eq fun n d => ?_
  rw [← List.countP_eq_length_filter]
  congr 1
  funext k
  exact @Bool.decide_congr
    (k ∈ Set.range rawRatCode) (k ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
    (Classical.propDecidable _) (@Encodable.decidableRangeEncode ℚ Rat.instEncodable k) Iff.rfl

open Primrec in
private lemma primrec_graphAdj :
    Primrec (fun p : FinGraph × (ℕ × ℕ) => graphAdj p.1 p.2.1 p.2.2) := by
  let X := FinGraph × (ℕ × ℕ)
  have hu : Primrec (fun p : X => p.2.1) := fst.comp snd
  have hv : Primrec (fun p : X => p.2.2) := snd.comp snd
  have hn : Primrec (fun p : X => p.1.1) := fst.comp fst
  have he : Primrec (fun p : X => p.1.2) := snd.comp fst
  have hm : PrimrecRel (fun (l : List (ℕ × ℕ)) e => e ∈ l) :=
    Primrec.eq.exists_mem_list.of_eq (by intro l e; simp)
  have hp := (Primrec.eq.comp hu hv).not.and
    ((nat_lt.comp hu hn).and ((nat_lt.comp hv hn).and
      ((hm.comp he (hu.pair hv)).or (hm.comp he (hv.pair hu)))))
  exact hp.decide

private lemma primrec_bounded_forall {X : Type*} [Primcodable X]
    {p : ℕ → X → Prop} (hp : PrimrecRel p) {n : X → ℕ} (hn : Primrec n) :
    PrimrecPred (fun x => ∀ k < n x, p k x) :=
  (hp.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by intro x; simp)

open Primrec in
private lemma primrec_agrees :
    PrimrecRel (fun (a : List ℕ) (p : FinGraph × FinGraph) => agrees p.1 p.2 a) := by
  let X := List ℕ × (FinGraph × FinGraph)
  let Y := ℕ × (ℕ × X)
  let P (v : ℕ) (q : ℕ × X) :=
    q.1 < v → graphAdj q.2.2.1 q.1 v =
      graphAdj q.2.2.2 (q.2.1.getD q.1 0) (q.2.1.getD v 0)
  have hu : Primrec (fun q : Y => q.2.1) := fst.comp snd
  have hv : Primrec (fun q : Y => q.1) := fst
  have hx : Primrec (fun q : Y => q.2.2) := snd.comp snd
  have hl : Primrec (fun q : Y => q.2.2.1) := fst.comp hx
  have hh : Primrec (fun q : Y => q.2.2.2.1) := fst.comp (snd.comp hx)
  have hg : Primrec (fun q : Y => q.2.2.2.2) := snd.comp (snd.comp hx)
  have heq := Primrec.eq.comp (primrec_graphAdj.comp (hh.pair (hu.pair hv)))
    (primrec_graphAdj.comp (hg.pair (((list_getD 0).comp hl hu).pair ((list_getD 0).comp hl hv))))
  have hP : PrimrecRel P := ((nat_lt.comp hu hv).not.or heq).of_eq
    (fun _ => imp_iff_not_or.symm)
  have hN : Primrec (fun q : X => q.2.1.1) := fst.comp (fst.comp snd)
  have hQ : PrimrecRel (fun (u : ℕ) (p : X) => ∀ v < p.2.1.1, P v (u,p)) :=
    (primrec_bounded_forall hP (hN.comp snd)).primrecRel
  exact primrec_bounded_forall hQ hN

open Primrec in
private lemma primrec_assignments : Primrec₂ assignments := by
  have hs : Primrec₂ (fun (n : ℕ) (s : List (List ℕ)) =>
      (List.range n).flatMap (fun v => s.map (List.cons v))) :=
    (list_flatMap (list_range.comp fst) ((list_map (snd.comp fst)
      (list_cons.comp (snd.comp fst) snd).to₂).to₂)).to₂
  exact (nat_rec (const ([[]] : List (List ℕ))) (hs.comp₂ Primrec₂.left
    (snd.comp₂ Primrec₂.right))).of_eq (fun n k => by induction k <;> simp [assignments, *])

open Primrec in
private lemma primrec_goodCount : Primrec₂ goodCount := by
  classical
  have h := primrec_agrees.listFilter
  exact (list_length.comp (h.comp (primrec_assignments.comp (fst.comp snd) (fst.comp fst))
    Primrec.id)).to₂

private noncomputable def finiteProb (H G : FinGraph) : ℚ :=
  mkRat (goodCount H G : ℤ) (G.1 ^ H.1)

private lemma primrec_finiteProb : Primrec₂ finiteProb :=
  primrec_mkRat.comp₂ primrec_goodCount
    (primrec_pow.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.fst.comp₂ Primrec₂.left))

private def tolerance (H : FinGraph) (r : ℕ) : ℚ :=
  mkRat 1 (2 ^ (r + 1) * (H.1 ^ 2 + 1))

private lemma primrec_tolerance : Primrec₂ tolerance :=
  primrec_mkRat.comp₂ (Primrec₂.const _)
    (Primrec.nat_mul.comp₂
      (primrec_pow.comp₂ (Primrec₂.const 2) (Primrec.succ.comp₂ Primrec₂.right))
      (Primrec.succ.comp₂ (primrec_pow.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
        (Primrec₂.const 2))))

private lemma tolerance_pos (H : FinGraph) (r : ℕ) : 0 < tolerance H r := by
  rw [tolerance, Rat.mkRat_eq_div]
  positivity

private lemma tolerance_bound (H : FinGraph) (r : ℕ) :
    ((edgePairs H.1).card : ℝ) * (tolerance H r : ℝ) < (1 / 2 : ℝ) ^ r := by
  have hc : (edgePairs H.1).card ≤ H.1 ^ 2 := by
    simpa [pow_two] using (Finset.card_le_univ (edgePairs H.1))
  have hcr : ((edgePairs H.1).card : ℝ) ≤ (H.1 : ℝ) ^ 2 := by exact_mod_cast hc
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have he : (tolerance H r : ℝ) = 1 / (2 ^ (r + 1) * ((H.1 : ℝ) ^ 2 + 1)) := by
    unfold tolerance
    rw [Rat.mkRat_eq_div]
    push_cast
    rfl
  rw [he, div_pow, one_pow, mul_one_div, div_lt_div_iff₀ (by positivity) hp]
  rw [pow_succ, one_mul]
  have hb : ((edgePairs H.1).card : ℝ) < 2 * ((H.1 : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg (H.1 : ℝ)]
  convert mul_lt_mul_of_pos_right hb hp using 1
  ring

end OMA.Mo470307

open OMA.Mo470307 in
theorem OMA.solution : type_of% @OMA.S_mo_470307.main := by
  intro G N W hpos hG hN hc hW hlim
  let index (H : FinGraph) (r : ℕ) := N (tolerance H r) + 1
  let approx (H : FinGraph) (r : ℕ) := finiteProb H (G (index H r))
  have hi : Computable₂ index := Computable.succ.comp₂ (hN.comp₂ primrec_tolerance.to_comp)
  refine ⟨approx, primrec_finiteProb.to_comp.comp₂ Computable.fst (hG.comp₂ hi), ?_⟩
  intro H r
  let ε := tolerance H r
  let n := index H r
  let P (m : ℕ) := sampleProb H (stepGraphon (G m))
  let C : ℝ := (edgePairs H.1).card
  have hP : Tendsto P atTop (𝓝 (sampleProb H W)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (g := fun m => C * cutDist (stepGraphon (G m)) W)
    · intro m
      rw [Real.dist_eq]
      exact sample_cutDist H (step_isGraphon (G m)) hW
    · simpa only [mul_zero] using hlim.const_mul C
  have hn : N ε < n := Nat.lt_succ_self _
  have hev : ∀ᶠ m in atTop, |P n - P m| ≤ C * (ε : ℝ) := by
    filter_upwards [eventually_gt_atTop (N ε)] with m hm
    exact (sample_cutDist H (step_isGraphon (G n)) (step_isGraphon (G m))).trans
      (mul_le_mul_of_nonneg_left (hc ε (tolerance_pos H r) n m hn hm).le (by positivity))
  have hclose : |P n - sampleProb H W| ≤ C * (ε : ℝ) :=
    le_of_tendsto ((tendsto_const_nhds.sub hP).abs) hev
  have hEq : (approx H r : ℝ) = P n := by
    change (finiteProb H (G n) : ℝ) = sampleProb H (stepGraphon (G n))
    rw [finiteProb, Rat.mkRat_eq_div, step_sample H _ (hpos n)]
    push_cast
    rfl
  rw [hEq]
  exact hclose.trans_lt (tolerance_bound H r)
