import OMAStatements.S_mo_116279
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

section Helpers

open OMA.S_mo_116279

private lemma measurable_matrix_det {m : Type*} [Fintype m] [DecidableEq m]
    {α : Type*} [MeasurableSpace α] (A : α → Matrix m m ℝ)
    (hA : ∀ i j, Measurable (fun x => A x i j)) :
    Measurable (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact (Finset.measurable_prod _ fun i _ => hA (σ i) i).const_smul _

private lemma measurable_matrix_adjugate {m : Type*} [Fintype m] [DecidableEq m]
    {α : Type*} [MeasurableSpace α] (A : α → Matrix m m ℝ)
    (hA : ∀ i j, Measurable (fun x => A x i j)) (i j : m) :
    Measurable (fun x => (A x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine measurable_matrix_det _ fun r s => ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne hr, hA r s]

private lemma measurable_pseudoEntry {k d : ℕ} (i : Fin d) (j : Fin k) :
    Measurable (pseudoEntry (k := k) (d := d) i j) := by
  unfold pseudoEntry
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.measurable_sum _ fun a _ => Measurable.mul (by fun_prop) ?_
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine Measurable.mul ?_ ?_
  · have hdet : Measurable (fun x : Fin k → Fin d → ℝ =>
        (Matrix.of x * (Matrix.of x).transpose).det) := by
      refine measurable_matrix_det _ fun r s => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.measurable_sum _ fun b _ => (by fun_prop)
    have hinv : (fun x : Fin k → Fin d → ℝ =>
        Ring.inverse (Matrix.of x * (Matrix.of x).transpose).det) =
        fun x => ((Matrix.of x * (Matrix.of x).transpose).det)⁻¹ := by
      ext x
      by_cases hx : (Matrix.of x * (Matrix.of x).transpose).det = 0 <;>
        simp [hx, Ring.inverse]
    rw [hinv]
    exact hdet.inv
  · refine measurable_matrix_adjugate _ (fun r s => ?_) a j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun b _ => (by fun_prop)

/-- adapted from `pi_gaussianReal_absolutelyContinuous` in proofs/mo-480192.lean -/
private lemma pi_gaussian_absolutelyContinuous_volume (p : ℕ) :
    Measure.pi (fun _ : Fin p => gaussianReal 0 1) ≪ (volume : Measure (Fin p → ℝ)) := by
  induction p with
  | zero =>
    have hfun : (fun _ : Fin 0 => gaussianReal 0 1) = (fun _ : Fin 0 => (volume : Measure ℝ)) :=
      funext fun i => i.elim0
    change Measure.pi (fun _ : Fin 0 => gaussianReal 0 1) ≪
      Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
    rw [hfun]
  | succ p ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
    have he1 : MeasurePreserving e
        (Measure.pi fun _ : Fin (p + 1) => gaussianReal 0 1)
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => gaussianReal 0 1)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => gaussianReal 0 1) 0
    have he2 : MeasurePreserving e
        (volume : Measure (Fin (p + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => (volume : Measure ℝ)) 0
    have hprod :
        (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => gaussianReal 0 1) ≪
        (volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    rw [← he1.symm.map_eq, ← he2.symm.map_eq]
    exact hprod.map e.symm.measurable

private lemma rowLaw_submodule_eq_zero (d : ℕ) (W : Submodule ℝ (Fin d → ℝ)) (hW : W ≠ ⊤) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) W = 0 :=
  pi_gaussian_absolutelyContinuous_volume d (Measure.addHaar_submodule volume W hW)

private lemma gram_det_ne_zero_iff_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (v : ι → Fin d → ℝ) :
    (Matrix.of v * (Matrix.of v).transpose).det ≠ 0 ↔ LinearIndependent ℝ v := by
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : (Matrix.of v * (Matrix.of v).transpose) *ᵥ c = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Pi.zero_apply]
      calc ∑ b, (∑ j, v a j * v b j) * c b
          = ∑ j, v a j * (∑ b, c b * v b j) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by
              have h0 : ∀ j, ∑ b, c b * v b j = 0 := fun j => by
                have := congrFun hc j
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
              simp [h0]
    have hinv := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    exact congrFun hinv i
  · intro hv hdet
    obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h0 : c ⬝ᵥ ((Matrix.of v * (Matrix.of v).transpose) *ᵥ c) = 0 := by
      rw [hmul, dotProduct_zero]
    have hsum : ∑ j : Fin d, ((∑ a : ι, c a * v a j) ^ 2) = 0 := by
      rw [← h0]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      calc ∑ j, (∑ a, c a * v a j) ^ 2
          = ∑ j, (∑ a, c a * v a j) * (∑ b, c b * v b j) := by simp_rw [sq]
        _ = ∑ a, c a * ∑ b, (∑ j, v a j * v b j) * c b := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              refine Finset.sum_congr rfl fun j _ => by ring
    have h_each : ∀ j : Fin d, ∑ a : ι, c a * v a j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp this
    have hc : ∑ a : ι, c a • v a = 0 := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_each j]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hv c hc))

private lemma measurableSet_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k d : ℕ} (f : ι → Fin k) :
    MeasurableSet {x : Fin k → Fin d → ℝ | LinearIndependent ℝ (fun a : ι => x (f a))} := by
  simp_rw [← gram_det_ne_zero_iff_linearIndependent]
  have hm : Measurable (fun x : Fin k → Fin d → ℝ =>
      (Matrix.of (fun a : ι => x (f a)) * (Matrix.of (fun a : ι => x (f a))).transpose).det) := by
    refine measurable_matrix_det _ fun r s => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun b _ => (by fun_prop)
  exact (measurableSet_singleton 0).preimage hm |>.compl

private lemma linearIndependent_fin_set_ae (k d : ℕ) (hkd : k < d) :
    ∀ s : Finset (Fin k), s.card ≤ k →
      ∀ᵐ x ∂matrixLaw k d, LinearIndependent ℝ (fun a : s => x a.1) := by
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    exact ae_of_all _ fun _ => linearIndependent_empty_type
  | @insert j s hj ih =>
    have hs_le : s.card ≤ k := (Finset.card_le_card (Finset.subset_insert j s)).trans hs
    have ih' := ih hs_le
    cases k with
    | zero => exact Fin.elim0 j
    | succ k' =>
      let μrow := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => Fin d → ℝ) j
      have hmp : MeasurePreserving e (matrixLaw (k' + 1) d)
          (μrow.prod (Measure.pi fun _ : Fin k' => μrow)) :=
        measurePreserving_piFinSuccAbove (fun _ => μrow) j


      let A : Set (Fin (k' + 1) → Fin d → ℝ) :=
        {x | LinearIndependent ℝ (fun a : (insert j s : Finset (Fin (k' + 1))) => x a.1)}
      let B : Set (Fin (k' + 1) → Fin d → ℝ) :=
        {x | LinearIndependent ℝ (fun a : s => x a.1)}
      have hA_meas : MeasurableSet A := measurableSet_linearIndependent (fun a : (insert j s : Finset (Fin (k' + 1))) => a.1)
      have hB_meas : MeasurableSet B := measurableSet_linearIndependent (fun a : s => a.1)
      have hB_ae : matrixLaw (k' + 1) d Bᶜ = 0 := by rwa [ae_iff] at ih'
      have h_diff_zero : matrixLaw (k' + 1) d (B \ A) = 0 := by
        have h_eq : matrixLaw (k' + 1) d (B \ A) =
            (μrow.prod (Measure.pi fun _ : Fin k' => μrow)) (e.symm ⁻¹' (B \ A)) := by
          rw [← hmp.map_eq, Measure.map_apply e.measurable ((hB_meas.diff hA_meas).preimage e.symm.measurable)]
          congr 1; ext x; simp [e]
        rw [h_eq, Measure.prod_apply_symm ((hB_meas.diff hA_meas).preimage e.symm.measurable)]
        refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun rest => ?_)
        · exact (measurable_measure_prodMk_right ((hB_meas.diff hA_meas).preimage e.symm.measurable)).aemeasurable
        · by_cases h_rest : LinearIndependent ℝ
              (fun a : s => j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1)
          · let W : Submodule ℝ (Fin d → ℝ) :=
              Submodule.span ℝ (Set.range (fun a : s =>
                j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1))
            have hW_ne_top : W ≠ ⊤ := by
              intro htop
              have hfin : Module.finrank ℝ (Fin d → ℝ) ≤ s.card := by
                calc Module.finrank ℝ (Fin d → ℝ)
                    = Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) := (finrank_top ℝ _).symm
                  _ = Module.finrank ℝ W := by rw [htop]
                  _ ≤ Fintype.card s := finrank_range_le_card _
                  _ = s.card := Fintype.card_coe s
              rw [Module.finrank_fin_fun] at hfin
              have hs_lt : s.card < k' + 1 := by
                have := Finset.card_insert_of_notMem hj ▸ hs
                omega
              omega
            have h_sub : (fun r => (r, rest)) ⁻¹' (e.symm ⁻¹' (B \ A)) ⊆ (W : Set (Fin d → ℝ)) := by
              intro r hr
              simp only [Set.mem_preimage, Set.mem_sdiff, A, B, Set.mem_ofPred_eq, e] at hr
              by_contra hrW
              apply hr.2
              have h_eq_fn : (fun a : s => e.symm (r, rest) a.1) =
                  (fun a : s => j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1) := by
                ext a b
                have ha_ne : a.1 ≠ j := fun h => hj (h ▸ a.2)
                obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha_ne
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, ← hi]
              rw [Fintype.linearIndependent_iff]
              intro c hc
              let j_mem : (insert j s : Finset (Fin (k' + 1))) := ⟨j, Finset.mem_insert_self j s⟩
              have h_sum_split : c j_mem • r + ∑ a : s, c ⟨a.1, Finset.mem_insert_of_mem a.2⟩ •
                  j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1 = 0 := by
                conv_rhs => rw [← hc]
                have h_ins_sum := Finset.sum_insert (s := s) (a := j) hj
                  (f := fun a => if h : a ∈ insert j s then c ⟨a, h⟩ • e.symm (r, rest) a else 0)
                have h_lhs : ∑ a : ↥(insert j s), c a • e.symm (r, rest) a.1 =
                    ∑ a ∈ insert j s, if h : a ∈ insert j s then c ⟨a, h⟩ • e.symm (r, rest) a else 0 := by
                  rw [← Finset.sum_coe_sort (insert j s)]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp [a.2]
                have h_rhs : ∑ a : s, c ⟨a.1, Finset.mem_insert_of_mem a.2⟩ •
                    j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1 =
                    ∑ a ∈ s, if h : a ∈ insert j s then c ⟨a, h⟩ • e.symm (r, rest) a else 0 := by
                  rw [← Finset.sum_coe_sort s]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [Finset.mem_insert_of_mem a.2, ↓reduceDIte]
                  congr 1
                  exact (congrFun h_eq_fn a).symm
                rw [h_lhs, h_ins_sum, ← h_rhs]
                congr 1
                simp only [Finset.mem_insert_self, ↓reduceDIte]
                congr 1
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              have hcj : c j_mem = 0 := by
                by_contra hcj_ne
                apply hrW
                have hr_eq : r = - (c j_mem)⁻¹ • ∑ a : s, c ⟨a.1, Finset.mem_insert_of_mem a.2⟩ •
                    j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1 := by
                  have h1 : c j_mem • r = - ∑ a : s, c ⟨a.1, Finset.mem_insert_of_mem a.2⟩ •
                      j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1 :=
                    eq_neg_of_add_eq_zero_left h_sum_split
                  calc r = (c j_mem)⁻¹ • (c j_mem • r) := by rw [inv_smul_smul₀ hcj_ne]
                    _ = _ := by rw [h1, smul_neg, neg_smul]
                rw [hr_eq]
                exact Submodule.smul_mem W _ (Submodule.sum_mem W fun a _ =>
                  Submodule.smul_mem W _ (Submodule.subset_span ⟨a, rfl⟩))
              have h_rest_sum : ∑ a : s, c ⟨a.1, Finset.mem_insert_of_mem a.2⟩ •
                  j.insertNth (α := fun _ => Fin d → ℝ) (0 : Fin d → ℝ) rest a.1 = 0 := by
                simpa [hcj] using h_sum_split
              have hc_s := Fintype.linearIndependent_iff.mp h_rest _ h_rest_sum
              intro a
              rcases Finset.mem_insert.mp a.2 with ha | ha
              · have : a = j_mem := Subtype.ext ha
                rw [this]
                exact hcj
              · exact hc_s ⟨a.1, ha⟩
            exact measure_mono_null h_sub (rowLaw_submodule_eq_zero d W hW_ne_top)
          · have h_empty : (fun r => (r, rest)) ⁻¹' (e.symm ⁻¹' (B \ A)) = ∅ := by
              ext r
              simp only [Set.mem_preimage, Set.mem_sdiff, B, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and, e]
              intro hrB _
              apply h_rest
              convert hrB using 1
              ext a b
              have ha_ne : a.1 ≠ j := fun h => hj (h ▸ a.2)
              obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha_ne
              simp [MeasurableEquiv.piFinSuccAbove_symm_apply, ← hi]
            change μrow ((fun r => (r, rest)) ⁻¹' (e.symm ⁻¹' (B \ A))) = 0
            rw [h_empty, measure_empty]
      have hAc : matrixLaw (k' + 1) d Aᶜ ≤ matrixLaw (k' + 1) d (B \ A) + matrixLaw (k' + 1) d Bᶜ := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x hx
        by_cases hxB : x ∈ B
        · exact Or.inl ⟨hxB, hx⟩
        · exact Or.inr hxB
      rw [ae_iff]
      exact le_antisymm (hAc.trans (by simp [h_diff_zero, hB_ae])) bot_le

private lemma ae_det_ne_zero (k d : ℕ) (hkd : k < d) :
    ∀ᵐ x ∂matrixLaw k d, (Matrix.of x * (Matrix.of x).transpose).det ≠ 0 := by
  have h := linearIndependent_fin_set_ae k d hkd Finset.univ (by simp)
  filter_upwards [h] with x hx
  rw [gram_det_ne_zero_iff_linearIndependent]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  exact Fintype.linearIndependent_iff.mp hx (fun a => c a.1) (by simpa [Finset.univ_eq_attach] using hc) ⟨i, Finset.mem_univ i⟩

open WithLp

private noncomputable def rowLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private noncomputable def gaussianWeight (r : ℝ) : ℝ := Real.exp (-(r ^ 2) / 2)

private noncomputable def gaussianConstant : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private lemma gaussianConstant_pos : 0 < gaussianConstant := by
  unfold gaussianConstant
  positivity

private lemma rowLaw_density (n : ℕ) :
    rowLaw n = volume.withDensity
      (fun x => ENNReal.ofReal (gaussianConstant ^ n * Real.exp (-(∑ i, x i ^ 2) / 2))) := by
  induction n with
  | zero =>
    simp only [pow_zero, Fintype.sum_empty, neg_zero, zero_div, Real.exp_zero, mul_one,
      ENNReal.ofReal_one]
    rw [show (fun _ : Fin 0 → ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    exact (Measure.pi_of_empty _ 0).trans (Measure.volume_pi_eq_dirac 0).symm
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hm : MeasurePreserving e (rowLaw (n+1)) ((gaussianReal 0 1).prod (rowLaw n)) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
    have hv : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let f : (Fin (n+1) → ℝ) → ℝ≥0∞ :=
      fun x => ENNReal.ofReal (gaussianConstant ^ (n+1) * Real.exp (-(∑ i, x i ^ 2) / 2))
    have hfun : Measurable f := by unfold f; fun_prop
    have hpush : (volume.withDensity f).map e =
        (volume : Measure (ℝ × (Fin n → ℝ))).withDensity (f ∘ e.symm) := by
      ext s hs
      rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
      calc
        ∫⁻ x in e ⁻¹' s, f x = ∫⁻ x, (s.indicator (f ∘ e.symm)) (e x) := by
          rw [← lintegral_indicator (e.measurable hs)]
          congr 1
          ext x
          by_cases hx : e x ∈ s <;> simp [Set.indicator, hx]
        _ = _ := by
          rw [hv.lintegral_comp ((hfun.comp e.symm.measurable).indicator hs), lintegral_indicator hs]
    change rowLaw (n+1) = volume.withDensity f
    rw [← e.map_measurableEquiv_injective.eq_iff, hm.map_eq, hpush, ih,
      gaussianReal_of_var_ne_zero _ one_ne_zero,
      prod_withDensity (measurable_gaussianPDF _ _) (by fun_prop),
      Measure.volume_eq_prod]
    congr 1
    ext ⟨x, y⟩
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
      gaussianConstant, Function.comp_apply, f]
    rw [← ENNReal.ofReal_mul (by positivity), Fin.sum_univ_succ]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ, pow_succ, neg_add, add_div, Real.exp_add]
    congr 1
    ring

private lemma stdGaussian_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) = volume.withDensity
      (fun x => ENNReal.ofReal (gaussianConstant ^ n * gaussianWeight ‖x‖)) := by
  rw [← map_pi_eq_stdGaussian]
  change (rowLaw n).map (WithLp.toLp 2) = _
  rw [rowLaw_density]
  let e := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have hv := e.symm
  ext s hs
  have ht : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hw : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianConstant ^ n * gaussianWeight ‖x‖)) := by
    unfold gaussianWeight
    fun_prop
  rw [Measure.map_apply ht hs, withDensity_apply _ (ht hs), withDensity_apply _ hs,
      ← lintegral_indicator (ht hs), ← lintegral_indicator hs, ← hv.lintegral_comp (hw.indicator hs)]
  congr 1
  ext x
  change (Set.indicator _ _ x) = (Set.indicator s _ (WithLp.toLp 2 x))
  by_cases hx : WithLp.toLp 2 x ∈ s <;>
    simp [Set.indicator, Set.mem_preimage, hx, gaussianWeight, EuclideanSpace.real_norm_sq_eq]

private lemma radial_integrable_iff (n : ℕ) (hn : 0 < n) (p : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p)) (stdGaussian _) ↔ p < n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hC : 0 < gaussianConstant ^ n := pow_pos gaussianConstant_pos _
  have hw : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianConstant ^ n * gaussianWeight ‖x‖)) := by
    unfold gaussianWeight
    fun_prop
  have hweight (x : EuclideanSpace ℝ (Fin n)) :
      0 ≤ gaussianConstant ^ n * gaussianWeight ‖x‖ := by
    exact mul_nonneg (pow_nonneg gaussianConstant_pos.le _) (Real.exp_pos _).le
  rw [stdGaussian_density, integrable_withDensity_iff_integrable_smul' hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hweight _), smul_eq_mul, mul_assoc]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne')]
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
    (fun r : ℝ => gaussianWeight r * r ^ (-p)) ‖x‖) volume ↔ _
  rw [integrable_fun_norm_addHaar (f := fun r : ℝ => gaussianWeight r * r ^ (-p)) volume]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have heq : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (n - 1) * (gaussianWeight r * r ^ (-p)) =
      r ^ ((n : ℝ) - 1 - p) * Real.exp (-(1/2) * r ^ 2) := by
    intro r hr
    have hr' : 0 < r := hr
    rw [show r ^ (n - 1) = r ^ ((n : ℝ) - 1) by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one],
      sub_eq_add_neg ((n : ℝ) - 1) p, Real.rpow_add hr', gaussianWeight]
    rw [show -(r ^ 2) / 2 = -(1/2) * r ^ 2 by ring]
    ring
  rw [IntegrableOn, integrable_congr (ae_restrict_of_forall_mem measurableSet_Ioi heq)]
  constructor
  · intro h
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ hx => hx.1
    have H := IntegrableOn.mono_set h hsub
    have H' : IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - 1 - p)) (Set.Ioo 0 1) := by
      refine (H.const_mul (Real.exp (1/2))).mono' (by fun_prop) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
      calc
        r ^ ((n : ℝ) - 1 - p) = r ^ ((n : ℝ) - 1 - p) * 1 := by ring
        _ ≤ r ^ ((n : ℝ) - 1 - p) * Real.exp (1/2 + -(1/2) * r ^ 2) := by
          have h_exp : 1 ≤ Real.exp (1/2 + -(1/2) * r ^ 2) := calc
            1 = Real.exp 0 := Real.exp_zero.symm
            _ ≤ _ := Real.exp_le_exp.mpr (by
              nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) hr.1.le])
          exact mul_le_mul_of_nonneg_left h_exp (Real.rpow_nonneg hr.1.le _)
        _ = _ := by rw [Real.exp_add]; ring
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp H'
    linarith
  · intro h
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)

private lemma radial_lintegral_finite_iff (n : ℕ) (hn : 0 < n) (p : ℝ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x‖ ^ (-p)) ∂stdGaussian _) < ⊤ ↔
      p < n := by
  rw [← radial_integrable_iff n hn p]
  have h : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p)) := by fun_prop
  exact ⟨fun hfin => ⟨h.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mpr hfin⟩,
    fun hi => (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mp hi.2⟩

private lemma radial_integral_formula (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : p < n) :
    (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-p) ∂stdGaussian _) =
      gaussianConstant ^ n * ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        ((1/2 : ℝ) ^ (-((n : ℝ) - p) / 2) * (1/2) * Real.Gamma (((n : ℝ) - p) / 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianConstant ^ n * gaussianWeight ‖x‖)) := by
    unfold gaussianWeight
    fun_prop
  have hweight (x : EuclideanSpace ℝ (Fin n)) :
      0 ≤ gaussianConstant ^ n * gaussianWeight ‖x‖ := by
    exact mul_nonneg (pow_nonneg gaussianConstant_pos.le _) (Real.exp_pos _).le
  rw [stdGaussian_density, integral_withDensity_eq_integral_toReal_smul hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hweight _), smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  change gaussianConstant ^ n * (∫ x : EuclideanSpace ℝ (Fin n),
    (fun r : ℝ => gaussianWeight r * r ^ (-p)) ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun r : ℝ => gaussianWeight r * r ^ (-p))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have heq : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (n - 1) * (gaussianWeight r * r ^ (-p)) =
      r ^ ((n : ℝ) - 1 - p) * Real.exp (-(1/2) * r ^ (2 : ℝ)) := by
    intro r hr
    have hr' : 0 < r := hr
    rw [show r ^ (n - 1) = r ^ ((n : ℝ) - 1) by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one],
      sub_eq_add_neg ((n : ℝ) - 1) p, Real.rpow_add hr', gaussianWeight, Real.rpow_two]
    rw [show -(r ^ 2) / 2 = -(1/2) * r ^ 2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num),
    show (n : ℝ) - 1 - p + 1 = n - p by ring]
  ring

/-- The second inverse radial moment follows from the Gamma recurrence. -/
private lemma radial_lintegral_two (n : ℕ) (hn : 2 ≤ n) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x‖ ^ (-(2 : ℝ))) ∂stdGaussian _) =
      if n = 2 then ⊤ else ENNReal.ofReal (1 / ((n : ℝ) - 2)) := by
  by_cases h : n = 2
  · rw [if_pos h]
    apply eq_top_iff.2
    by_contra! hfin
    exact (lt_irrefl (2 : ℝ)) (by simpa [h] using (radial_lintegral_finite_iff n (by omega) 2).mp hfin)
  rw [if_neg h, ← ofReal_integral_eq_lintegral_ofReal
    ((radial_integrable_iff n (by omega) 2).mpr (by exact_mod_cast (show 2 < n by omega)))
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h0 := radial_integral_formula n (by omega) 0 (by linarith)
  have h2 := radial_integral_formula n (by omega) 2 hn'
  simp only [neg_zero, Real.rpow_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
    sub_zero] at h0
  rw [h2]
  let t : ℝ := ((n : ℝ) - 2) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have he : (n : ℝ) / 2 = t + 1 := by dsimp [t]; ring
  have he' : -(n : ℝ) / 2 = -t + -1 := by dsimp [t]; ring
  rw [he, he', Real.Gamma_add_one ht.ne', Real.rpow_add (by norm_num : 0 < (1/2 : ℝ)),
    Real.rpow_neg_one] at h0
  have htwo : (n : ℝ) - 2 = 2 * t := by dsimp [t]; ring
  apply (eq_div_iff (by linarith : (n : ℝ) - 2 ≠ 0)).mpr
  rw [show -((n : ℝ) - 2) / 2 = -t by dsimp [t]; ring]
  rw [htwo, show 2 * t / 2 = t by ring]
  convert h0.symm using 1; ring

open scoped RealInnerProductSpace

private noncomputable def pseudoColumn {k d : ℕ} (j : Fin k)
    (x : Fin k → Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => pseudoEntry i j x)

private lemma measurable_pseudoColumn {k d : ℕ} (j : Fin k) :
    Measurable (pseudoColumn (d := d) j) := by
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_pseudoEntry i j)

private lemma pseudoColumn_dual {k d : ℕ} (j a : Fin k) (x : Fin k → Fin d → ℝ)
    (hx : (Matrix.of x * (Matrix.of x).transpose).det ≠ 0) :
    ⟪WithLp.toLp 2 (x a), pseudoColumn j x⟫ = if a = j then 1 else 0 := by
  let R := Matrix.of x
  have hi := Matrix.mul_nonsing_inv (R * R.transpose) (isUnit_iff_ne_zero.mpr hx)
  have h := congrFun (congrFun hi a) j
  rw [Matrix.mul_assoc, Matrix.one_apply] at h
  change _ = _ at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, pseudoColumn, pseudoEntry,
    Matrix.mul_apply, dotProduct, R, mul_comm] using h

private noncomputable def restSpan {k d : ℕ} (y : Fin k → Fin d → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun a => WithLp.toLp 2 (y a))

/-- A pseudoinverse column is the corresponding row residual divided by its squared norm. -/
private lemma pseudoColumn_norm {k d : ℕ} (j : Fin (k+1))
    (r : Fin d → ℝ) (y : Fin k → Fin d → ℝ)
    (hx : let x : Fin (k+1) → Fin d → ℝ := j.insertNth r y
          (Matrix.of x * (Matrix.of x).transpose).det ≠ 0) :
    ‖pseudoColumn j (j.insertNth r y)‖ =
      ‖(restSpan y)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 r)‖⁻¹ := by
  let x : Fin (k+1) → Fin d → ℝ := j.insertNth r y
  let q := pseudoColumn j x
  let W := restSpan y
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 r
  let P := Wᗮ.starProjection
  have hd (a : Fin (k+1)) : ⟪WithLp.toLp 2 (x a), q⟫ = if a = j then 1 else 0 :=
    pseudoColumn_dual j a x hx
  have hj : ⟪u, q⟫ = 1 := by simpa [x, u] using hd j
  have hrow (a : Fin k) : ⟪WithLp.toLp 2 (y a), q⟫ = 0 := by
    simpa [x, Fin.succAbove_ne] using hd (j.succAbove a)
  have hq : q ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨a, rfl⟩ := hv; exact hrow a
    | zero => simp
    | add a b ha hb ha' hb' => simp [inner_add_left, ha', hb']
    | smul c a ha ha' => simp [inner_smul_left, ha']
  let c (a : Fin (k+1)) := ((Matrix.of x * (Matrix.of x).transpose)⁻¹) a j
  have hsum : q = ∑ a, c a • WithLp.toLp 2 (x a) := by
    ext i
    simp [q, c, pseudoColumn, pseudoEntry, Matrix.mul_apply, mul_comm]
  have hzero (a : Fin k) : P (WithLp.toLp 2 (y a)) = 0 := by
    have hm : WithLp.toLp 2 (y a) ∈ W := Submodule.subset_span ⟨a, rfl⟩
    rw [show P = Wᗮ.starProjection from rfl, Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (W.le_orthogonal_orthogonal hm)]
    rfl
  have hq' : q = c j • P u := by
    calc
      q = P q := (Submodule.starProjection_eq_self_iff.mpr hq).symm
      _ = _ := by
        rw [hsum, map_sum, Fin.sum_univ_succAbove _ j]
        simp [x, u, hzero]
  have hu : ⟪u, P u⟫ = ‖P u‖ ^ 2 := by
    rw [real_inner_comm]
    exact Wᗮ.re_inner_starProjection_eq_normSq u
  have hc : c j * ‖P u‖ ^ 2 = 1 := by
    rw [← hu, ← real_inner_smul_right, ← hq']
    exact hj
  have hpos : 0 < ‖P u‖ := by
    by_contra! h
    have h' : ‖P u‖ = 0 := le_antisymm h (norm_nonneg _)
    simp [h'] at hc
  have hc' : c j = (‖P u‖ ^ 2)⁻¹ := by
    exact (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hpos.ne')).mp hc
  change ‖q‖ = ‖Wᗮ.orthogonalProjectionOnto u‖⁻¹
  have hpNorm : ‖Wᗮ.orthogonalProjectionOnto u‖ = ‖P u‖ := by
    rw [show P = Wᗮ.starProjection from rfl, Submodule.starProjection_apply]
    rfl
  rw [hpNorm, hq', norm_smul, hc', Real.norm_of_nonneg (by positivity)]
  field_simp

private lemma stdGaussian_projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) :
    (stdGaussian E).map W.orthogonalProjectionOnto = stdGaussian W := by
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((stdGaussian E).map W.orthogonalProjectionOnto) t =
        charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp only [W.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ = _ := by simp only [charFun_stdGaussian, Submodule.coe_norm]

private lemma projection_norm_lintegral {d n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hdim : Module.finrank ℝ W = n)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ‖W.orthogonalProjectionOnto (WithLp.toLp 2 x)‖ ∂rowLaw d) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), f ‖x‖ ∂stdGaussian _ := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let T : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  have h₁ : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (rowLaw d) (stdGaussian _) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h₂ : MeasurePreserving W.orthogonalProjectionOnto (stdGaussian _) (stdGaussian W) :=
    ⟨by fun_prop, stdGaussian_projection W⟩
  have h₃ : MeasurePreserving T (stdGaussian W) (stdGaussian _) :=
    ⟨T.continuous.measurable, stdGaussian_map T⟩
  simpa only [Function.comp_apply, LinearIsometryEquiv.norm_map] using
    ((h₃.comp h₂).comp h₁).lintegral_comp (hf.comp measurable_norm)

/-- Conditioning on the other rows gives the inverse radial law in the orthogonal complement. -/
private lemma pseudoColumn_lintegral {k d : ℕ} (hkd : k+1 < d) (j : Fin (k+1))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ‖pseudoColumn j x‖ ∂matrixLaw (k+1) d) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (d-k)), f (‖z‖⁻¹) ∂stdGaussian _ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin d → ℝ) j
  have : IsProbabilityMeasure (rowLaw d) := by unfold rowLaw; infer_instance
  let ν := Measure.pi (fun _ : Fin k => rowLaw d)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hmp : MeasurePreserving e (matrixLaw (k+1) d) ((rowLaw d).prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ => rowLaw d) j
  have hm : Measurable (fun x : Fin (k+1) → Fin d → ℝ => f ‖pseudoColumn j x‖) :=
    hf.comp (measurable_pseudoColumn j).norm
  have hm' : Measurable (fun z => f ‖pseudoColumn j (e.symm z)‖) := hm.comp e.symm.measurable
  rw [← hmp.symm.lintegral_comp hm, lintegral_prod_symm _ hm'.aemeasurable]
  have ha : ∀ᵐ z ∂(rowLaw d).prod ν, LinearIndependent ℝ (fun a => e.symm z a) := by
    rw [← hmp.map_eq, e.measurableEmbedding.ae_map_iff]
    simpa only [MeasurableEquiv.symm_apply_apply, ← gram_det_ne_zero_iff_linearIndependent]
      using ae_det_ne_zero (k+1) d hkd
  have hae : ∀ᵐ y ∂ν, ∀ᵐ r ∂rowLaw d, LinearIndependent ℝ (fun a => e.symm (r,y) a) := by
    apply (Measure.ae_ae_comm ?_).mp (Measure.ae_ae_of_ae_prod ha)
    exact (measurableSet_linearIndependent (id : Fin (k+1) → Fin (k+1))).preimage e.symm.measurable
  trans ∫⁻ _y, (∫⁻ z : EuclideanSpace ℝ (Fin (d-k)), f (‖z‖⁻¹) ∂stdGaussian _) ∂ν
  · apply lintegral_congr_ae
    filter_upwards [hae] with y hy
    obtain ⟨r₀, hr₀⟩ := hy.exists
    have hli : LinearIndependent ℝ y := by
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using
        hr₀.comp j.succAbove j.succAbove_right_injective
    have hli' := hli.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.ker)
    change LinearIndependent ℝ (fun a => WithLp.toLp 2 (y a)) at hli'
    have hdim : Module.finrank ℝ (restSpan y)ᗮ = d-k := by
      have hh := (restSpan y).finrank_add_finrank_orthogonal
      have hspan : Module.finrank ℝ (restSpan y) = k := by
        exact (finrank_span_eq_card hli').trans (Fintype.card_fin k)
      rw [hspan, finrank_euclideanSpace, Fintype.card_fin] at hh
      omega
    refine Eq.trans (lintegral_congr_ae ?_) (projection_norm_lintegral _ hdim (fun r => f r⁻¹)
      (hf.comp measurable_inv))
    filter_upwards [hy] with r hr
    have hr' := (gram_det_ne_zero_iff_linearIndependent _).mpr hr
    change f ‖pseudoColumn j (j.insertNth r y)‖ = _
    rw [pseudoColumn_norm j r y hr']
  · simp

private lemma rowLaw_neg (d : ℕ) : (rowLaw d).map (fun x => -x) = rowLaw d := by
  unfold rowLaw
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x i => -x i) = _
  have h (i : Fin d) : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have (i : Fin d) : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x : ℝ => -x)) := by
    rw [h i]
    infer_instance
  rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  exact congrArg Measure.pi (funext h)

private lemma pseudoEntry_neg {k d : ℕ} (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    pseudoEntry i j (-x) = -pseudoEntry i j x := by
  let R := Matrix.of x
  change ((-R).transpose * ((-R) * (-R).transpose)⁻¹) i j =
    -(R.transpose * (R * R.transpose)⁻¹) i j
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_apply]

private lemma pseudoEntry_mean {k d : ℕ} (i : Fin d) (j : Fin k) :
    (∫ x, pseudoEntry i j x ∂matrixLaw k d) = 0 := by
  have : ∀ a : Fin k, IsProbabilityMeasure ((rowLaw d).map (fun x => -x)) := by
    intro a
    rw [rowLaw_neg]
    unfold rowLaw
    infer_instance
  have hneg : (matrixLaw k d).map (fun x => -x) = matrixLaw k d := by
    change (Measure.pi (fun _ : Fin k => rowLaw d)).map (fun x a => -x a) = _
    rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable), matrixLaw]
    simp_rw [rowLaw_neg]
    rfl
  have hm := measurable_pseudoEntry i j
  have h := integral_map (μ := matrixLaw k d) (φ := fun x => -x) (f := pseudoEntry i j)
    measurable_neg.aemeasurable hm.aestronglyMeasurable
  rw [hneg] at h
  simp only [pseudoEntry_neg, integral_neg] at h
  linarith

private lemma pseudoEntry_permute {k d : ℕ} (e : Fin d ≃ Fin d) (i : Fin d) (j : Fin k)
    (x : Fin k → Fin d → ℝ) :
    pseudoEntry i j (fun a b => x a (e b)) = pseudoEntry (e i) j x := by
  let R := Matrix.of x
  have hgram : (R.submatrix id e) * (R.submatrix id e).transpose = R * R.transpose := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  unfold pseudoEntry
  change ((R.submatrix id e).transpose *
    ((R.submatrix id e) * (R.submatrix id e).transpose)⁻¹) i j = _
  rw [hgram]
  rfl

private lemma pseudoEntry_map_eq {k d : ℕ} (i i' : Fin d) (j : Fin k) :
    (matrixLaw k d).map (pseudoEntry i j) = (matrixLaw k d).map (pseudoEntry i' j) := by
  classical
  let e := Equiv.swap i i'
  let T := fun (x : Fin k → Fin d → ℝ) a b => x a (e b)
  have hrow : MeasurePreserving (fun (x : Fin d → ℝ) b => x (e b)) (rowLaw d) (rowLaw d) := by
    exact (measurePreserving_piCongrLeft (α := fun _ : Fin d => ℝ)
      (fun _ => gaussianReal 0 1) e).symm
  have : IsProbabilityMeasure (rowLaw d) := by unfold rowLaw; infer_instance
  have hmat : MeasurePreserving T (matrixLaw k d) (matrixLaw k d) :=
    measurePreserving_pi _ _ (fun _ => hrow)
  calc
    (matrixLaw k d).map (pseudoEntry i j) =
        ((matrixLaw k d).map T).map (pseudoEntry i j) := by rw [hmat.map_eq]
    _ = (matrixLaw k d).map (pseudoEntry i' j) := by
      rw [Measure.map_map (measurable_pseudoEntry i j) hmat.measurable]
      congr 1
      ext x
      simpa [T, e] using pseudoEntry_permute e i j x

private lemma pseudoColumn_pow_lintegral {k d : ℕ} (hkd : k+1 < d) (j : Fin (k+1)) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖pseudoColumn j x‖ ^ p) ∂matrixLaw (k+1) d) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (d-k)), ENNReal.ofReal (‖z‖ ^ (-(p : ℝ))) ∂stdGaussian _ := by
  rw [pseudoColumn_lintegral hkd j (fun r => ENNReal.ofReal (r ^ p)) (by fun_prop)]
  simp_rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]

private lemma pseudoEntry_integrable {k d : ℕ} (hkd : k+1 < d) (i : Fin d) (j : Fin (k+1)) :
    Integrable (pseudoEntry i j) (matrixLaw (k+1) d) := by
  refine ⟨(measurable_pseudoEntry i j).aestronglyMeasurable, ?_⟩
  have hfin : (∫⁻ x, ENNReal.ofReal ‖pseudoColumn j x‖ ∂matrixLaw (k+1) d) < ⊤ := by
    have hl := pseudoColumn_pow_lintegral hkd j 1
    simp only [pow_one, Nat.cast_one] at hl
    rw [hl, radial_lintegral_finite_iff (d-k) (by omega)]
    exact_mod_cast (show 1 < d-k by omega)
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (pseudoColumn j x) i)

private lemma pseudoEntry_nongaussian {k d : ℕ} (hkd : k+1 < d) (i : Fin d) (j : Fin (k+1))
    (m : ℝ) (v : ℝ≥0) : (matrixLaw (k+1) d).map (pseudoEntry i j) ≠ gaussianReal m v := by
  intro h
  let p := d-k
  have hp : p ≠ 0 := by dsimp [p]; omega
  have hentry (a : Fin d) : MemLp (pseudoEntry a j) (p : ℝ≥0∞) (matrixLaw (k+1) d) := by
    have hm := measurable_pseudoEntry a j
    have hgauss : (matrixLaw (k+1) d).map (pseudoEntry a j) = gaussianReal m v :=
      (pseudoEntry_map_eq a i j).trans h
    have hmLp : MemLp id (p : ℝ≥0∞) ((matrixLaw (k+1) d).map (pseudoEntry a j)) := by
      rw [hgauss]
      exact memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top p)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mp hmLp
  have hvec : MemLp (fun x a => pseudoEntry a j x) (p : ℝ≥0∞) (matrixLaw (k+1) d) :=
    memLp_pi_iff.mpr hentry
  have hcol : MemLp (pseudoColumn j) (p : ℝ≥0∞) (matrixLaw (k+1) d) := by
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
    exact T.lipschitz.comp_memLp T.map_zero hvec
  have hfin := (hasFiniteIntegral_iff_ofReal
    (ae_of_all (matrixLaw (k+1) d) (fun x => pow_nonneg (norm_nonneg (pseudoColumn j x)) p))).mp
      (hcol.integrable_norm_pow hp).2
  rw [pseudoColumn_pow_lintegral hkd j p, radial_lintegral_finite_iff (d-k) (by omega)] at hfin
  exact lt_irrefl (p : ℝ) hfin

/-- Permuting the input columns makes the squared entries of each inverse column have equal means. -/
private lemma pseudoEntry_variance {k d : ℕ} (hkd : k+1 < d) (i : Fin d) (j : Fin (k+1)) :
    evariance (pseudoEntry i j) (matrixLaw (k+1) d) =
      if d = (k+1)+1 then ⊤ else ENNReal.ofReal (1 / ((d : ℝ) * (d - ((k+1 : ℕ) : ℝ) - 1))) := by
  let μ := matrixLaw (k+1) d
  let s := fun a : Fin d => ∫⁻ x, ENNReal.ofReal ((pseudoEntry a j x) ^ 2) ∂μ
  have hsame (a : Fin d) : s a = s i := by
    let g := fun t : ℝ => ENNReal.ofReal (t ^ 2)
    have hmg : Measurable g := by unfold g; fun_prop
    change (∫⁻ x, g (pseudoEntry a j x) ∂μ) = ∫⁻ x, g (pseudoEntry i j x) ∂μ
    rw [← lintegral_map hmg (measurable_pseudoEntry a j),
        ← lintegral_map hmg (measurable_pseudoEntry i j),
        pseudoEntry_map_eq a i j]
  have hsum :
      (∫⁻ x, ENNReal.ofReal (‖pseudoColumn j x‖ ^ 2) ∂μ) = (d : ℝ≥0∞) * s i := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    change (∫⁻ x, ENNReal.ofReal (∑ a : Fin d, (pseudoEntry a j x) ^ 2) ∂μ) = _
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum _ (fun a _ => ((measurable_pseudoEntry a j).pow_const 2).ennreal_ofReal)]
    change ∑ a : Fin d, s a = _
    simp_rw [hsame]
    simp [nsmul_eq_mul]
  have he := (hsum.symm.trans (pseudoColumn_pow_lintegral hkd j 2)).trans
      (radial_lintegral_two (d-k) (by omega))
  have hd : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [evariance_eq_lintegral_ofReal, pseudoEntry_mean]
  simp only [sub_zero]
  change s i = _
  by_cases h : d = (k+1)+1
  · rw [if_pos h]
    rw [if_pos (by omega : d-k = 2)] at he
    rcases ENNReal.mul_eq_top.mp he with hfin | hinf
    · exact hfin.2
    · exact (ENNReal.natCast_ne_top d hinf.1).elim
  · rw [if_neg h]
    rw [if_neg (by omega : d-k ≠ 2)] at he
    have hpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    apply (ENNReal.mul_right_inj hd (ENNReal.natCast_ne_top d)).mp
    rw [he, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hpos.le, Nat.cast_sub (by omega : k ≤ d), Nat.cast_add, Nat.cast_one]
    congr 1
    have hgap : (2 : ℝ) < (d : ℝ) - k := by
      have : ((k+1+1 : ℕ) : ℝ) < d := by exact_mod_cast (show k+1+1 < d by omega)
      push_cast at this
      linarith
    field_simp [hpos.ne', (show (d : ℝ) - k - 2 ≠ 0 by linarith),
      (show (d : ℝ) - (k + 1) - 1 ≠ 0 by linarith)]
    ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_116279.main := by
  intro k d hk hkd
  refine ⟨ae_det_ne_zero k d hkd, fun i j => ⟨measurable_pseudoEntry i j, ?_⟩⟩
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨pseudoEntry_nongaussian hkd i j, pseudoEntry_integrable hkd i j,
      pseudoEntry_mean i j, pseudoEntry_variance hkd i j⟩
