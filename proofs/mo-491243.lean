import OMAStatements.S_mo_491243
import Mathlib

namespace OMA.P491243
open OMA.S_mo_491243 MeasureTheory

variable {n : ℕ}

theorem pd_contDiff {u : Space n → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin n) :
    ContDiff ℝ 1 (partialDeriv u i) := by
  unfold partialDeriv
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem pd_cont {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (partialDeriv u i) := by
  unfold partialDeriv
  exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem pd_supp {u : Space n → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (partialDeriv u i) := by
  unfold partialDeriv
  exact hu.fderiv_apply (𝕜 := ℝ) _

theorem ibp (w u v : Space n → ℝ) (hw : ContDiff ℝ 2 w) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (i : Fin n) :
    ∫ x, (w x * partialDeriv u i x) * partialDeriv v i x =
      - ∫ x, partialDeriv (fun y => w y * partialDeriv u i y) i x * v x := by
  have hg : ContDiff ℝ 1 (fun y => w y * partialDeriv u i y) :=
    (hw.of_le (by norm_num)).mul (pd_contDiff hu i)
  have hdv : HasCompactSupport (partialDeriv v i) := pd_supp hvc i
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y => w y * partialDeriv u i y) (g := v) (v := Pi.single i 1)
    ?_ ?_ ?_ (fun x _ => (hg.differentiable (by norm_num)) x) (fun x _ => (hv.differentiable (by norm_num)) x)
  · exact this
  · exact ((pd_cont (hg.of_le le_rfl) i).mul (hv.continuous)).integrable_of_hasCompactSupport (hvc.mul_left)
  · exact (hg.continuous.mul (pd_cont (hv.of_le (by norm_num)) i)).integrable_of_hasCompactSupport (hdv.mul_left)
  · exact (hg.continuous.mul hv.continuous).integrable_of_hasCompactSupport (hvc.mul_left)


theorem hcs_of {g F : Space n → ℝ} (hg : HasCompactSupport g)
    (h : ∀ x, x ∉ tsupport g → F x = 0) : HasCompactSupport F := by
  refine hg.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro x hx
  by_contra hx'
  exact hx (h x hx')

theorem pd_zero {u : Space n → ℝ} {x : Space n} (hx : x ∉ tsupport u) (i : Fin n) :
    partialDeriv u i x = 0 := by
  have : x ∉ tsupport (fun y => fderiv ℝ u y (Pi.single i 1)) :=
    fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)
  exact image_eq_zero_of_notMem_tsupport this

theorem pd_add {u v : Space n → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (t : ℝ)
    (i : Fin n) (x : Space n) :
    partialDeriv (fun x => u x + t * v x) i x = partialDeriv u i x + t * partialDeriv v i x := by
  unfold partialDeriv
  rw [fderiv_fun_add (hu x) ((hv x).const_mul t), fderiv_const_mul (hv x)]
  simp

theorem part2 (w f u v : Space n → ℝ) (hw : ContDiff ℝ 2 w) (hf : Continuous f)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (huc : HasCompactSupport u)
    (hvc : HasCompactSupport v) :
    HasDerivAt (fun t : ℝ => energy w f (fun x => u x + t * v x))
      (∫ x, v x * (w x * f x -
          (∑ i : Fin n, partialDeriv (fun y => w y * partialDeriv u i y) i x))) 0 := by
  have hwc : Continuous w := hw.continuous
  have huc' : Continuous u := hu.continuous
  have hvc' : Continuous v := hv.continuous
  have hdu := fun i => pd_cont (hu.of_le (by norm_num)) i
  have hdv := fun i => pd_cont (hv.of_le (by norm_num)) i
  set F0 : Space n → ℝ := fun x => w x * (1 / 2 * ∑ i, (partialDeriv u i x) ^ 2 + f x * u x) with hF0
  set A : Space n → ℝ := fun x => w x * (∑ i, partialDeriv u i x * partialDeriv v i x + f x * v x) with hA
  set B : Space n → ℝ := fun x => w x * (1 / 2 * ∑ i, (partialDeriv v i x) ^ 2) with hB
  have iF0 : Integrable F0 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [hF0]; fun_prop
    · refine hcs_of huc ?_
      intro x hx
      simp [hF0, pd_zero hx, image_eq_zero_of_notMem_tsupport hx]
  have iA : Integrable A := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [hA]; fun_prop
    · refine hcs_of hvc ?_
      intro x hx
      simp [hA, pd_zero hx, image_eq_zero_of_notMem_tsupport hx]
  have iB : Integrable B := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [hB]; fun_prop
    · refine hcs_of hvc ?_
      intro x hx
      simp [hB, pd_zero hx]
  have hE : (fun t : ℝ => energy w f (fun x => u x + t * v x)) =
      fun t => (∫ x, F0 x) + t * (∫ x, A x) + t ^ 2 * (∫ x, B x) := by
    funext t
    unfold energy
    have : ∀ x, w x * (1 / 2 * ∑ i, (partialDeriv (fun x => u x + t * v x) i x) ^ 2
        + f x * (u x + t * v x)) = F0 x + t * A x + t ^ 2 * B x := by
      intro x
      simp only [pd_add (hu.differentiable (by norm_num)) (hv.differentiable (by norm_num)), hF0, hA, hB]
      have : ∑ i, (partialDeriv u i x + t * partialDeriv v i x) ^ 2 =
          ∑ i, (partialDeriv u i x) ^ 2 + 2 * t * ∑ i, partialDeriv u i x * partialDeriv v i x
            + t ^ 2 * ∑ i, (partialDeriv v i x) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intros; ring
      rw [this]; ring
    simp only [this]
    rw [integral_add (f := fun x => F0 x + t * A x) (g := fun x => t ^ 2 * B x)
      (iF0.add (iA.const_mul t)) (iB.const_mul _), integral_add iF0 (iA.const_mul t),
      integral_const_mul, integral_const_mul]
  have hg : ∀ i, ContDiff ℝ 1 (fun y => w y * partialDeriv u i y) :=
    fun i => (hw.of_le (by norm_num)).mul (pd_contDiff hu i)
  have eA : ∀ x, A x = (∑ i, (w x * partialDeriv u i x) * partialDeriv v i x) + w x * f x * v x := by
    intro x
    simp only [hA]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intros; ring
    · ring
  have eR : ∀ x, v x * (w x * f x - ∑ i, partialDeriv (fun y => w y * partialDeriv u i y) i x)
      = w x * f x * v x - ∑ i, partialDeriv (fun y => w y * partialDeriv u i y) i x * v x := by
    intro x
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intros; ring
  have I1 : ∀ i, Integrable (fun x => (w x * partialDeriv u i x) * partialDeriv v i x) := fun i =>
    ((hwc.mul (hdu i)).mul (hdv i)).integrable_of_hasCompactSupport ((pd_supp hvc i).mul_left)
  have I2 : Integrable (fun x => w x * f x * v x) :=
    ((hwc.mul hf).mul hvc').integrable_of_hasCompactSupport (hvc.mul_left)
  have I3 : ∀ i, Integrable (fun x => partialDeriv (fun y => w y * partialDeriv u i y) i x * v x) :=
    fun i => ((pd_cont (hg i) i).mul hvc').integrable_of_hasCompactSupport (hvc.mul_left)
  have key : ∫ x, A x = ∫ x, v x * (w x * f x -
          (∑ i : Fin n, partialDeriv (fun y => w y * partialDeriv u i y) i x)) := by
    simp only [eA, eR]
    rw [integral_add (integrable_finsetSum _ fun i _ => I1 i) I2, integral_sub I2
      (integrable_finsetSum _ fun i _ => I3 i), integral_finsetSum _ fun i _ => I1 i,
      integral_finsetSum _ fun i _ => I3 i]
    simp only [ibp w u v hw hu hv hvc, Finset.sum_neg_distrib]
    ring
  rw [hE, ← key]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, A x)).const_add (∫ x, F0 x)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, B x))
  refine HasDerivAt.congr_deriv this ?_
  simp


theorem pd_mul {g h : Space n → ℝ} {x : Space n} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    partialDeriv (fun y => g y * h y) i x = partialDeriv g i x * h x + g x * partialDeriv h i x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hg hh]
  simp
  ring

theorem pd_const (c : ℝ) (i : Fin n) (x : Space n) : partialDeriv (fun _ => c) i x = 0 := by
  simp [partialDeriv]

theorem pd_coord (j i : Fin n) (x : Space n) :
    partialDeriv (fun y : Space n => y j) i x = if i = j then 1 else 0 := by
  have : HasFDerivAt (fun y : Space n => y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
  unfold partialDeriv
  rw [this.fderiv]
  simp [Pi.single_apply, eq_comm]

theorem part1_fwd (b : Space n → Space n)
    (h : ∃ w : Space n → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
        ∀ u : Space n → ℝ, ContDiff ℝ 2 u → ∀ x, weighted w u x = withDrift b u x) :
    ∃ φ : Space n → ℝ, ContDiff ℝ 2 φ ∧ ∀ x i, b x i = partialDeriv φ i x := by
  obtain ⟨w, hw, hpos, H⟩ := h
  refine ⟨fun x => Real.log (w x), hw.log (fun x => (hpos x).ne'), fun x j => ?_⟩
  have h1 := H (fun y => y j) (contDiff_apply ℝ ℝ j) x
  have hlap : laplacian (fun y : Space n => y j) x = 0 := by
    unfold laplacian
    apply Finset.sum_eq_zero
    intro i _
    have : partialDeriv (fun y : Space n => y j) i = fun _ => if i = j then 1 else 0 := by
      funext y; exact pd_coord j i y
    rw [this, pd_const]
  have hw1 : weighted w (fun y : Space n => y j) x = partialDeriv w j x / w x := by
    unfold weighted
    congr 1
    have : ∀ i, partialDeriv (fun y => w y * partialDeriv (fun y : Space n => y j) i y) i x =
        if i = j then partialDeriv w j x else 0 := by
      intro i
      have e : (fun y => w y * partialDeriv (fun y : Space n => y j) i y) =
          fun y => w y * (if i = j then 1 else 0) := by
        funext y; rw [pd_coord]
      rw [e]
      by_cases hij : i = j
      · subst hij; simp only [if_true, mul_one]
      · simp [hij, pd_const]
    simp [this]
  have hw2 : withDrift b (fun y : Space n => y j) x = b x j := by
    unfold withDrift
    rw [hlap]
    simp [pd_coord]
  rw [hw1, hw2] at h1
  have hd : partialDeriv (fun x => Real.log (w x)) j x = partialDeriv w j x / w x := by
    unfold partialDeriv
    have := ((hw.differentiable (by norm_num) x).hasFDerivAt).log (hpos x).ne'
    rw [this.fderiv]
    simp [div_eq_inv_mul]
  rw [hd, ← h1]


theorem part1_bwd (b : Space n → Space n)
    (h : ∃ φ : Space n → ℝ, ContDiff ℝ 2 φ ∧ ∀ x i, b x i = partialDeriv φ i x) :
    ∃ w : Space n → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
        ∀ u : Space n → ℝ, ContDiff ℝ 2 u → ∀ x, weighted w u x = withDrift b u x := by
  obtain ⟨φ, hφ, hb⟩ := h
  refine ⟨fun x => Real.exp (φ x), Real.contDiff_exp.comp hφ, fun x => Real.exp_pos _, ?_⟩
  intro u hu x
  have hwd : Differentiable ℝ (fun x => Real.exp (φ x)) :=
    (Real.contDiff_exp.comp hφ).differentiable (by norm_num)
  have hdw : ∀ i, partialDeriv (fun x => Real.exp (φ x)) i x =
      Real.exp (φ x) * partialDeriv φ i x := by
    intro i
    unfold partialDeriv
    have := ((hφ.differentiable (by norm_num) x).hasFDerivAt).exp
    rw [this.fderiv]
    simp
  have hterm : ∀ i, partialDeriv (fun y => Real.exp (φ y) * partialDeriv u i y) i x =
      Real.exp (φ x) * (partialDeriv φ i x * partialDeriv u i x +
        partialDeriv (partialDeriv u i) i x) := by
    intro i
    rw [pd_mul (hwd x) ((pd_contDiff hu i).differentiable (by norm_num) x), hdw]
    ring
  unfold weighted withDrift laplacian
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [hb]
  field_simp
  ring

end OMA.P491243

theorem OMA.solution : type_of% @OMA.S_mo_491243.main := by
  refine ⟨fun n b => ⟨OMA.P491243.part1_fwd b, OMA.P491243.part1_bwd b⟩, ?_⟩
  intro n w f u v hw hf hu hv huc hvc
  exact OMA.P491243.part2 w f u v hw hf hu hv huc hvc
