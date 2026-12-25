import OMAStatements.S_mo_272294

open OMA.S_mo_272294

namespace OMA.P_mo_272294

/-! ### Lifting lines in ℝ⁴ to vectors -/

/-- the projection matrix onto the line spanned by w -/
noncomputable def Pr {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w

lemma dp_pos {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have h1 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h1 fun h2 => h (dotProduct_self_eq_zero.1 h2.symm)

lemma Pr_smul {m : ℕ} (w : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) : Pr (c • w) = Pr w := by
  ext i j
  simp only [Pr, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    smul_dotProduct, dotProduct_smul]
  by_cases h : w ⬝ᵥ w = 0
  · simp [h]
  · field_simp

lemma Pr_mulVec {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) (v : Fin m → ℝ) :
    (Pr w).mulVec v = ((w ⬝ᵥ v) / (w ⬝ᵥ w)) • w := by
  ext i
  simp only [Pr, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.smul_apply]
  rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Pr_inj {m : ℕ} {w v : Fin m → ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (h : Pr w = Pr v) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • w := by
  have h1 := Pr_mulVec hw v
  have h2 := Pr_mulVec hv v
  rw [h, h2, div_self (dp_pos hv).ne', one_smul] at h1
  refine ⟨_, ?_, h1⟩
  rintro h0
  rw [h0, zero_smul] at h1
  exact hv h1

lemma Pr_cont {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) :
    ContinuousAt (Pr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) w := by
  have h1 : ContinuousAt (fun w : Fin m → ℝ => (w ⬝ᵥ w)⁻¹) w :=
    ContinuousAt.inv₀ (Continuous.dotProduct continuous_id continuous_id).continuousAt
      (dp_pos h).ne'
  have h2 : ContinuousAt (fun w : Fin m → ℝ => Matrix.vecMulVec w w) w :=
    (Continuous.matrix_vecMulVec continuous_id continuous_id).continuousAt
  exact h1.smul h2

/-- unit vectors -/
abbrev USph (m : ℕ) := {w : Fin m → ℝ // w ⬝ᵥ w = 1}

lemma USph.ne {m : ℕ} (w : USph m) : (w : Fin m → ℝ) ≠ 0 := by
  intro h
  have := w.2
  rw [h] at this
  simp at this

instance (m : ℕ) : MulAction ℤˣ (USph m) where
  smul u w := ⟨((u : ℤ) : ℝ) • (w : Fin m → ℝ), by
    rw [smul_dotProduct, dotProduct_smul, w.2]
    rcases Int.units_eq_one_or u with h | h <;> simp [h]⟩
  one_smul w := Subtype.ext (by
    change (((1 : ℤˣ) : ℤ) : ℝ) • (w : Fin m → ℝ) = w
    simp)
  mul_smul u v w := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) • (w : Fin m → ℝ) = ((u : ℤ) : ℝ) • ((v : ℤ) : ℝ) • (w : Fin m → ℝ)
    rw [smul_smul]; push_cast; rfl)

lemma USph.smul_def {m : ℕ} (u : ℤˣ) (w : USph m) :
    ((u • w : USph m) : Fin m → ℝ) = ((u : ℤ) : ℝ) • (w : Fin m → ℝ) := rfl

instance (m : ℕ) : CompactSpace (USph m) := by
  suffices h : IsCompact {w : Fin m → ℝ | w ⬝ᵥ w = 1} from isCompact_iff_compactSpace.1 h
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (Continuous.dotProduct continuous_id continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : w i * w i ≤ w ⬝ᵥ w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [show w ⬝ᵥ w = 1 from hw] at h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

lemma Pr_unit {m : ℕ} (w : USph m) : Pr (w : Fin m → ℝ) = Matrix.vecMulVec (w : Fin m → ℝ) w := by
  rw [Pr, w.2, inv_one, one_smul]

/-- A continuous family of lines over a simply connected space lifts to unit vectors. -/
lemma line_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {m : ℕ} (c : A → Matrix (Fin m) (Fin m) ℝ) (hc : Continuous c)
    (h : ∀ a, ∃ w : Fin m → ℝ, w ≠ 0 ∧ c a = Pr w) :
    ∃ g : A → (Fin m → ℝ), Continuous g ∧ ∀ a, g a ⬝ᵥ g a = 1 ∧ c a = Pr (g a) := by
  let π : USph m → Set.range (fun w : USph m => Pr (w : Fin m → ℝ)) :=
    Set.rangeFactorization _
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.2 fun w =>
      (Pr_cont w.ne).comp continuous_subtype_val.continuousAt
  have hπ : Topology.IsQuotientMap π :=
    hπc.isClosedMap.isQuotientMap hπc Set.rangeFactorization_surjective
  have hcov : IsQuotientCoveringMap π ℤˣ := by
    refine ⟨hπ, ⟨?_⟩, ?_, ?_⟩
    · intro u
      exact Continuous.subtype_mk ((continuous_subtype_val (p := fun w : Fin m → ℝ => w ⬝ᵥ w = 1)).const_smul ((u : ℤ) : ℝ)) _
    · intro a b
      constructor
      · intro hab
        obtain ⟨t, _, ht⟩ := Pr_inj b.ne a.ne (congrArg Subtype.val hab).symm
        have h1 := a.2
        rw [ht, smul_dotProduct, dotProduct_smul, b.2] at h1
        simp only [smul_eq_mul, mul_one] at h1
        rcases mul_self_eq_one_iff.1 h1 with h2 | h2
        · exact ⟨1, Subtype.ext (by
            change ((1 : ℤˣ) • b : USph m).1 = _; rw [USph.smul_def, ht, h2]; simp)⟩
        · exact ⟨-1, Subtype.ext (by
            change ((-1 : ℤˣ) • b : USph m).1 = _; rw [USph.smul_def, ht, h2]; simp)⟩
      · rintro ⟨u, rfl⟩
        refine Subtype.ext ?_
        change Pr ((u • b : USph m) : Fin m → ℝ) = Pr (b : Fin m → ℝ)
        rw [USph.smul_def, Pr_smul]
        exact_mod_cast u.ne_zero
    · intro e
      refine ⟨{w | 0 < (w : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ)}, ?_, ?_⟩
      · refine (isOpen_lt continuous_const
          (Continuous.dotProduct continuous_subtype_val continuous_const)).mem_nhds ?_
        change 0 < (e : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ)
        rw [e.2]; exact one_pos
      · rintro u ⟨_, ⟨w, hw, rfl⟩, hw'⟩
        rcases Int.units_eq_one_or u with h | h
        · exact h
        · exfalso
          subst h
          have h1 : 0 < ((-1 : ℤˣ) • w : USph m).1 ⬝ᵥ (e : Fin m → ℝ) := hw'
          have h2 : 0 < (w : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ) := hw
          rw [USph.smul_def, smul_dotProduct] at h1
          simp at h1
          linarith
  have hmem : ∀ a, ∃ w : USph m, Pr (w : Fin m → ℝ) = c a := by
    intro a
    obtain ⟨w, hw, hca⟩ := h a
    have hp := dp_pos hw
    refine ⟨⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, ?_⟩, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · change Pr ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = _
      rw [Pr_smul _ (inv_ne_zero (Real.sqrt_pos.2 hp).ne'), hca]
  let f : C(A, Set.range (fun w : USph m => Pr (w : Fin m → ℝ))) :=
    ⟨fun a => ⟨c a, hmem a⟩, Continuous.subtype_mk hc _⟩
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := hmem a₀
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hcov.isCoveringMap.existsUnique_continuousMap_lifts f a₀ e₀
    (Subtype.ext he₀)
  refine ⟨fun a => (g a : Fin m → ℝ), continuous_subtype_val.comp g.continuous, fun a =>
    ⟨(g a).2, ?_⟩⟩
  have := congrArg Subtype.val (congrFun hg a)
  exact this.symm

/-! ### The spinor line of a rotation of ℝ³ -/

/-- the symmetric matrix which is 4 k kᵀ for the rotation given by the unit quaternion k -/
def Sp (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + R 0 0 + R 1 1 + R 2 2, R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1;
     R 2 1 - R 1 2, 1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0;
     R 0 2 - R 2 0, R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1;
     R 1 0 - R 0 1, R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2]

lemma Sp_minor (R : Matrix (Fin 3) (Fin 3) ℝ) (h1 : R.transpose * R = 1) (h2 : R.det = 1)
    (j i k : Fin 4) : Sp R j j * Sp R i k = Sp R i j * Sp R j k := by
  have h1' : R * R.transpose = 1 := mul_eq_one_comm.1 h1
  have h3 : R.adjugate = R.transpose := by
    have h4 : R * R.adjugate = 1 := by rw [Matrix.mul_adjugate, h2, one_smul]
    calc R.adjugate = (R.transpose * R) * R.adjugate := by rw [h1, one_mul]
      _ = R.transpose := by rw [mul_assoc, h4, mul_one]
  have hc : ∀ i j, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    rw [← h1, Matrix.mul_apply, Fin.sum_univ_three]; rfl
  have hr : ∀ i j, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    rw [← h1', Matrix.mul_apply, Fin.sum_univ_three]; rfl
  have ha : ∀ i j, R.adjugate i j = R j i := fun i j => by rw [h3]; rfl
  rw [Matrix.adjugate_fin_three] at ha
  have hc00 := hc 0 0
  have hr00 := hr 0 0
  simp only [Matrix.one_apply_eq, ne_eq] at hc00 hr00
  have hc01 := hc 0 1
  have hr01 := hr 0 1
  rw [Matrix.one_apply_ne (by decide)] at hc01 hr01
  have hc02 := hc 0 2
  have hr02 := hr 0 2
  rw [Matrix.one_apply_ne (by decide)] at hc02 hr02
  have hc11 := hc 1 1
  have hr11 := hr 1 1
  simp only [Matrix.one_apply_eq, ne_eq] at hc11 hr11
  have hc12 := hc 1 2
  have hr12 := hr 1 2
  rw [Matrix.one_apply_ne (by decide)] at hc12 hr12
  have hc22 := hc 2 2
  have hr22 := hr 2 2
  simp only [Matrix.one_apply_eq, ne_eq] at hc22 hr22
  have ha00 := ha 0 0
  have ha01 := ha 0 1
  have ha02 := ha 0 2
  have ha10 := ha 1 0
  have ha11 := ha 1 1
  have ha12 := ha 1 2
  have ha20 := ha 2 0
  have ha21 := ha 2 1
  have ha22 := ha 2 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha00 ha01 ha02 ha10 ha11 ha12 ha20 ha21 ha22
  clear ha hc hr h3 h1 h1' h2
  fin_cases j <;> fin_cases i <;> fin_cases k
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hr00 + (-1) * hc11 + (-1) * hc22 + (-2) * ha00
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc01 + (1) * hr01 + (-1) * ha01 + (-1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc02 + (1) * hr02 + (-1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc01 + (1) * hr01 + (-1) * ha01 + (-1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc00 + (1) * hr11 + (-1) * hc22 + (-2) * ha11
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc12 + (1) * hr12 + (-1) * ha12 + (-1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc02 + (1) * hr02 + (-1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc12 + (1) * hr12 + (-1) * ha12 + (-1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hr00 + (-1) * hr11 + (1) * hc22 + (-2) * ha22
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hr00 + (-1) * hc11 + (-1) * hc22 + (-2) * ha00
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc02 + (-1) * hr02 + (1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc01 + (1) * hr01 + (-1) * ha01 + (1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc02 + (-1) * hr02 + (1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hr00 + (-1) * hr11 + (1) * hc22 + (2) * ha22
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc12 + (-1) * hr12 + (-1) * ha12 + (-1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc01 + (1) * hr01 + (-1) * ha01 + (1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc12 + (-1) * hr12 + (-1) * ha12 + (-1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc00 + (1) * hr11 + (-1) * hc22 + (2) * ha11
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc00 + (1) * hr11 + (-1) * hc22 + (-2) * ha11
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc12 + (1) * hr12 + (-1) * ha12 + (1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc01 + (-1) * hr01 + (-1) * ha01 + (1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc12 + (1) * hr12 + (-1) * ha12 + (1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hr00 + (-1) * hr11 + (1) * hc22 + (2) * ha22
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc02 + (-1) * hr02 + (-1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc01 + (-1) * hr01 + (-1) * ha01 + (1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc02 + (-1) * hr02 + (-1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hr00 + (-1) * hc11 + (-1) * hc22 + (2) * ha00
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hr00 + (-1) * hr11 + (1) * hc22 + (-2) * ha22
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc12 + (-1) * hr12 + (-1) * ha12 + (1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc02 + (1) * hr02 + (1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hc12 + (-1) * hr12 + (-1) * ha12 + (1) * ha21
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc00 + (1) * hr11 + (-1) * hc22 + (2) * ha11
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc01 + (-1) * hr01 + (-1) * ha01 + (-1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc02 + (1) * hr02 + (1) * ha02 + (-1) * ha20
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (-1) * hc01 + (-1) * hr01 + (-1) * ha01 + (-1) * ha10
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linear_combination (1) * hr00 + (-1) * hc11 + (-1) * hc22 + (2) * ha00
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring
  · (simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring

lemma Sp_trace (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Sp R 0 0 + Sp R 1 1 + Sp R 2 2 + Sp R 3 3 = 4 := by
  simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  ring

lemma Sp_symm (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) : Sp R i j = Sp R j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma Sp_line (R : Matrix (Fin 3) (Fin 3) ℝ) (h1 : R.transpose * R = 1) (h2 : R.det = 1) :
    ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ (4 : ℝ)⁻¹ • Sp R = Pr w := by
  have hm := Sp_minor R h1 h2
  have ht := Sp_trace R
  obtain ⟨j, hj⟩ : ∃ j, Sp R j j ≠ 0 := by
    by_contra h
    push Not at h
    rw [h, h, h, h] at ht
    norm_num at ht
  have hd : (fun i => Sp R i j) ⬝ᵥ (fun i => Sp R i j) = 4 * Sp R j j := by
    have e : ∀ i, Sp R i j * Sp R i j = Sp R j j * Sp R i i := fun i => by
      rw [hm j i i, Sp_symm R j i]
    simp only [dotProduct, e, Fin.sum_univ_four]
    linear_combination Sp R j j * ht
  refine ⟨fun i => Sp R i j, fun h => hj (congrFun h j), ?_⟩
  ext i k
  simp only [Pr, hd, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Sp_symm R k j, ← hm j i k]
  field_simp

/-! ### Quaternion multiplications are rotations -/

lemma so_mem {A : Matrix (Fin 4) (Fin 4) ℝ} :
    A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ↔ A.transpose * A = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']

lemma det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
      A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
    A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
    A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
    A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
      A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

lemma dp4 (q : Fin 4 → ℝ) : q ⬝ᵥ q = q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 := by
  simp [dotProduct, Fin.sum_univ_four]

lemma Lq_so {q : Fin 4 → ℝ} (h : q ⬝ᵥ q = 1) : Lq q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [dp4] at h
  rw [so_mem]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Lq] <;> linarith
  · rw [det4]
    simp only [Lq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 + 1) * h

lemma Rq_so {q : Fin 4 → ℝ} (h : q ⬝ᵥ q = 1) : Rq q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [dp4] at h
  rw [so_mem]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Rq] <;> linarith
  · rw [det4]
    simp only [Rq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 + 1) * h

/-! ### Reduction to rotations of ℝ³ -/

/-- first column of A, as a quaternion -/
def c0 (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ := fun i => A i 0

/-- the rotation of ℝ³ obtained by dividing A by its value at 1 -/
def red (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ((Lq (c0 A)).transpose * A) i.succ j.succ

lemma c0_unit {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.transpose * A = 1) : c0 A ⬝ᵥ c0 A = 1 := by
  have := congrFun (congrFun hA 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  exact this

lemma red_so {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (red A).transpose * red A = 1 ∧ (red A).det = 1 := by
  obtain ⟨h1, h2⟩ := so_mem.1 hA
  have hu := c0_unit h1
  obtain ⟨k1, k2⟩ := so_mem.1 (Lq_so hu)
  set B := (Lq (c0 A)).transpose * A with hB
  have b1 : B.transpose * B = 1 := by
    have k3 : Lq (c0 A) * (Lq (c0 A)).transpose = 1 := mul_eq_one_comm.1 k1
    rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc, ← mul_assoc (Lq (c0 A)),
      k3, one_mul, h1]
  have b2 : B.det = 1 := by rw [hB, Matrix.det_mul, Matrix.det_transpose, k2, h2, one_mul]
  have b3 : ∀ i, B i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hu' := hu
    rw [dp4] at hu'
    rw [hB, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [c0] at hu'
    fin_cases i <;> simp [Lq, c0] <;> linarith
  have e : ∀ i j, B 0 i * B 0 j + B 1 i * B 1 j + B 2 i * B 2 j + B 3 i * B 3 j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j
    rw [← b1, Matrix.mul_apply, Fin.sum_univ_four]; rfl
  have b00 : B 0 0 = 1 := by rw [b3]; simp
  have b10 : B 1 0 = 0 := by rw [b3]; simp
  have b20 : B 2 0 = 0 := by rw [b3]; simp
  have b30 : B 3 0 = 0 := by rw [b3]; simp
  have b4 : ∀ j : Fin 3, B 0 j.succ = 0 := by
    intro j
    have := e 0 j.succ
    rw [b00, b10, b20, b30, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm] at this
    linarith
  have hr : ∀ i j, red A i j = B i.succ j.succ := fun i j => rfl
  constructor
  · ext i j
    have := e i.succ j.succ
    rw [b4, b4] at this
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, hr]
    have h01 : (1 : Matrix (Fin 4) (Fin 4) ℝ) i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp [Matrix.one_apply]
    rw [h01] at this
    rw [← this]
    change B 1 i.succ * B 1 j.succ + B 2 i.succ * B 2 j.succ + B 3 i.succ * B 3 j.succ = _
    ring
  · rw [Matrix.det_fin_three]
    simp only [hr]
    rw [det4, b00, b10, b20, b30, show B 0 1 = 0 from b4 0, show B 0 2 = 0 from b4 1,
      show B 0 3 = 0 from b4 2] at b2
    change B 1 1 * B 2 2 * B 3 3 - B 1 1 * B 2 3 * B 3 2 - B 1 2 * B 2 1 * B 3 3 +
      B 1 2 * B 2 3 * B 3 1 + B 1 3 * B 2 1 * B 3 2 - B 1 3 * B 2 2 * B 3 1 = 1
    linear_combination b2

lemma red_cont : Continuous red := by
  have h : ∀ i j, Continuous fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j := fun i j =>
    continuous_apply_apply i j
  refine continuous_matrix fun i j => ?_
  simp only [red, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  have : ∀ a b, Continuous fun A : Matrix (Fin 4) (Fin 4) ℝ => Lq (c0 A) a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Lq, c0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact h _ _ | exact (h _ _).neg
  exact ((((this _ _).mul (h _ _)).add ((this _ _).mul (h _ _))).add
    ((this _ _).mul (h _ _))).add ((this _ _).mul (h _ _))

lemma Sp_cont : Continuous Sp := by
  have h : ∀ i j, Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j := fun i j =>
    continuous_apply_apply i j
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Sp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

/-! ### The loop on the unit circle -/

lemma norm_sq_one {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  have := Complex.normSq_eq_norm_sq z
  rw [h, Complex.normSq_apply] at this
  linarith

lemma zp_norm {z : ℂ} (h : ‖z‖ = 1) (n : ℤ) : ‖z ^ n‖ = 1 := by rw [norm_zpow, h, one_zpow]

lemma trans_so (n : ℤ) {z : ℂ} (h : ‖z‖ = 1) :
    transMat n z ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h2 := norm_sq_one (z := z ^ 2) (by rw [norm_pow, h, one_pow])
  have hn := norm_sq_one (zp_norm h n)
  rw [so_mem]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [transMat] <;> linarith
  · rw [det4]
    simp only [transMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination ((z ^ n).re * (z ^ n).re + (z ^ n).im * (z ^ n).im) * h2 + hn

/-- the spinor of the loop -/
noncomputable def kk (n : ℤ) (t : ℝ) : Fin 4 → ℝ :=
  ![0, 0, -Real.sin ((n - 2) * t / 2), Real.cos ((n - 2) * t / 2)]

lemma exp_zpow_re (n : ℤ) (t : ℝ) : (Complex.exp (t * Complex.I) ^ n).re = Real.cos (n * t) := by
  rw [← Complex.exp_int_mul]
  have : (n : ℂ) * (t * Complex.I) = ((n * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma exp_zpow_im (n : ℤ) (t : ℝ) : (Complex.exp (t * Complex.I) ^ n).im = Real.sin (n * t) := by
  rw [← Complex.exp_int_mul]
  have : (n : ℂ) * (t * Complex.I) = ((n * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

lemma trans_exp (n : ℤ) (t : ℝ) : transMat n (Complex.exp (t * Complex.I)) =
    !![-Real.cos (2 * t), -Real.sin (2 * t), 0, 0;
       -Real.sin (2 * t), Real.cos (2 * t), 0, 0;
       0, 0, Real.cos (n * t), Real.sin (n * t);
       0, 0, Real.sin (n * t), -Real.cos (n * t)] := by
  have h1 := exp_zpow_re 2 t
  have h2 := exp_zpow_im 2 t
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at h1 h2
  push_cast at h1 h2
  rw [transMat, h1, h2, exp_zpow_re, exp_zpow_im]

lemma spin_loop (n : ℤ) (t : ℝ) :
    (4 : ℝ)⁻¹ • Sp (red (transMat n (Complex.exp (t * Complex.I)))) = Pr (kk n t) := by
  set φ : ℝ := (n - 2) * t / 2 with hφ
  have hn : (n : ℝ) * t = 2 * φ + 2 * t := by rw [hφ]; ring
  have hc : Real.cos (n * t) = Real.cos (2 * φ) * Real.cos (2 * t) -
      Real.sin (2 * φ) * Real.sin (2 * t) := by rw [hn, Real.cos_add]
  have hs : Real.sin (n * t) = Real.sin (2 * φ) * Real.cos (2 * t) +
      Real.cos (2 * φ) * Real.sin (2 * t) := by rw [hn, Real.sin_add]
  have e1 := Real.sin_sq_add_cos_sq (2 * t)
  have e2 := Real.sin_sq_add_cos_sq φ
  have d1 := Real.sin_two_mul φ
  have d2 := Real.cos_two_mul φ
  have hk : kk n t ⬝ᵥ kk n t = 1 := by
    rw [dp4]; simp only [kk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hφ]
    linarith
  have hred : red (transMat n (Complex.exp (t * Complex.I))) =
      !![-1, 0, 0; 0, -Real.cos (2 * φ), -Real.sin (2 * φ);
         0, -Real.sin (2 * φ), Real.cos (2 * φ)] := by
    rw [trans_exp, hc, hs]
    ext i j
    simp only [red, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Lq, c0] <;>
      first
      | ring1
      | linear_combination (-1 : ℝ) * e1
      | linear_combination (-Real.cos (2 * φ)) * e1
      | linear_combination (-Real.sin (2 * φ)) * e1
      | linear_combination (Real.cos (2 * φ)) * e1
  rw [hred]
  ext i j
  simp only [Pr, hk, inv_one, one_smul, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Sp, kk, ← hφ, d1, d2] <;>
      first
      | ring1
      | linear_combination (1 : ℝ) * e2
      | linear_combination (-1 : ℝ) * e2
      | linear_combination (2 : ℝ) * e2
      | linear_combination (-2 : ℝ) * e2
      | linear_combination (1 / 2 : ℝ) * e2
      | linear_combination (-1 / 2 : ℝ) * e2

/-! ### Nonextension for odd framings -/

lemma odd_of_ext {n : ℤ} (h : FramingExtends n) : Even n := by
  obtain ⟨A, hAc, hA, hAb⟩ := h
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  -- retraction of the plane onto the disc
  let ρ : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ)
  have hρc : Continuous ρ := by
    refine continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
      fun z => ?_
    exact_mod_cast (lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 ‖z‖).ne'
  have hρm : ∀ z, ρ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z
    have h0 : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
      div_le_one h0]
    exact le_max_right _ _
  have hρ1 : ∀ z, ‖z‖ = 1 → ρ z = z := fun z hz => by simp [ρ, hz]
  have hB : Continuous fun z => A (ρ z) := hAc.comp_continuous hρc hρm
  let c : ℂ → Matrix (Fin 4) (Fin 4) ℝ := fun z => (4 : ℝ)⁻¹ • Sp (red (A (ρ z)))
  have hc : Continuous c := by
    change Continuous fun z => (4 : ℝ)⁻¹ • Sp (red (A (ρ z)))
    have h0 : Continuous fun z => Sp (red (A (ρ z))) := Sp_cont.comp (red_cont.comp hB)
    exact h0.const_smul ((4 : ℝ)⁻¹)
  obtain ⟨g, hg, hg'⟩ := line_lift c hc fun z => by
    obtain ⟨h1, h2⟩ := red_so (hA _ (hρm z))
    exact Sp_line _ h1 h2
  let e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have he : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  have hec : Continuous e := by fun_prop
  let s : ℝ → ℝ := fun t => g (e t) 2 * (-Real.sin ((n - 2) * t / 2)) +
    g (e t) 3 * Real.cos ((n - 2) * t / 2)
  have hsne : ∀ t, s t ≠ 0 := by
    intro t
    have h1 : c (e t) = Pr (kk n t) := by
      change (4 : ℝ)⁻¹ • Sp (red (A (ρ (e t)))) = _
      rw [hρ1 _ (he t), hAb _ (he t)]
      exact spin_loop n t
    have e2 := Real.sin_sq_add_cos_sq ((n - 2) * t / 2)
    have hk : kk n t ≠ 0 := by
      intro h
      have a := congrFun h 2
      have b := congrFun h 3
      simp only [kk, Matrix.cons_val, Pi.zero_apply, neg_eq_zero] at a b
      rw [a, b] at e2
      norm_num at e2
    have hgn : g (e t) ≠ 0 := by
      intro h; have := (hg' (e t)).1; rw [h] at this; simp at this
    rw [(hg' _).2] at h1
    obtain ⟨b, hb, hb'⟩ := Pr_inj hk hgn h1.symm
    have g2 : g (e t) 2 = b * (-Real.sin ((n - 2) * t / 2)) := by rw [hb']; rfl
    have g3 : g (e t) 3 = b * Real.cos ((n - 2) * t / 2) := by rw [hb']; rfl
    have : s t = b := by
      simp only [s, g2, g3]
      linear_combination b * e2
    rw [this]; exact hb
  have hsc : Continuous s := by
    have h1 := hg.comp hec
    have h2 : Continuous fun t => g (e t) 2 := (continuous_apply 2).comp h1
    have h3 : Continuous fun t => g (e t) 3 := (continuous_apply 3).comp h1
    fun_prop
  have hneg : s (2 * Real.pi) = - s 0 := by
    have h1 : e (2 * Real.pi) = e 0 := by
      simp only [e]
      push_cast
      rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
    obtain ⟨m, hm⟩ := hodd
    have h2 : ((n : ℝ) - 2) * (2 * Real.pi) / 2 = -Real.pi + (m : ℝ) * (2 * Real.pi) := by
      rw [hm]; push_cast; ring
    have h3 : ((n : ℝ) - 2) * 0 / 2 = 0 := by ring
    simp only [s, h1, h2, h3]
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    simp
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases lt_or_gt_of_ne (hsne 0) with h | h
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hpos hsc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (s 0) (s (2 * Real.pi)) from ⟨h.le, by rw [hneg]; linarith⟩)
    exact hsne t ht
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hpos hsc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (s (2 * Real.pi)) (s 0) from ⟨by rw [hneg]; linarith, h.le⟩)
    exact hsne t ht

/-! ### The explicit extension -/

lemma pw_norm (k : ℤ) (d : ℂ) : ‖pw k d‖ = ‖d‖ := by
  by_cases h : d = 0
  · simp [pw, h]
  · have h1 : ‖d / (‖d‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    rw [pw, norm_mul, norm_zpow, h1, one_zpow, mul_one, Complex.norm_real, norm_norm]

lemma pw_cont (k : ℤ) : Continuous (pw k) := by
  rw [continuous_iff_continuousAt]
  intro d
  by_cases h : d = 0
  · subst h
    have h0 : pw k 0 = 0 := by simp [pw]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [pw_norm]
    exact tendsto_norm_zero
  · have h1 : ContinuousAt (fun d : ℂ => (‖d‖ : ℂ)) d :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    have h2 : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    exact h1.mul ((continuousAt_id.div h1 h2).zpow₀ k (Or.inl (div_ne_zero h h2)))

lemma pw_one (k : ℤ) {z : ℂ} (h : ‖z‖ = 1) : pw k z = z ^ k := by simp [pw, h]

lemma pw_sq (k : ℤ) (d : ℂ) : (pw k d).re * (pw k d).re + (pw k d).im * (pw k d).im = ‖d‖ ^ 2 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, pw_norm]

lemma ext_even (m : ℤ) : ContinuousOn (frameExt m) (Metric.closedBall 0 1) ∧
      (∀ d ∈ Metric.closedBall (0 : ℂ) 1,
        frameExt m d ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ z : ℂ, ‖z‖ = 1 → frameExt m z = transMat (2 * m) z := by
  refine ⟨Continuous.continuousOn ?_, ?_, ?_⟩
  · have hs : Continuous fun d : ℂ => Real.sqrt (1 - ‖d‖ ^ 2) := by fun_prop
    have h1 : ∀ k, Continuous fun d => (pw k d).re := fun k => Complex.continuous_re.comp (pw_cont k)
    have h2 : ∀ k, Continuous fun d => (pw k d).im := fun k => Complex.continuous_im.comp (pw_cont k)
    have hl : ∀ i, Continuous fun d => leftQ m d i := by
      intro i
      fin_cases i
      · exact continuous_const
      · exact hs.neg
      · exact (h2 _).neg
      · exact h1 _
    have hr : ∀ i, Continuous fun d => rightQ m d i := by
      intro i
      fin_cases i
      · exact continuous_const
      · exact hs
      · exact h2 _
      · exact h1 _
    have hL : Continuous fun d => Lq (leftQ m d) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> 
        first | exact hl 0 | exact hl 1 | exact hl 2 | exact hl 3 | exact (hl 0).neg | exact (hl 1).neg | exact (hl 2).neg | exact (hl 3).neg
    have hR : Continuous fun d => Rq (rightQ m d) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> 
        first | exact hr 0 | exact hr 1 | exact hr 2 | exact hr 3 | exact (hr 0).neg | exact (hr 1).neg | exact (hr 2).neg | exact (hr 3).neg
    exact hL.matrix_mul hR
  · intro d hd
    rw [mem_closedBall_zero_iff] at hd
    have h0 : 0 ≤ 1 - ‖d‖ ^ 2 := by nlinarith [norm_nonneg d]
    have hs := Real.mul_self_sqrt h0
    refine mul_mem (Lq_so ?_) (Rq_so ?_)
    · rw [dp4]
      have := pw_sq (m + 1) d
      simp only [leftQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · rw [dp4]
      have := pw_sq (1 - m) d
      simp only [rightQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  · intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    set a := z ^ (m + 1) with ha
    set b := z ^ (1 - m) with hb
    have h2 : z ^ 2 = a * b := by
      rw [ha, hb, ← zpow_add₀ hz0, show m + 1 + (1 - m) = ((2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    have hbn := norm_sq_one (zp_norm hz (1 - m))
    have hbi : b * (starRingEnd ℂ) b = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb, zp_norm hz]; simp
    have h3 : z ^ (2 * m) = a * (starRingEnd ℂ) b := by
      have h4 : a = z ^ (2 * m) * b := by
        rw [ha, hb, ← zpow_add₀ hz0]; congr 1; ring
      rw [h4, mul_assoc, hbi, mul_one]
    rw [frameExt, leftQ, rightQ, transMat, h2, h3, pw_one _ hz, pw_one _ hz, ← ha, ← hb, hz]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Lq, Rq] <;> ring

/-! ### The derivative of the gluing map -/

lemma attach_deriv (n : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (attach n) L (z, 0) ∧
        ∀ p, coords (L p) = (transMat n z).mulVec (coords p) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let C : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hCa : ∀ u, C u = (starRingEnd ℂ) u := fun u => rfl
  let L1 : ℂ × ℂ →L[ℝ] ℂ := (-(z ^ 2)) • C.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let L2 : ℂ × ℂ →L[ℝ] ℂ := (z ^ n) • C.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hci : ((starRingEnd ℂ) z)⁻¹ = z := by
    rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hzz
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1 / ((‖p.1‖ ^ 2 : ℝ) : ℂ)) L1 (z, 0) := by
    have e : (fun p : ℂ × ℂ => p.1 / ((‖p.1‖ ^ 2 : ℝ) : ℂ)) = fun p => (C p.1)⁻¹ := by
      ext p
      rw [hCa]
      by_cases hp : p.1 = 0
      · simp [hp]
      · have : (starRingEnd ℂ) p.1 ≠ 0 := by simpa using hp
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        field_simp
    rw [e]
    have hc : HasFDerivAt (fun p : ℂ × ℂ => C p.1) (C.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
      (C.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have hi : HasDerivAt (fun w : ℂ => w⁻¹) (-((C z) ^ 2)⁻¹) (C z) :=
      hasDerivAt_inv (by rw [hCa]; simpa using hz0)
    have hi' := (hi.hasFDerivAt.restrictScalars ℝ)
    have := HasFDerivAt.comp (g := fun w : ℂ => w⁻¹) (z, (0 : ℂ)) hi' hc
    refine this.congr_fderiv ?_
    ext p <;> simp [L1, hCa, ← inv_pow, hci] <;> ring
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ n * (starRingEnd ℂ) p.2) L2 (z, 0) := by
    rw [hasFDerivAt_iff_isLittleO]
    have e : (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ n * (starRingEnd ℂ) p.2 -
        ((z, (0 : ℂ)).1 / (‖(z, (0 : ℂ)).1‖ : ℂ)) ^ n * (starRingEnd ℂ) (z, (0 : ℂ)).2 -
        L2 (p - (z, 0))) = fun p => ((p.1 / (‖p.1‖ : ℂ)) ^ n - z ^ n) * (starRingEnd ℂ) p.2 := by
      ext p
      simp [L2, hCa]
      ring
    rw [e]
    have o1 : (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ n - z ^ n) =o[nhds (z, 0)]
        fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have c1 : ContinuousAt (fun p : ℂ × ℂ => (‖p.1‖ : ℂ)) (z, 0) :=
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).continuousAt
      have c2 : ContinuousAt (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ n - z ^ n) (z, 0) := by
        refine ((continuousAt_fst.div c1 (by simp [hz])).zpow₀ n (Or.inl (by simp [hz, hz0]))).sub
          continuousAt_const
      have := c2.tendsto
      simpa [hz] using this
    have o2 : (fun p : ℂ × ℂ => (starRingEnd ℂ) p.2) =O[nhds (z, 0)] fun p => p - (z, (0 : ℂ)) := by
      refine Asymptotics.isBigO_of_le _ fun p => ?_
      rw [RCLike.norm_conj]
      have := norm_snd_le (p - (z, (0 : ℂ)))
      simpa using this
    have := o1.mul_isBigO o2.norm_right
    simp only [one_mul] at this
    exact this.of_norm_right
  refine ⟨L1.prod L2, h1.prodMk h2, fun p => ?_⟩
  have e1 : (L1.prod L2) p = (-(z ^ 2) * (starRingEnd ℂ) p.1, z ^ n * (starRingEnd ℂ) p.2) := rfl
  rw [e1]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [coords, transMat] <;> ring

end OMA.P_mo_272294

open OMA.P_mo_272294 in
theorem OMA.solution : type_of% @OMA.S_mo_272294.main := by
  refine ⟨fun n z hz => ⟨?_, trans_so n hz, attach_deriv n hz⟩, fun n => ⟨odd_of_ext, ?_⟩, ext_even⟩
  · simp [attach, hz]
  · rintro ⟨m, rfl⟩
    obtain ⟨h1, h2, h3⟩ := ext_even m
    exact ⟨frameExt m, h1, h2, fun z hz => by rw [h3 z hz, two_mul]⟩
