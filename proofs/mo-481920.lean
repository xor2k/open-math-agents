import OMAStatements.S_mo_481920

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace OMA
namespace GaussianQuadratic

noncomputable section

private abbrev γ : Measure ℝ := gaussianReal 0 1
private abbrev Γ (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => γ)
private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def B {n : ℕ} (X : Mat n) (v w : Vec n) : ℝ := (X *ᵥ v) ⬝ᵥ w

private def value {n : ℕ} (X : Mat n) (u g : Vec n) : ℝ :=
  B X u u - (B X u g)^2 / (1 + B X g g)

private def cost {n : ℕ} (X : Mat n) (u g : Vec n) (t : ℝ) : ℝ :=
  B X (u - t • g) (u - t • g) + t^2

private theorem B_nonneg {n : ℕ} {X : Mat n} (hX : X.PosSemidef) (v : Vec n) :
    0 ≤ B X v v := by
  simpa [B, dotProduct_comm] using hX.dotProduct_mulVec_nonneg v

private theorem B_symm {n : ℕ} {X : Mat n} (hX : X.IsHermitian) (v w : Vec n) :
    B X v w = B X w v := by
  have ht : Xᵀ = X := by simpa using hX.eq
  unfold B
  rw [dotProduct_comm (X *ᵥ v) w, ← Matrix.dotProduct_transpose_mulVec, ht, dotProduct_comm]

private theorem B_expansion {n : ℕ} (X : Mat n) (v w : Vec n) :
    B X v w = ∑ i, ∑ j, X i j * w i * v j := by
  simp only [B, dotProduct, Matrix.mulVec, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cost_eq {n : ℕ} {X : Mat n} (hX : X.PosSemidef) (u g : Vec n) (t : ℝ) :
    cost X u g t = value X u g +
      (1 + B X g g) * (t - B X u g / (1 + B X g g))^2 := by
  have hd : 0 < 1 + B X g g := by linarith [B_nonneg hX g]
  have he : B X (u - t • g) (u - t • g) =
      B X u u - t * B X u g - t * B X g u + t * t * B X g g := by
    simp [B, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct]
    ring
  rw [cost, he, B_symm hX.1 g u, value]
  field_simp
  ring

private theorem value_le_cost {n : ℕ} {X : Mat n} (hX : X.PosSemidef)
    (u g : Vec n) (t : ℝ) : value X u g ≤ cost X u g t := by
  rw [cost_eq hX]
  have hg := B_nonneg hX g
  exact le_add_of_nonneg_right (by positivity)

private theorem value_nonneg {n : ℕ} {X : Mat n} (hX : X.PosSemidef)
    (u g : Vec n) : 0 ≤ value X u g := by
  let t := B X u g / (1 + B X g g)
  have ht := cost_eq hX u g t
  change cost X u g t = value X u g + (1 + B X g g) * (t - t)^2 at ht
  simp at ht
  rw [← ht]
  exact add_nonneg (B_nonneg hX _) (sq_nonneg _)

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f μ := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (h x).1] using (h x).2

private theorem value_integrable {n : ℕ} {X : Mat n} (hX : X.PosSemidef) (u : Vec n) :
    Integrable (value X u) (Γ n) := by
  apply bounded_integrable (C := B X u u)
  · change Measurable (fun g => value X u g)
    simp only [value, B_expansion]
    fun_prop
  · intro g
    refine ⟨value_nonneg hX u g, sub_le_self _ (div_nonneg (sq_nonneg _) ?_)⟩
    linarith [B_nonneg hX g]

private theorem objective_eq {n : ℕ} {X : Mat n} (hX : X.PosSemidef) (u : Vec n) :
    S_mo_481920.objective u X = ∫ g, value X u g ∂Γ n := by
  have hi : Integrable (fun g => (B X u g)^2 / (1 + B X g g)) (Γ n) := by
    apply bounded_integrable (C := B X u u)
    · simp only [B_expansion]
      fun_prop
    · intro g
      refine ⟨div_nonneg (sq_nonneg _) (by linarith [B_nonneg hX g]), ?_⟩
      have := value_nonneg hX u g
      unfold value at this
      linarith
  unfold S_mo_481920.objective
  change B X u u - _ = _
  rw [show value X u = fun g => B X u u - (B X u g)^2 / (1 + B X g g) from rfl,
    integral_sub (integrable_const _) hi]
  simp [B]

private def f (z : ℝ) : ℝ := 1 / (1 + z^2)
private def t (z : ℝ) : ℝ := z / (1 + z^2)
private def α : ℝ := ∫ z, f z ^ 2 ∂γ
private def β : ℝ := ∫ z, t z ^ 2 ∂γ
private def c : ℝ := ∫ z, f z ∂γ

private theorem f_bounds (z : ℝ) : 0 ≤ f z ∧ f z ≤ 1 := by
  have hd : 0 < 1 + z^2 := by positivity
  exact ⟨by unfold f; positivity, (div_le_iff₀ hd).2 (by nlinarith)⟩

private theorem scalar_identity (z : ℝ) : f z ^ 2 + t z ^ 2 = f z := by
  have hd : 0 < 1 + z^2 := by positivity
  unfold f t
  field_simp

private theorem t_sq_le (z : ℝ) : t z ^ 2 ≤ 1 := by
  linarith [scalar_identity z, (f_bounds z).2, sq_nonneg (f z)]

private theorem f_meas : Measurable f := by
  unfold f
  fun_prop

private theorem t_meas : Measurable t := by
  unfold t
  fun_prop

private theorem f_int : Integrable f γ :=
  bounded_integrable f_meas f_bounds

private theorem f_sq_int : Integrable (fun z => f z ^ 2) γ :=
  bounded_integrable (f_meas.pow_const 2) fun z =>
    ⟨sq_nonneg _, pow_le_one₀ (f_bounds z).1 (f_bounds z).2⟩

private theorem t_sq_int : Integrable (fun z => t z ^ 2) γ :=
  bounded_integrable (t_meas.pow_const 2) fun z => ⟨sq_nonneg _, t_sq_le z⟩

private theorem gaussian_sq_int : Integrable (fun z : ℝ => z ^ 2) γ := by
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq

private theorem gaussian_sq : (∫ z : ℝ, z ^ 2 ∂γ) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) (by fun_prop)] at hv
  simpa using hv

private theorem α_add_β : α + β = c := by
  rw [α, β, ← integral_add f_sq_int t_sq_int, c]
  exact integral_congr_ae (ae_of_all _ scalar_identity)

private theorem β_le_α : β ≤ α := by
  have h : (∫ z : ℝ, (1 - z^2) / 4 ∂γ) ≤ ∫ z, f z ^ 2 - t z ^ 2 ∂γ := by
    apply integral_mono ((integrable_const (1 : ℝ)).sub gaussian_sq_int |>.div_const 4)
      (f_sq_int.sub t_sq_int)
    intro z
    have hd : 0 < 1 + z^2 := by positivity
    have he : f z ^ 2 - t z ^ 2 - (1 - z^2) / 4 =
        (1 - z^2)^2 * (3 + z^2) / (4 * (1 + z^2)^2) := by
      unfold f t
      field_simp
      ring
    have hp : 0 ≤ (1 - z^2)^2 * (3 + z^2) / (4 * (1 + z^2)^2) := by positivity
    change (1 - z^2) / 4 ≤ f z ^ 2 - t z ^ 2
    linarith
  rw [integral_div, integral_sub (integrable_const _) gaussian_sq_int,
    integral_sub f_sq_int t_sq_int, gaussian_sq] at h
  simpa [α, β, sub_nonneg] using h

private theorem eval_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (Function.eval i) (Γ n) γ :=
  measurePreserving_eval (μ := fun _ : Fin n => γ) i

-- A coordinate reflection preserves the standard Gaussian distribution.
private def flip {n : ℕ} (j : Fin n) (g : Vec n) : Vec n :=
  fun i => if i = j then -g i else g i

private theorem flip_preserving {n : ℕ} (j : Fin n) :
    MeasurePreserving (flip j) (Γ n) (Γ n) := by
  let F (i : Fin n) (x : ℝ) := if i = j then -x else x
  have hF (i : Fin n) : Measurable (F i) := by
    by_cases h : i = j <;> simp [F, h] <;> fun_prop
  have hm (i : Fin n) : γ.map (F i) = γ := by
    by_cases h : i = j
    · simp [F, h, gaussianReal_map_neg]
    · simp [F, h, Measure.map_id']
  refine ⟨measurable_pi_lambda _ (fun i => (hF i).comp (measurable_pi_apply i)), ?_⟩
  have (i : Fin n) : SigmaFinite (γ.map (F i)) := by rw [hm]; infer_instance
  change (Measure.pi (fun _ : Fin n => γ)).map (fun g i => F i (g i)) = Γ n
  rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
  simp only [hm]

-- adapted from `integral_precomp_neg` in proofs/Erdos535.erdos_535.R2.H1.R1.H1.R1.H1.R1.H3.lean
private theorem integral_flip {n : ℕ} (j : Fin n) (φ : Vec n → ℝ)
    (hφ : AEStronglyMeasurable φ (Γ n)) :
    (∫ g, φ (flip j g) ∂Γ n) = ∫ g, φ g ∂Γ n := by
  have h := flip_preserving j
  calc
    _ = ∫ g, φ g ∂((Γ n).map (flip j)) :=
      (integral_map h.measurable.aemeasurable (by simpa only [h.map_eq] using hφ)).symm
    _ = _ := by rw [h.map_eq]

private def residual {n : ℕ} (k : Fin n) (g : Vec n) : Vec n :=
  fun i => if i = k then f (g k) else -t (g k) * g i

private theorem residual_eq {n : ℕ} (k : Fin n) (g : Vec n) :
    residual k g = Pi.single k (1 : ℝ) - t (g k) • g := by
  ext i
  by_cases h : i = k
  · subst i
    simp [residual, f, t]
    have hd : 0 < 1 + g k ^ 2 := by positivity
    field_simp
    ring
  · simp [residual, h]

private theorem residual_meas {n : ℕ} (k i : Fin n) :
    Measurable (fun g => residual k g i) := by
  by_cases h : i = k
  · simp only [residual, if_pos h]
    exact f_meas.comp (measurable_pi_apply _)
  · simp only [residual, if_neg h]
    exact (t_meas.comp (measurable_pi_apply _)).neg.mul (measurable_pi_apply _)

private theorem residual_sq_int {n : ℕ} (k i : Fin n) :
    Integrable (fun g => residual k g i ^ 2) (Γ n) := by
  by_cases h : i = k
  · simpa [residual, h, Function.comp_def] using (eval_preserving k).integrable_comp_of_integrable f_sq_int
  · have hi := (eval_preserving i).integrable_comp_of_integrable gaussian_sq_int
    refine hi.mono' ((residual_meas k i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [residual, h, mul_pow, Function.comp_def] using
      mul_le_of_le_one_left (sq_nonneg (g i)) (t_sq_le (g k))

private theorem residual_mul_int {n : ℕ} (k i j : Fin n) :
    Integrable (fun g => residual k g i * residual k g j) (Γ n) := by
  refine ((residual_sq_int k i).add (residual_sq_int k j)).mono'
    ((residual_meas k i).mul (residual_meas k j)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_le]
  change -(residual k g i ^ 2 + residual k g j ^ 2) ≤ residual k g i * residual k g j ∧
    residual k g i * residual k g j ≤ residual k g i ^ 2 + residual k g j ^ 2
  constructor
  · nlinarith [sq_nonneg (residual k g i + residual k g j)]
  · nlinarith [sq_nonneg (residual k g i - residual k g j)]

private theorem integral_eval {n : ℕ} (k : Fin n) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ g, φ (g k) ∂Γ n) = ∫ z, φ z ∂γ := by
  rw [← (eval_preserving k).map_eq, integral_map (measurable_pi_apply k).aemeasurable
    hφ.aestronglyMeasurable]

private theorem residual_diag {n : ℕ} (k i : Fin n) :
    (∫ g, residual k g i ^ 2 ∂Γ n) = if i = k then α else β := by
  by_cases h : i = k
  · simp only [residual, if_pos h, α]
    exact integral_eval k (f_meas.pow_const 2)
  · simp only [residual, if_neg h, mul_pow, neg_sq]
    have hi : iIndepFun (fun (i : Fin n) (g : Vec n) => g i) (Γ n) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have he := (hi.indepFun (Ne.symm h)).integral_fun_comp_mul_comp
      (f := fun z => t z ^ 2) (g := fun z => z ^ 2)
      (measurable_pi_apply k).aemeasurable (measurable_pi_apply i).aemeasurable
      (t_meas.pow_const 2).aestronglyMeasurable (by fun_prop)
    rw [he, integral_eval k (t_meas.pow_const 2), integral_eval i (φ := fun z => z ^ 2) (by fun_prop), gaussian_sq,
      mul_one, β]

private theorem residual_offdiag {n : ℕ} (k i j : Fin n) (hij : i ≠ j) :
    (∫ g, residual k g i * residual k g j ∂Γ n) = 0 := by
  suffices aux : ∀ (a b : Fin n), a ≠ b → b ≠ k →
      (∫ g, residual k g a * residual k g b ∂Γ n) = 0 by
    by_cases h : j = k
    · simpa only [mul_comm] using aux j i hij.symm (h ▸ hij)
    · exact aux i j hij h
  intro a b hab hbk
  let φ (g : Vec n) := residual k g a * residual k g b
  have hφ : Measurable φ := (residual_meas k a).mul (residual_meas k b)
  have hmap := integral_flip b φ hφ.aestronglyMeasurable
  have he (g : Vec n) : φ (flip b g) = -φ g := by
    by_cases hak : a = k <;>
      simp [φ, residual, flip, hbk, Ne.symm hbk, hab, hak]
  simp_rw [he, integral_neg] at hmap
  change (∫ g, φ g ∂Γ n) = 0
  linarith


-- Completing the square bounds the objective by the cost of the projection's minimizer.
private theorem coordinate_upper {n : ℕ} (k : Fin n) {X : Mat n}
    (hX : X.PosSemidef) (htr : X.trace = 1) :
    S_mo_481920.objective (Pi.single k 1) X ≤ c := by
  let u : Vec n := Pi.single k 1
  have hm (i j : Fin n) :
      Integrable (fun g => X i j * (residual k g i * residual k g j)) (Γ n) :=
    (residual_mul_int k i j).const_mul _
  have hq : (fun g => B X (residual k g) (residual k g)) =
      fun g => ∑ i, ∑ j, X i j * (residual k g i * residual k g j) := by
    funext g
    simp only [B_expansion, mul_assoc]
  have hqi : Integrable (fun g => B X (residual k g) (residual k g)) (Γ n) := by
    rw [hq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hm i j
  have hti : Integrable (fun g => t (g k)^2) (Γ n) :=
    (eval_preserving k).integrable_comp_of_integrable t_sq_int
  have hquad :
      (∫ g, B X (residual k g) (residual k g) ∂Γ n) =
        ∑ i, X i i * (if i = k then α else β) := by
    rw [hq, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hm i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hm i j), Finset.sum_eq_single i]
    · simp only [integral_const_mul, ← pow_two, residual_diag]
    · intro j _ hj
      rw [integral_const_mul, residual_offdiag k i j (Ne.symm hj), mul_zero]
    · simp
  have hquad_le : (∫ g, B X (residual k g) (residual k g) ∂Γ n) ≤ α := by
    rw [hquad]
    calc
      _ ≤ ∑ i, X i i * α := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ hX.diag_nonneg
        split_ifs
        · exact le_rfl
        · exact β_le_α
      _ = α := by
        rw [← Finset.sum_mul]
        change X.trace * α = α
        rw [htr, one_mul]
  change S_mo_481920.objective u X ≤ c
  rw [objective_eq hX]
  calc
    _ ≤ ∫ g, (B X (residual k g) (residual k g) + t (g k)^2) ∂Γ n := by
      apply integral_mono (value_integrable hX u) (hqi.add hti)
      intro g
      change value X u g ≤ B X (residual k g) (residual k g) + t (g k)^2
      simpa only [residual_eq, u, cost] using value_le_cost hX u g (t (g k))
    _ = (∫ g, B X (residual k g) (residual k g) ∂Γ n) + β := by
      simp only [integral_add hqi hti, integral_eval k (t_meas.pow_const 2), β]
    _ ≤ c := by rw [← α_add_β]; exact add_le_add_left hquad_le β

private def regularize {n : ℕ} (k : Fin n) (ε : ℝ) : Mat n :=
  (1 - ε) • diagonal (Pi.single k 1) + (ε / n) • (1 : Mat n)

private theorem regularize_pos_trace {n : ℕ} (k : Fin n) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (regularize k ε).PosDef ∧ (regularize k ε).trace = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hP : (diagonal (Pi.single k (1 : ℝ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i = k <;> simp [hi]
  have hI : ((ε / n) • (1 : Mat n)).PosDef := by
    rw [← diagonal_one, ← diagonal_smul]
    exact posDef_diagonal_iff.mpr fun i => by simpa using div_pos hε hn
  refine ⟨PosDef.posSemidef_add (hP.smul (sub_nonneg.mpr hε₁)) hI, ?_⟩
  simp [regularize, trace_add, trace_smul, trace_diagonal, trace_one, Finset.sum_pi_single']
  field_simp
  ring

private theorem projection_cost {n : ℕ} (k : Fin n) (g : Vec n) (r : ℝ) :
    f (g k) ≤ cost (diagonal (Pi.single k 1)) (Pi.single k 1) g r := by
  have hp : (diagonal (Pi.single k (1 : ℝ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i = k <;> simp [hi]
  convert value_le_cost hp (Pi.single k 1) g r using 1
  have hB (v w : Vec n) : B (diagonal (Pi.single k 1)) v w = v k * w k := by
    unfold B
    simp only [dotProduct, mulVec_diagonal]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [value, hB, Pi.single_eq_same, one_mul, f, ← pow_two]
  have hd : 0 < 1 + g k ^ 2 := by positivity
  field_simp
  ring

private theorem coordinate_lower {n : ℕ} (k : Fin n) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (1 - ε) * c ≤ S_mo_481920.objective (Pi.single k 1) (regularize k ε) := by
  have hX := (regularize_pos_trace k hε hε₁).1.posSemidef
  let u : Vec n := Pi.single k 1
  change _ ≤ S_mo_481920.objective u (regularize k ε)
  rw [objective_eq hX, c, ← integral_const_mul]
  calc
    _ = ∫ g, (1 - ε) * f (g k) ∂Γ n := by
      simp only [integral_const_mul, integral_eval k f_meas]
    _ ≤ _ := by
      apply integral_mono
        (((eval_preserving k).integrable_comp_of_integrable f_int).const_mul _)
        (value_integrable hX u)
      intro g
      let X := regularize k ε
      let r := B X u g / (1 + B X g g)
      have hr : cost X u g r = value X u g := by
        simpa only [r, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          using cost_eq (X := X) hX u g r
      change (1 - ε) * f (g k) ≤ value X u g
      rw [← hr]
      have hd : 0 ≤ ε / (n : ℝ) := by positivity
      have he : cost X u g r =
          (1 - ε) * cost (diagonal (Pi.single k 1)) u g r +
          (ε / n) * B (1 : Mat n) (u - r • g) (u - r • g) + ε * r^2 := by
        simp only [X, regularize, cost, B, add_mulVec, smul_mulVec, add_dotProduct,
          smul_dotProduct, smul_eq_mul]
        ring
      rw [he]
      have hp := mul_le_mul_of_nonneg_left (projection_cost k g r) (sub_nonneg.mpr hε₁)
      have hn := B_nonneg (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)) (u - r • g)
      have hmul := mul_nonneg hd hn
      have hrs := mul_nonneg hε.le (sq_nonneg r)
      linarith

private def values {n : ℕ} (u : Vec n) : Set ℝ :=
  {v | ∃ X : Mat n, X.PosDef ∧ X.trace = 1 ∧ v = S_mo_481920.objective u X}

private theorem coordinate_sup {n : ℕ} (k : Fin n) :
    sSup (values (Pi.single k 1)) = c := by
  let S := values (Pi.single k (1 : ℝ))
  have hmem {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      S_mo_481920.objective (Pi.single k 1) (regularize k ε) ∈ S :=
    ⟨_, (regularize_pos_trace k hε hε₁).1, (regularize_pos_trace k hε hε₁).2, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem (ε := 1) (by norm_num) le_rfl⟩
  have hub : c ∈ upperBounds S := by
    rintro _ ⟨X, hX, htr, rfl⟩
    exact coordinate_upper k hX.posSemidef htr
  have hb : BddAbove S := ⟨c, hub⟩
  apply le_antisymm (csSup_le hne hub)
  by_contra! h
  have h0 : 0 ≤ sSup S := by
    have hl := coordinate_lower k (ε := 1) (by norm_num) le_rfl
    rw [sub_self, zero_mul] at hl
    exact hl.trans (le_csSup hb (hmem (ε := 1) (by norm_num) le_rfl))
  have hc : 0 < c := h0.trans_lt h
  let ε := (c - sSup S) / (2 * c)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hε₁ : ε ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * c)).2 (by linarith)
  have he : ε * (2 * c) = c - sSup S := div_mul_cancel₀ _ (by positivity)
  have hl := (coordinate_lower k hε hε₁).trans (le_csSup hb (hmem hε hε₁))
  nlinarith


private theorem mulVec_injective {n : ℕ} {Q : Mat n} (hQ : Qᵀ * Q = 1) :
    Function.Injective Q.mulVec := by
  intro x y h
  have h' := congrArg Qᵀ.mulVec h
  simpa only [mulVec_mulVec, hQ, one_mulVec] using h'

private theorem rotate_pos {n : ℕ} {Q X : Mat n} (hQ : Qᵀ * Q = 1) (hX : X.PosDef) :
    (Qᵀ * X * Q).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hX.conjTranspose_mul_mul_same (mulVec_injective hQ)

private theorem rotate_trace {n : ℕ} {Q : Mat n} (hQ : Q * Qᵀ = 1) (X : Mat n) :
    (Qᵀ * X * Q).trace = X.trace := by
  rw [trace_mul_comm (Qᵀ * X) Q, ← Matrix.mul_assoc, hQ, one_mul]

private theorem B_rotate {n : ℕ} (Q X : Mat n) (v w : Vec n) :
    B (Qᵀ * X * Q) v w = B X (Q *ᵥ v) (Q *ᵥ w) := by
  unfold B
  simp only [← mulVec_mulVec]
  rw [dotProduct_comm (Qᵀ *ᵥ (X *ᵥ (Q *ᵥ v))),
    dotProduct_transpose_mulVec, dotProduct_comm]

private theorem objective_rotate {n : ℕ} {Q X : Mat n}
    (hQ : MeasurePreserving Q.mulVec (Γ n) (Γ n)) (hQt : Qᵀ * Q = 1)
    (hX : X.PosDef) (u : Vec n) :
    S_mo_481920.objective u (Qᵀ * X * Q) = S_mo_481920.objective (Q *ᵥ u) X := by
  rw [objective_eq (rotate_pos hQt hX).posSemidef, objective_eq hX.posSemidef]
  have hf := (value_integrable hX.posSemidef (Q *ᵥ u)).aestronglyMeasurable
  calc
    _ = ∫ g, value X (Q *ᵥ u) (Q *ᵥ g) ∂Γ n := by
      simp only [value, B_rotate]
    _ = ∫ g, value X (Q *ᵥ u) g ∂((Γ n).map Q.mulVec) := by
      apply (integral_map hQ.measurable.aemeasurable _).symm
      simpa only [hQ.map_eq] using hf
    _ = _ := by rw [hQ.map_eq]

private theorem values_rotate {n : ℕ} {Q : Mat n} (hQ : MeasurePreserving Q.mulVec (Γ n) (Γ n))
    (hQt : Qᵀ * Q = 1) (hQtt : Q * Qᵀ = 1) (u : Vec n) :
    values (Q *ᵥ u) = values u := by
  ext v
  constructor
  · rintro ⟨X, hX, htr, rfl⟩
    exact ⟨Qᵀ * X * Q, rotate_pos hQt hX, (rotate_trace hQtt X).trans htr,
      (objective_rotate hQ hQt hX u).symm⟩
  · rintro ⟨Y, hY, htr, rfl⟩
    let X := Q * Y * Qᵀ
    have hX : X.PosDef := by
      simpa only [transpose_transpose] using
        (rotate_pos (Q := Qᵀ) (by simpa only [transpose_transpose] using hQtt) hY)
    have htX : X.trace = 1 := by
      exact (show X.trace = Y.trace by
        simpa only [transpose_transpose] using
          (rotate_trace (Q := Qᵀ) (by simpa only [transpose_transpose] using hQt) Y)).trans htr
    have hXY : Qᵀ * X * Q = Y := by
      simp only [X, ← Matrix.mul_assoc, hQt, one_mul]
      rw [Matrix.mul_assoc, hQt, mul_one]
    exact ⟨X, hX, htX, hXY ▸ objective_rotate hQ hQt hX u⟩

-- An orthonormal basis with a prescribed unit vector gives a Gaussian-preserving rotation.
private theorem exists_rotation {n : ℕ} (k : Fin n) (u : Vec n) (hu : u ⬝ᵥ u = 1) :
    ∃ Q : Mat n, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Q *ᵥ Pi.single k 1 = u ∧ MeasurePreserving Q.mulVec (Γ n) (Γ n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let v : E := WithLp.toLp 2 u
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [v] using hu
    nlinarith [norm_nonneg v]
  have ho : Orthonormal ℝ (({k} : Set (Fin n)).domRestrict (fun _ => v)) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  have hbk : b k = v := hb k (by simp)
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  let Q : Mat n := a.toBasis.toMatrix b
  have hQa (i j : Fin n) : Q i j = b j i := by
    simp only [Q, Module.Basis.toMatrix_apply, a]
    rfl
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      a.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · ext i
    rw [mulVec_single_one, col_apply, hQa, hbk]
  · let L (g : Vec n) : E := ∑ j, g j • b j
    have hL : Measurable L := by
      change Measurable (fun g : Vec n => ∑ j, g j • b j)
      fun_prop
    have hEq : Q.mulVec = WithLp.ofLp ∘ L := by
      funext g i
      have hs : (L g).ofLp = ∑ j, g j • (b j).ofLp :=
        WithLp.ofLp_sum 2 (Vec n) Finset.univ (fun j => g j • b j)
      change (Q *ᵥ g) i = (L g).ofLp i
      simp only [mulVec, dotProduct, hQa, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    have hme := WithLp.measurable_ofLp 2 (Vec n)
    refine ⟨hEq ▸ hme.comp hL, ?_⟩
    rw [hEq, ← Measure.map_map hme hL]
    have hstd : (Γ n).map L = stdGaussian E :=
      (stdGaussian_eq_map_pi_orthonormalBasis b).symm
    rw [hstd, ← map_pi_eq_stdGaussian, Measure.map_map hme (WithLp.measurable_toLp 2 (Vec n))]
    exact Measure.map_id

end
end GaussianQuadratic
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_481920.main := by
  intro n u hu
  cases n with
  | zero => simp [dotProduct] at hu
  | succ n =>
    open GaussianQuadratic in
    obtain ⟨Q, hQt, hQtt, huQ, hQ⟩ := exists_rotation (0 : Fin (n + 1)) u hu
    change sSup (values u) = c
    rw [← huQ, values_rotate hQ hQt hQtt]
    exact coordinate_sup 0
