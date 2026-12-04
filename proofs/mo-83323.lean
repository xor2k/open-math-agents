import OMAStatements.S_mo_83323
open OMA.S_mo_83323
open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped RealInnerProductSpace

namespace GaussianFourth

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev P (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

noncomputable def U (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] V d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

lemma of_U {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : (U d x).ofLp i = x i := rfl

lemma mapU (d : ℕ) : Measure.map (U d) (P d) = stdGaussian (V d) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
  congr 1
  funext x
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (U d x)
  simpa only [EuclideanSpace.basisFun_repr, of_U] using h.symm

lemma int_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

lemma mean_sq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

lemma coord_sq {d : ℕ} (i : Fin d) : Integrable (fun x => (x i) ^ 2) (P d) := by
  exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).integrable_comp
    int_sq.aestronglyMeasurable).2 int_sq

lemma norm_U {d : ℕ} (x : Fin d → ℝ) : ‖U d x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, of_U] using EuclideanSpace.norm_sq_eq (U d x)

lemma norm_int_and_mean (d : ℕ) :
    Integrable (fun x : V d => ‖x‖ ^ 2) (stdGaussian (V d)) ∧
    (∫ x : V d, ‖x‖ ^ 2 ∂stdGaussian (V d)) = d := by
  have hm : Measurable (fun x : V d => ‖x‖ ^ 2) := by fun_prop
  have hu := (U d).continuous.measurable.aemeasurable (μ := P d)
  rw [← mapU d, integral_map hu hm.aestronglyMeasurable,
    integrable_map_measure hm.aestronglyMeasurable hu]
  simp only [Function.comp_def, norm_U]
  refine ⟨integrable_finsetSum _ (fun i _ => coord_sq i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => coord_sq i)]
  have he (i : Fin d) : (∫ x, (x i) ^ 2 ∂P d) = 1 := by
    have H := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
    rw [← mean_sq, ← H.map_eq, integral_map H.measurable.aemeasurable
      ((by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable)]
  simp [he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma refl_mem (K : Submodule ℝ E) (x : E) (h : x ∈ K) : K.reflection x = x := by
  exact (Submodule.reflection_eq_self_iff x).mpr h

lemma refl_orth (K : Submodule ℝ E) (x : E) (h : x ∈ Kᗮ) : K.reflection x = -x := by
  exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg h

lemma orth_move (a b : E) (h : ‖a‖ = ‖b‖) : ∃ f : E ≃ₗᵢ[ℝ] E, f a = b := by
  let K : Submodule ℝ E := ℝ ∙ (a+b)
  have h₁ : a+b ∈ K := Submodule.mem_span_singleton_self _
  have h₂ : a-b ∈ Kᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq, h,
      real_inner_comm b a]
    ring
  refine ⟨K.reflection, ?_⟩
  have ha : a = (2 : ℝ)⁻¹ • ((a+b)+(a-b)) := by module
  calc
    K.reflection a = K.reflection ((2 : ℝ)⁻¹ • ((a+b)+(a-b))) :=
      congrArg (fun y => K.reflection y) ha
    _ = b := by
      rw [map_smul, map_add, refl_mem _ _ h₁, refl_orth _ _ h₂]
      module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def w (a b c e x : E) : ℝ :=
  ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪e, x⟫ / ‖x‖ ^ 2

lemma intw (h : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E)) (a b c e : E) :
    Integrable (w a b c e) (stdGaussian E) := by
  apply (h.const_mul (‖a‖ * ‖b‖ * ‖c‖ * ‖e‖)).mono'
  · unfold w
    exact (by fun_prop : Measurable (fun x : E =>
      ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪e, x⟫ / ‖x‖ ^ 2)).aestronglyMeasurable
  · filter_upwards with x
    by_cases hx : x = 0
    · simp [hx, w]
    · have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
      simp only [w, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp]
      apply (div_le_iff₀ hp).2
      calc
        _ ≤ (‖a‖ * ‖x‖) * (‖b‖ * ‖x‖) * (‖c‖ * ‖x‖) * (‖e‖ * ‖x‖) := by
          gcongr <;> apply abs_real_inner_le_norm
        _ = _ := by ring

noncomputable def moment (a b c e : E) : ℝ :=
  ∫ x, w a b c e x ∂(stdGaussian E)

lemma move (f : E ≃ₗᵢ[ℝ] E) (a : E) :
    moment (f a) (f a) (f a) (f a) = moment a a a a := by
  unfold moment
  have hm : Measurable (w (f a) (f a) (f a) (f a)) := by unfold w; fun_prop
  conv_lhs => rw [← stdGaussian_map f, integral_map f.continuous.measurable.aemeasurable
    hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  simp [w, f.inner_map_map]

lemma scale (r : ℝ) (a : E) :
    moment (r • a) (r • a) (r • a) (r • a) = r ^ 4 * moment a a a a := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold w
  simp only [real_inner_smul_left]
  ring

def diff (F : E → ℝ) (a b : E) : ℝ := F (a + b) - F (a - b)

def polar (F : E → ℝ) (a b c e : E) : ℝ :=
  diff (fun y => diff (fun z => diff F z e) y c) a b

lemma polar_moment (h : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E)) (a b c e : E) :
    polar (fun a => moment a a a a) a b c e = 192 * moment a b c e := by
  unfold moment
  rw [← integral_const_mul]
  have hi (a : E) := intw h a a a a
  simp only [polar, diff]
  repeat' rw [← integral_sub]
  all_goals try (repeat' first | apply Integrable.sub | exact hi _)
  apply integral_congr_ae
  filter_upwards with x
  simp only [w, inner_add_left, inner_sub_left]
  ring

lemma polar_norm (K : ℝ) (a b c e : E) :
    polar (fun a : E => K * ‖a‖ ^ 4) a b c e =
      64 * K * (⟪a,b⟫ * ⟪c,e⟫ + ⟪a,c⟫ * ⟪b,e⟫ + ⟪a,e⟫ * ⟪b,c⟫) := by
  simp only [polar, diff, show ∀ v : E, ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 from
    fun v => by ring, ← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right]
  rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm e a,
    real_inner_comm c b, real_inner_comm e b, real_inner_comm e c]
  ring

noncomputable def e {d : ℕ} (i : Fin d) : V d := EuclideanSpace.single i 1

def delta {d : ℕ} (i j : Fin d) : ℝ := if i = j then 1 else 0

lemma e_coord {d : ℕ} (i : Fin d) (x : V d) : ⟪e i, x⟫ = x.ofLp i := by
  simp [e, EuclideanSpace.inner_single_left]

lemma e_inner {d : ℕ} (i j : Fin d) : ⟪e i, e j⟫ = delta i j := by
  rw [e_coord]
  by_cases h : i = j
  · subst j
    simp [e, delta]
  · simp [e, delta, h]

lemma sum_delta {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (∑ j, f j * delta i j) = f i := by
  simp [delta, mul_ite]

lemma norm_sum {d : ℕ} (x : V d) : ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

lemma w_sum {d : ℕ} (x : V d) :
    (∑ i : Fin d, ∑ j : Fin d, w (e i) (e i) (e j) (e j) x) = ‖x‖ ^ 2 := by
  calc
    _ = ((∑ i, (x.ofLp i)^2) * (∑ j, (x.ofLp j)^2)) / ‖x‖^2 := by
      simp only [w, e_coord, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [← norm_sum]
      by_cases h : x = 0
      · simp [h]
      · field_simp [norm_ne_zero_iff.mpr h]

lemma wick {d : ℕ} (hd : 0 < d) (i j k l : Fin d) :
    moment (e i) (e j) (e k) (e l) =
    (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
      ((d : ℝ) + 2) := by
  let u : V d := e ⟨0, hd⟩
  have hu : ‖u‖ = 1 := by simp [u, e]
  let K := moment u u u u
  have diag (a : V d) : moment a a a a = K * ‖a‖ ^ 4 := by
    obtain ⟨f, hf⟩ := orth_move a (‖a‖ • u) (by simp [norm_smul, hu])
    rw [← move f a, hf, scale]
    exact mul_comm _ _
  have hin := (norm_int_and_mean d).1
  have hw (i j k l : Fin d) :
      moment (e i) (e j) (e k) (e l) =
        K / 3 * (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) := by
    have H := polar_moment hin (e i) (e j) (e k) (e l)
    rw [show (fun a : V d => moment a a a a) = (fun a : V d => K * ‖a‖^4) from
      funext diag, polar_norm] at H
    simp only [e_inner] at H
    linarith
  have hs : (∑ i : Fin d, ∑ j : Fin d, moment (e i) (e i) (e j) (e j)) = d := by
    unfold moment
    calc
      _ = ∑ i : Fin d, ∫ x, ∑ j : Fin d, w (e i) (e i) (e j) (e j) x
          ∂stdGaussian (V d) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (integral_finsetSum Finset.univ (fun j _ => intw hin (e i) (e i) (e j) (e j))).symm
      _ = ∫ x, ∑ i : Fin d, ∑ j : Fin d, w (e i) (e i) (e j) (e j) x
          ∂stdGaussian (V d) :=
        (integral_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum Finset.univ (fun j _ => intw hin (e i) (e i) (e j) (e j)))).symm
      _ = _ := by simp_rw [w_sum]; exact (norm_int_and_mean d).2
  have hj (i : Fin d) :
      (∑ j : Fin d, K / 3 * (delta i i * delta j j + delta i j * delta i j +
        delta i j * delta i j)) = K / 3 * ((d : ℝ) + 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have hδ (j : Fin d) : delta i j * delta i j = delta i j := by
      by_cases h : i = j <;> simp [delta, h]
    simp only [hδ, Finset.sum_add_distrib, show ∀ k : Fin d, delta k k = 1 from
      fun k => by simp [delta], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show (∑ j : Fin d, delta i j) = 1 from by simpa using sum_delta i (fun _ => 1)]
    ring
  simp_rw [hw, hj] at hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : K / 3 = 1 / ((d : ℝ) + 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    apply (eq_div_iff (by positivity : (d : ℝ) + 2 ≠ 0)).2
    exact mul_left_cancel₀ hd'.ne' (by simpa using hs)
  rw [hw, hc]
  ring

lemma contract {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l *
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k)) =
    A.trace * B.trace + 2 * (A * B).trace := by
  have hl (i j k : Fin d) :
      (∑ l, A i j * B k l *
        (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k)) =
      A i j * delta i j * B k k + A i j * delta i k * B k j +
        A i j * delta j k * B k i := by
    calc
      _ = (∑ l, (A i j * delta i j * B k l) * delta k l) +
          (∑ l, (A i j * delta i k * B k l) * delta j l) +
          (∑ l, (A i j * delta j k * B k l) * delta i l) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by simp only [sum_delta]
  have hk (i j : Fin d) :
      (∑ k, (A i j * delta i j * B k k + A i j * delta i k * B k j +
        A i j * delta j k * B k i)) =
      (A i j * B.trace) * delta i j + 2 * (A i j * B j i) := by
    have hs : B i j = B j i := (congrFun (congrFun hB j) i)
    simp only [Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have h₁ : (∑ k, A i j * delta i k * B k j) = A i j * B i j := by
      simpa only [mul_right_comm] using sum_delta i (fun k => A i j * B k j)
    have h₂ : (∑ k, A i j * delta j k * B k i) = A i j * B j i := by
      simpa only [mul_right_comm] using sum_delta j (fun k => A i j * B k i)
    rw [h₁, h₂, hs]
    change A i j * delta i j * B.trace + _ + _ = _
    ring
  simp only [hl, hk, Finset.sum_add_distrib, sum_delta, ← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

lemma expand {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x) =
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * w (e i) (e j) (e k) (e l) (U d x) := by
  have hQ (M : Matrix (Fin d) (Fin d) ℝ) :
      x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * (M i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hQ A, hQ B]
  simp only [w, e_coord, of_U, norm_U, dotProduct]
  simp only [pow_two]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_div]
  repeat' first | (apply Finset.sum_congr rfl; intro _ _)
  ring

lemma calculate {d : ℕ} (hd : 0 < d) (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    (∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x) ∂P d) =
      (A.trace * B.trace + 2 * (A * B).trace) / ((d : ℝ) + 2) := by
  simp_rw [expand A B]
  let F (i j k l : Fin d) (x : V d) := A i j * B k l * w (e i) (e j) (e k) (e l) x
  have hf (i j k l : Fin d) : Integrable (F i j k l) (stdGaussian (V d)) :=
    (intw (norm_int_and_mean d).1 _ _ _ _).const_mul _
  have hf₁ (i j k : Fin d) : Integrable (fun x => ∑ l, F i j k l x) (stdGaussian (V d)) :=
    integrable_finsetSum _ (fun l _ => hf i j k l)
  have hf₂ (i j : Fin d) : Integrable (fun x => ∑ k, ∑ l, F i j k l x) (stdGaussian (V d)) :=
    integrable_finsetSum _ (fun k _ => hf₁ i j k)
  have hf₃ (i : Fin d) : Integrable (fun x => ∑ j, ∑ k, ∑ l, F i j k l x)
      (stdGaussian (V d)) :=
    integrable_finsetSum _ (fun j _ => hf₂ i j)
  have hf₄ := integrable_finsetSum Finset.univ (fun i _ => hf₃ i)
  change (∫ x, (∑ i, ∑ j, ∑ k, ∑ l, F i j k l (U d x)) ∂P d) = _
  have hm : AEStronglyMeasurable (fun x => ∑ i, ∑ j, ∑ k, ∑ l, F i j k l x)
      (Measure.map (U d) (P d)) := by
    rw [mapU]
    exact hf₄.aestronglyMeasurable
  rw [← integral_map (U d).continuous.measurable.aemeasurable hm, mapU]
  rw [integral_finsetSum Finset.univ (fun i _ => hf₃ i)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hf₂ _ j),
    integral_finsetSum Finset.univ (fun k _ => hf₁ _ _ k),
    integral_finsetSum Finset.univ (fun l _ => hf _ _ _ l)]
  have hmoment (a b c e : V d) :
      (∫ x, w a b c e x ∂stdGaussian (V d)) = moment a b c e := rfl
  simp only [F, integral_const_mul, hmoment, wick hd, ← mul_div_assoc, ← Finset.sum_div,
    contract A B hB]

end GaussianFourth

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := by
  intro d A B hA hB
  cases d with
  | zero => simp [Matrix.trace, dotProduct]
  | succ d => exact GaussianFourth.calculate (Nat.succ_pos d) A B hB
