import OMAStatements.S_mo_135113

open OMA.S_mo_135113 MeasureTheory

namespace OMA.P135113

/-! ### Integrals over the unit cube -/

noncomputable def m : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsFiniteMeasure m := by unfold m; infer_instance

theorem m_int (u : ℝ → ℝ) : ∫ x, u x ∂m = ∫ x in (0 : ℝ)..1, u x := by
  rw [intervalIntegral.integral_of_le zero_le_one]; rfl

/-- A finite measure carried by a compact set. -/
def Good {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ μ Kᶜ = 0

theorem good_m : Good m := by
  refine ⟨Set.Icc 0 1, isCompact_Icc, ?_⟩
  rw [m, Measure.restrict_apply measurableSet_Icc.compl]
  have : (Set.Icc (0 : ℝ) 1)ᶜ ∩ Set.Ioc 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩; exact h1 ⟨h2.le, h3⟩
  rw [this, measure_empty]

theorem good_prod {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Good μ) (h' : Good ν) :
    Good (μ.prod ν) := by
  obtain ⟨K, hK, h1⟩ := h
  obtain ⟨L, hL, h2⟩ := h'
  refine ⟨K ×ˢ L, hK.prod hL, measure_mono_null (t := Kᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Lᶜ) ?_ ?_⟩
  · rintro ⟨x, y⟩ hxy
    by_cases hx : x ∈ K
    · exact Or.inr ⟨trivial, fun hy => hxy ⟨hx, hy⟩⟩
    · exact Or.inl ⟨hx, trivial⟩
  · refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod] <;> simp [h1, h2]

theorem good_int {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : Good μ) {u : X → ℝ} (hu : Continuous u) : Integrable u μ := by
  obtain ⟨K, hK, h0⟩ := h
  have h1 : IntegrableOn u K μ := hu.continuousOn.integrableOn_compact hK
  have h2 : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h0)
  rwa [IntegrableOn, h2] at h1

theorem per_shift {u : ℝ → ℝ} (hu : ∀ t, u (t + 1) = u t) (c : ℝ) : ∫ t, u (t + c) ∂m = ∫ t, u t ∂m := by
  rw [m_int, m_int, intervalIntegral.integral_comp_add_right]
  have := (show Function.Periodic u 1 from hu).intervalIntegral_add_eq c 0
  rw [zero_add] at *
  rwa [add_comm 1 c]

theorem ftc {u u' : ℝ → ℝ} (h : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') : ∫ x, u' x ∂m = u 1 - u 0 := by
  rw [m_int]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)

noncomputable abbrev m2 : Measure (ℝ × ℝ) := m.prod m
noncomputable abbrev m3 : Measure (ℝ × ℝ × ℝ) := m.prod m2
noncomputable abbrev m4 : Measure (ℝ × ℝ × ℝ × ℝ) := m.prod m3

theorem g2 : Good m2 := good_prod good_m good_m
theorem g3 : Good m3 := good_prod good_m g2
theorem g4 : Good m4 := good_prod good_m g3

theorem int_x {F F' : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) (hc : Continuous F')
    (hd : ∀ x y s t, HasDerivAt (fun x => F (x, y, s, t)) (F' (x, y, s, t)) x)
    (ht : ∀ x y s t, F (x, y, s, t + 1) = F (x, y, s, t))
    (hx : ∀ y s t, F (1, y, s, t + y) = F (0, y, s, t)) : ∫ q, F' q ∂m4 = 0 := by
  rw [integral_prod_symm _ (good_int g4 hc)]
  have h1 : ∀ r : ℝ × ℝ × ℝ, ∫ x, F' (x, r) ∂m = F (1, r) - F (0, r) := fun ⟨y, s, t⟩ =>
    ftc (u := fun x => F (x, y, s, t)) (fun x => hd x y s t) (by fun_prop)
  simp only [h1]
  have c1 : Continuous fun r : ℝ × ℝ × ℝ => F (1, r) := by fun_prop
  have c0 : Continuous fun r : ℝ × ℝ × ℝ => F (0, r) := by fun_prop
  rw [integral_sub (good_int g3 c1) (good_int g3 c0), integral_prod _ (good_int g3 c1),
    integral_prod _ (good_int g3 c0), sub_eq_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have c1' : Continuous fun r : ℝ × ℝ => F (1, y, r) := by fun_prop
  have c0' : Continuous fun r : ℝ × ℝ => F (0, y, r) := by fun_prop
  simp only
  rw [integral_prod _ (good_int g2 c1'), integral_prod _ (good_int g2 c0')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [← per_shift (u := fun t => F (1, y, s, t)) (fun t => ht 1 y s t) y]
  simp only [hx]

theorem int_y {F F' : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) (hc : Continuous F')
    (hd : ∀ x y s t, HasDerivAt (fun y => F (x, y, s, t)) (F' (x, y, s, t)) y)
    (ht : ∀ x y s t, F (x, y, s, t + 1) = F (x, y, s, t))
    (hy : ∀ x s t, F (x, 1, s, t - x) = F (x, 0, s, t)) : ∫ q, F' q ∂m4 = 0 := by
  rw [integral_prod _ (good_int g4 hc)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  have hc' : Continuous fun r : ℝ × ℝ × ℝ => F' (x, r) := by fun_prop
  simp only [Pi.zero_apply]
  rw [integral_prod_symm _ (good_int g3 hc')]
  have h1 : ∀ r : ℝ × ℝ, ∫ y, F' (x, y, r) ∂m = F (x, 1, r) - F (x, 0, r) := fun ⟨s, t⟩ =>
    ftc (u := fun y => F (x, y, s, t)) (fun y => hd x y s t) (by fun_prop)
  simp only [h1]
  have c1 : Continuous fun r : ℝ × ℝ => F (x, 1, r) := by fun_prop
  have c0 : Continuous fun r : ℝ × ℝ => F (x, 0, r) := by fun_prop
  rw [integral_sub (good_int g2 c1) (good_int g2 c0), integral_prod _ (good_int g2 c1),
    integral_prod _ (good_int g2 c0), sub_eq_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [← per_shift (u := fun t => F (x, 1, s, t)) (fun t => ht x 1 s t) (-x)]
  simp only [← sub_eq_add_neg, hy]

theorem int_s {F F' : ℝ × ℝ × ℝ × ℝ → ℝ} (c : ℝ → ℝ → ℝ) (hcc : Continuous fun q : ℝ × ℝ => c q.1 q.2)
    (hc : Continuous F')
    (hd : ∀ x y s t, HasDerivAt (fun s => F (x, y, s, t)) (F' (x, y, s, t)) s)
    (hs : ∀ x y s t, F (x, y, s + 1, t) = F (x, y, s, t)) : ∫ q, c q.1 q.2.1 * F' q ∂m4 = 0 := by
  have h0 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => c q.1 q.2.1 * F' q :=
    (hcc.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1))).mul hc
  rw [integral_prod _ (good_int g4 h0)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  have h0' : Continuous fun r : ℝ × ℝ × ℝ => c x r.1 * F' (x, r) :=
    h0.comp (by fun_prop : Continuous fun r : ℝ × ℝ × ℝ => (x, r))
  rw [integral_prod _ (good_int g3 h0')]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  have hc' : Continuous fun r : ℝ × ℝ => F' (x, y, r) := by fun_prop
  rw [integral_prod_symm _ (good_int g2 hc')]
  have h1 : ∀ t, ∫ s, F' (x, y, s, t) ∂m = 0 := fun t => by
    rw [ftc (u := fun s => F (x, y, s, t)) (fun s => hd x y s t) (by fun_prop)]
    have := hs x y 0 t
    rw [zero_add] at this
    rw [this, sub_self]
  simp only [h1, integral_zero, mul_zero]

theorem int_t {F F' : ℝ × ℝ × ℝ × ℝ → ℝ} (c : ℝ → ℝ → ℝ) (hcc : Continuous fun q : ℝ × ℝ => c q.1 q.2)
    (hc : Continuous F')
    (hd : ∀ x y s t, HasDerivAt (fun t => F (x, y, s, t)) (F' (x, y, s, t)) t)
    (ht : ∀ x y s t, F (x, y, s, t + 1) = F (x, y, s, t)) : ∫ q, c q.1 q.2.1 * F' q ∂m4 = 0 := by
  have h0 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => c q.1 q.2.1 * F' q :=
    (hcc.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1))).mul hc
  rw [integral_prod _ (good_int g4 h0)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  have h0' : Continuous fun r : ℝ × ℝ × ℝ => c x r.1 * F' (x, r) :=
    h0.comp (by fun_prop : Continuous fun r : ℝ × ℝ × ℝ => (x, r))
  rw [integral_prod _ (good_int g3 h0')]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  have hc' : Continuous fun r : ℝ × ℝ => F' (x, y, r) := by fun_prop
  rw [integral_prod _ (good_int g2 hc')]
  have h1 : ∀ s, ∫ t, F' (x, y, s, t) ∂m = 0 := fun s => by
    rw [ftc (u := fun t => F (x, y, s, t)) (fun t => hd x y s t) (by fun_prop)]
    have := ht x y s 0
    rw [zero_add] at this
    rw [this, sub_self]
  simp only [h1, integral_zero, mul_zero]

/-! ### The action -/

theorem act_apply (g : Gam) (p : E) (i : Fin 3) : act g p i =
    ![p 0 + g.1.toComplex, p 1 + starRingEnd ℂ g.1.toComplex * p 0 + g.2.1.toComplex, p 2 + g.2.2.toComplex] i := rfl

noncomputable def lin (g : Gam) : E →L[ℂ] E :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 1 + starRingEnd ℂ g.1.toComplex • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 2]

theorem lin_apply (g : Gam) (v : E) : lin g v = ![v 0, v 1 + starRingEnd ℂ g.1.toComplex * v 0, v 2] := by
  funext i; fin_cases i <;> simp [lin]

theorem act_eq (g : Gam) : act g = fun p => lin g p + ![g.1.toComplex, g.2.1.toComplex, g.2.2.toComplex] := by
  funext p i; rw [lin_apply]; fin_cases i <;> simp [act]

theorem act_deriv (g : Gam) (p : E) : HasFDerivAt (act g) (lin g) p := by
  rw [act_eq]; exact (lin g).hasFDerivAt.add_const _

theorem act_deriv_real (g : Gam) (p : E) : fderiv ℝ (act g) p = (lin g).restrictScalars ℝ :=
  ((act_deriv g p).restrictScalars ℝ).fderiv

/-! ### Frame -/

noncomputable def e0 : E := ![1, 0, 0]
noncomputable def e0' : E := ![Complex.I, 0, 0]
noncomputable def z : E := ![0, 1, 0]
noncomputable def z' : E := ![0, Complex.I, 0]

noncomputable def P (q : ℝ × ℝ × ℝ × ℝ) : E := ![q.1 + q.2.1 * Complex.I, q.2.2.1 + q.2.2.2 * Complex.I, 0]

theorem P_cont : Continuous P := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [P] <;> fun_prop

noncomputable def XX (p : E) : E := e0 + ((p 0).re • z - (p 0).im • z')
noncomputable def YY (p : E) : E := e0' + ((p 0).im • z + (p 0).re • z')

theorem lin_z (g : Gam) : lin g z = z := by rw [lin_apply]; funext i; fin_cases i <;> simp [z]
theorem lin_z' (g : Gam) : lin g z' = z' := by rw [lin_apply]; funext i; fin_cases i <;> simp [z']
theorem lin_XX (g : Gam) (p : E) : lin g (XX p) = XX (act g p) := by
  rw [lin_apply]; funext i
  fin_cases i
  · simp [XX, e0, z, z', act]
  · apply Complex.ext <;> simp [XX, e0, z, z', act] <;> ring
  · simp [XX, e0, z, z', act]
theorem lin_YY (g : Gam) (p : E) : lin g (YY p) = YY (act g p) := by
  rw [lin_apply]; funext i
  fin_cases i
  · simp [YY, e0', z, z', act]
  · apply Complex.ext <;> simp [YY, e0', z, z', act] <;> ring
  · simp [YY, e0', z, z', act]

section forms
variable (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ)

noncomputable def W (u v : E) (p : E) : ℝ := ω p ![u, v]

variable {ω}

theorem upd0 (u v x : E) : Function.update ![u, v] 0 x = ![x, v] := by funext i; fin_cases i <;> rfl
theorem upd1 (u v x : E) : Function.update ![u, v] 1 x = ![u, x] := by funext i; fin_cases i <;> rfl

theorem W_add_left (u u' v p : E) : W ω (u + u') v p = W ω u v p + W ω u' v p := by
  have := (ω p).map_update_add ![u, v] 0 u u'
  simp only [upd0] at this
  exact this
theorem W_smul_left (c : ℝ) (u v p : E) : W ω (c • u) v p = c * W ω u v p := by
  have := (ω p).map_update_smul ![u, v] 0 c u
  simp only [upd0] at this
  exact this
theorem W_add_right (u v v' p : E) : W ω u (v + v') p = W ω u v p + W ω u v' p := by
  have := (ω p).map_update_add ![u, v] 1 v v'
  simp only [upd1] at this
  exact this
theorem W_smul_right (c : ℝ) (u v p : E) : W ω u (c • v) p = c * W ω u v p := by
  have := (ω p).map_update_smul ![u, v] 1 c v
  simp only [upd1] at this
  exact this
theorem W_self (u p : E) : W ω u u p = 0 :=
  (ω p).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
theorem W_neg (u v p : E) : W ω u v p = -W ω v u p := by
  have h := W_self (ω := ω) (u + v) p
  rw [W_add_left, W_add_right, W_add_right, W_self, W_self] at h
  linarith

theorem W_smooth (h : ContDiff ℝ (⊤ : ℕ∞) ω) (u v : E) : ContDiff ℝ (⊤ : ℕ∞) (W ω u v) :=
  (ContinuousAlternatingMap.apply ℝ E ℝ ![u, v]).contDiff.comp h

/-- Closedness on three fixed vectors. -/
theorem W_closed (h : ClosedForm ω) (u v w p : E) :
    fderiv ℝ (W ω v w) p u - fderiv ℝ (W ω u w) p v + fderiv ℝ (W ω u v) p w = 0 := by
  have h1 : extDeriv ω p ![u, v, w] = 0 := by rw [h.2.1]; rfl
  rw [extDeriv_apply (h.1.differentiable (by simp) p), Fin.sum_univ_three] at h1
  have r0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
  have r1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have r2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [r0, r1, r2] at h1
  simp at h1
  change fderiv ℝ (fun p => ω p ![v, w]) p u - fderiv ℝ (fun p => ω p ![u, w]) p v +
    fderiv ℝ (fun p => ω p ![u, v]) p w = 0
  linarith

theorem inv2 (h : ClosedForm ω) (g : Gam) (p u v : E) : ω (act g p) ![lin g u, lin g v] = ω p ![u, v] := by
  have h1 := congrArg (fun η => η ![u, v]) (h.2.2 g p)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, act_deriv_real] at h1
  rw [← h1]; congr 1; funext i; fin_cases i <;> rfl

/-- The three periodic functions. -/
noncomputable def ff (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ) (p : E) : ℝ := W ω e0' z p + (p 0).re * W ω z' z p
noncomputable def gg (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ) (p : E) : ℝ := W ω e0 z p - (p 0).im * W ω z' z p
noncomputable def hh (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ) (p : E) : ℝ := W ω (XX p) (YY p) p

theorem ff_eq (p : E) : ff ω p = W ω (YY p) z p := by
  rw [YY, W_add_left, W_add_left, W_smul_left, W_smul_left, W_self, ff]; ring
theorem gg_eq (p : E) : gg ω p = W ω (XX p) z p := by
  rw [XX, sub_eq_add_neg, ← neg_smul, W_add_left, W_add_left, W_smul_left, W_smul_left, W_self, gg]; ring

theorem ff_inv (h : ClosedForm ω) (g : Gam) (p : E) : ff ω (act g p) = ff ω p := by
  rw [ff_eq, ff_eq, W, W, ← inv2 h g p, lin_z, lin_YY]
theorem gg_inv (h : ClosedForm ω) (g : Gam) (p : E) : gg ω (act g p) = gg ω p := by
  rw [gg_eq, gg_eq, W, W, ← inv2 h g p, lin_z, lin_XX]
theorem hh_inv (h : ClosedForm ω) (g : Gam) (p : E) : hh ω (act g p) = hh ω p := by
  rw [hh, hh, W, W, ← inv2 h g p, lin_YY, lin_XX]

noncomputable def reL : E →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0)
noncomputable def imL : E →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0)

theorem hh_eq (p : E) : hh ω p = W ω e0 e0' p + imL p * W ω e0 z p + reL p * W ω e0 z' p - reL p * W ω e0' z p +
    imL p * W ω e0' z' p + (reL p ^ 2 + imL p ^ 2) * W ω z z' p := by
  rw [hh, XX, YY, sub_eq_add_neg, ← neg_smul]
  simp only [W_add_left, W_add_right, W_smul_left, W_smul_right, W_self]
  rw [W_neg z e0', W_neg z' e0', W_neg z' z]
  change _ = _ + (p 0).im * _ + (p 0).re * _ - (p 0).re * _ + (p 0).im * _ + ((p 0).re ^ 2 + (p 0).im ^ 2) * _
  ring

theorem ff_smooth (h : ClosedForm ω) : ContDiff ℝ (⊤ : ℕ∞) (ff ω) :=
  (W_smooth h.1 _ _).add (reL.contDiff.mul (W_smooth h.1 _ _))
theorem gg_smooth (h : ClosedForm ω) : ContDiff ℝ (⊤ : ℕ∞) (gg ω) :=
  (W_smooth h.1 _ _).sub (imL.contDiff.mul (W_smooth h.1 _ _))
theorem hh_smooth (h : ClosedForm ω) : ContDiff ℝ (⊤ : ℕ∞) (hh ω) := by
  have e : hh ω = fun p => W ω e0 e0' p + imL p * W ω e0 z p + reL p * W ω e0 z' p - reL p * W ω e0' z p +
    imL p * W ω e0' z' p + (reL p ^ 2 + imL p ^ 2) * W ω z z' p := funext hh_eq
  rw [e]
  have a := reL.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  have b := imL.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  have w := fun u v => W_smooth h.1 u v
  exact ((((w _ _).add (b.mul (w _ _))).add (a.mul (w _ _))).sub (a.mul (w _ _))).add (b.mul (w _ _)) |>.add
    (((a.pow 2).add (b.pow 2)).mul (w _ _))

theorem W_diff (h : ClosedForm ω) (u v p : E) : DifferentiableAt ℝ (W ω u v) p :=
  (W_smooth h.1 u v).differentiable (by simp) p

theorem dff (h : ClosedForm ω) (p v : E) : fderiv ℝ (ff ω) p v =
    fderiv ℝ (W ω e0' z) p v + ((p 0).re * fderiv ℝ (W ω z' z) p v + reL v * W ω z' z p) := by
  have h1 := (W_diff h e0' z p).hasFDerivAt.add (reL.hasFDerivAt (x := p) |>.mul (W_diff h z' z p).hasFDerivAt)
  have : HasFDerivAt (ff ω) _ p := h1
  rw [this.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ + ((p 0).re * _ + _) = _
  ring

theorem dgg (h : ClosedForm ω) (p v : E) : fderiv ℝ (gg ω) p v =
    fderiv ℝ (W ω e0 z) p v - ((p 0).im * fderiv ℝ (W ω z' z) p v + imL v * W ω z' z p) := by
  have h1 := (W_diff h e0 z p).hasFDerivAt.sub (imL.hasFDerivAt (x := p) |>.mul (W_diff h z' z p).hasFDerivAt)
  have : HasFDerivAt (gg ω) _ p := h1
  rw [this.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ - ((p 0).im * _ + _) = _
  ring

theorem dhh (h : ClosedForm ω) (p : E) : fderiv ℝ (hh ω) p z =
    fderiv ℝ (W ω e0 e0') p z + (p 0).im * fderiv ℝ (W ω e0 z) p z + (p 0).re * fderiv ℝ (W ω e0 z') p z
      - (p 0).re * fderiv ℝ (W ω e0' z) p z + (p 0).im * fderiv ℝ (W ω e0' z') p z
      + ((p 0).re ^ 2 + (p 0).im ^ 2) * fderiv ℝ (W ω z z') p z := by
  have hl : ∀ {F : E → ℝ}, DifferentiableAt ℝ F p → HasDerivAt (fun τ : ℝ => F (p + τ • z)) (fderiv ℝ F p z) 0 := by
    intro F hF
    have h1 : HasDerivAt (fun τ : ℝ => p + τ • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    have h2 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • z) := by simpa using hF.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hre : ∀ τ : ℝ, reL (p + τ • z) = (p 0).re := fun τ => by
    change (p 0 + τ • z 0).re = _; simp [z]
  have him : ∀ τ : ℝ, imL (p + τ • z) = (p 0).im := fun τ => by
    change (p 0 + τ • z 0).im = _; simp [z]
  have h1 := hl ((hh_smooth h).differentiable (by simp) p)
  have e : (fun τ : ℝ => hh ω (p + τ • z)) = fun τ : ℝ => W ω e0 e0' (p + τ • z) + (p 0).im * W ω e0 z (p + τ • z)
      + (p 0).re * W ω e0 z' (p + τ • z) - (p 0).re * W ω e0' z (p + τ • z) + (p 0).im * W ω e0' z' (p + τ • z)
      + ((p 0).re ^ 2 + (p 0).im ^ 2) * W ω z z' (p + τ • z) := by
    funext τ; rw [hh_eq, hre, him]
  rw [e] at h1
  have w := fun u v => hl (W_diff h u v p)
  exact h1.unique ((((((w e0 e0').add ((w e0 z).const_mul _)).add ((w e0 z').const_mul _)).sub
    ((w e0' z).const_mul _)).add ((w e0' z').const_mul _)).add ((w z z').const_mul _))

/-- The structure equation: `2 ω(i z, z)` is a combination of derivatives of periodic functions. -/
theorem structure_eq (h : ClosedForm ω) (p : E) :
    2 * W ω z' z p = fderiv ℝ (ff ω) p e0 + (p 0).re * fderiv ℝ (ff ω) p z - (p 0).im * fderiv ℝ (ff ω) p z'
      - fderiv ℝ (gg ω) p e0' - (p 0).im * fderiv ℝ (gg ω) p z - (p 0).re * fderiv ℝ (gg ω) p z'
      + fderiv ℝ (hh ω) p z := by
  have a1 : reL e0 = 1 := by simp [reL, e0]
  have a2 : reL z = 0 := by simp [reL, z]
  have a3 : reL z' = 0 := by simp [reL, z']
  have b1 : imL e0' = 1 := by simp [imL, e0']
  have b2 : imL z = 0 := by simp [imL, z]
  have b3 : imL z' = 0 := by simp [imL, z']
  rw [dff h, dff h, dff h, dgg h, dgg h, dgg h, dhh h, a1, a2, a3, b1, b2, b3]
  have c1 := W_closed h e0 e0' z p
  have c2 := W_closed h e0 z' z p
  have c3 := W_closed h z e0' z p
  have c4 := W_closed h z' e0' z p
  have c5 := W_closed h z z' z p
  have s1 : W ω z e0' = fun p => -W ω e0' z p := funext fun p => W_neg _ _ _
  have s2 : W ω z' e0' = fun p => -W ω e0' z' p := funext fun p => W_neg _ _ _
  have s3 : W ω z z = fun _ => 0 := funext fun p => W_self _ _
  rw [s1] at c3
  rw [s2] at c4
  rw [s3] at c3 c5
  simp only [fderiv_fun_neg, fderiv_fun_const, ContinuousLinearMap.neg_apply, Pi.zero_apply,
    ContinuousLinearMap.zero_apply] at c3 c4 c5
  linear_combination -c1 - (p 0).re * c2 + (p 0).im * c4 - ((p 0).re ^ 2 + (p 0).im ^ 2) * c5

end forms

/-! ### No positive form -/

theorem dP (x y s t : ℝ) : HasDerivAt (fun x => P (x, y, s, t)) e0 x ∧ HasDerivAt (fun y => P (x, y, s, t)) e0' y ∧
    HasDerivAt (fun s => P (x, y, s, t)) z s ∧ HasDerivAt (fun t => P (x, y, s, t)) z' t := by
  have h1 : ∀ (a : ℝ) (c : ℂ), HasDerivAt (fun a : ℝ => (a : ℂ) + c) 1 a := fun a c =>
    (hasDerivAt_id a).ofReal_comp.add_const c
  have h2 : ∀ (a : ℝ) (c : ℂ), HasDerivAt (fun a : ℝ => c + (a : ℂ) * Complex.I) Complex.I a := fun a c => by
    simpa using ((hasDerivAt_id a).ofReal_comp.mul_const Complex.I).const_add c
  refine ⟨hasDerivAt_pi.2 fun i => ?_, hasDerivAt_pi.2 fun i => ?_, hasDerivAt_pi.2 fun i => ?_,
    hasDerivAt_pi.2 fun i => ?_⟩ <;> fin_cases i
  · exact h1 x ((y : ℂ) * Complex.I)
  · exact hasDerivAt_const x ((s : ℂ) + t * Complex.I)
  · exact hasDerivAt_const x (0 : ℂ)
  · exact h2 y (x : ℂ)
  · exact hasDerivAt_const y ((s : ℂ) + t * Complex.I)
  · exact hasDerivAt_const y (0 : ℂ)
  · exact hasDerivAt_const s ((x : ℂ) + y * Complex.I)
  · exact h1 s ((t : ℂ) * Complex.I)
  · exact hasDerivAt_const s (0 : ℂ)
  · exact hasDerivAt_const t ((x : ℂ) + y * Complex.I)
  · exact h2 t (s : ℂ)
  · exact hasDerivAt_const t (0 : ℂ)

theorem P_s (x y s t : ℝ) : P (x, y, s + 1, t) = act (0, 1, 0) (P (x, y, s, t)) := by
  funext i; fin_cases i <;> simp [P, act]; ring
theorem P_t (x y s t : ℝ) : P (x, y, s, t + 1) = act (0, ⟨0, 1⟩, 0) (P (x, y, s, t)) := by
  funext i; fin_cases i <;> simp [P, act, GaussianInt.toComplex_def]; ring
theorem P_x (y s t : ℝ) : P (1, y, s, t + y) = act (1, 0, 0) (P (0, y, s, t)) := by
  funext i; fin_cases i <;> simp [P, act] <;> ring
theorem P_y (x s t : ℝ) : P (x, 1, s, t - x) = act (⟨0, 1⟩, 0, 0) (P (x, 0, s, t)) := by
  funext i; fin_cases i <;> simp [P, act, GaussianInt.toComplex_def] <;> ring

instance : IsProbabilityMeasure m := ⟨by simp [m]⟩

section final
variable {F : E → ℝ}

theorem cont_d (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : E) : Continuous fun q => fderiv ℝ F (P q) v :=
  ((hF.continuous_fderiv (by simp)).comp P_cont).clm_apply continuous_const

theorem chain (hF : ContDiff ℝ (⊤ : ℕ∞) F) {c : ℝ → E} {v : E} {a : ℝ} (h : HasDerivAt c v a) :
    HasDerivAt (fun a => F (c a)) (fderiv ℝ F (c a) v) a :=
  ((hF.differentiable (by simp) (c a)).hasFDerivAt).comp_hasDerivAt a h

variable (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hi : ∀ g p, F (act g p) = F p)
include hF hi

theorem Ix : ∫ q, fderiv ℝ F (P q) e0 ∂m4 = 0 :=
  int_x (F := fun q => F (P q)) (hF.continuous.comp P_cont) (cont_d hF _)
    (fun x y s t => chain hF (dP x y s t).1) (fun x y s t => by simp only [P_t, hi]) fun y s t => by simp only [P_x, hi]

theorem Iy : ∫ q, fderiv ℝ F (P q) e0' ∂m4 = 0 :=
  int_y (F := fun q => F (P q)) (hF.continuous.comp P_cont) (cont_d hF _)
    (fun x y s t => chain hF (dP x y s t).2.1) (fun x y s t => by simp only [P_t, hi]) fun y s t => by simp only [P_y, hi]

theorem Is (c : ℝ → ℝ → ℝ) (hc : Continuous fun q : ℝ × ℝ => c q.1 q.2) :
    ∫ q, c q.1 q.2.1 * fderiv ℝ F (P q) z ∂m4 = 0 :=
  int_s (F := fun q => F (P q)) c hc (cont_d hF _)
    (fun x y s t => chain hF (dP x y s t).2.2.1) (fun x y s t => by simp only [P_s, hi])

theorem It (c : ℝ → ℝ → ℝ) (hc : Continuous fun q : ℝ × ℝ => c q.1 q.2) :
    ∫ q, c q.1 q.2.1 * fderiv ℝ F (P q) z' ∂m4 = 0 :=
  int_t (F := fun q => F (P q)) c hc (cont_d hF _)
    (fun x y s t => chain hF (dP x y s t).2.2.2) (fun x y s t => by simp only [P_t, hi])

end final

theorem no_taming (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ) (h : ClosedForm ω)
    (hpos : ∀ p v, v ≠ 0 → 0 < ω p ![v, Complex.I • v]) : False := by
  have hz : z ≠ 0 := fun h0 => by simpa [z] using congrFun h0 1
  have hz' : Complex.I • z = z' := by funext i; fin_cases i <;> simp [z, z']
  have hN : ∀ p, 0 < -(2 * W ω z' z p) := fun p => by
    have := hpos p z hz
    rw [hz'] at this
    rw [W_neg]
    have h2 : W ω z z' p = ω p ![z, z'] := rfl
    rw [h2]; linarith
  have re0 : ∀ q, (P q 0).re = q.1 := fun q => by simp [P]
  have im0 : ∀ q, (P q 0).im = q.2.1 := fun q => by simp [P]
  have f1 := ff_smooth h
  have g1 := gg_smooth h
  have h1 := hh_smooth h
  have f2 := ff_inv h
  have g2 := gg_inv h
  have h2 := hh_inv h
  have cx : Continuous fun q : ℝ × ℝ => (fun x _ : ℝ => x) q.1 q.2 := continuous_fst
  have cy : Continuous fun q : ℝ × ℝ => (fun _ y : ℝ => y) q.1 q.2 := continuous_snd
  have c1 : Continuous fun q : ℝ × ℝ => (fun _ _ : ℝ => (1 : ℝ)) q.1 q.2 := continuous_const
  have qx : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.1 := continuous_fst
  have qy : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have I1 := Ix f1 f2
  have I2 := Is f1 f2 (fun x _ => x) cx
  have I3 := It f1 f2 (fun _ y => y) cy
  have I4 := Iy g1 g2
  have I5 := Is g1 g2 (fun _ y => y) cy
  have I6 := It g1 g2 (fun x _ => x) cx
  have I7 := Is h1 h2 (fun _ _ => 1) c1
  have k1 := good_int g4 (cont_d f1 e0)
  have k2 := good_int g4 (qx.mul (cont_d f1 z))
  have k3 := good_int g4 (qy.mul (cont_d f1 z'))
  have k4 := good_int g4 (cont_d g1 e0')
  have k5 := good_int g4 (qy.mul (cont_d g1 z))
  have k6 := good_int g4 (qx.mul (cont_d g1 z'))
  have k7 := good_int g4 ((continuous_const (y := (1 : ℝ))).mul (cont_d h1 z))
  have key : ∫ q, 2 * W ω z' z (P q) ∂m4 = 0 := by
    have e : (fun q => 2 * W ω z' z (P q)) = fun q => fderiv ℝ (ff ω) (P q) e0 + q.1 * fderiv ℝ (ff ω) (P q) z
        - q.2.1 * fderiv ℝ (ff ω) (P q) z' - fderiv ℝ (gg ω) (P q) e0' - q.2.1 * fderiv ℝ (gg ω) (P q) z
        - q.1 * fderiv ℝ (gg ω) (P q) z' + 1 * fderiv ℝ (hh ω) (P q) z := by
      funext q
      rw [structure_eq h, re0, im0, one_mul]
    have k12 := k1.add k2
    have k13 := k12.sub k3
    have k14 := k13.sub k4
    have k15 := k14.sub k5
    have k16 := k15.sub k6
    rw [e]
    refine (integral_add k16 k7).trans ?_
    refine (congrArg₂ (· + ·) ((integral_sub k15 k6).trans (congrArg₂ (· - ·) ((integral_sub k14 k5).trans
      (congrArg₂ (· - ·) ((integral_sub k13 k4).trans (congrArg₂ (· - ·) ((integral_sub k12 k3).trans
      (congrArg₂ (· - ·) ((integral_add k1 k2).trans (congrArg₂ (· + ·) I1 I2)) I3)) I4)) I5)) I6)) I7).trans ?_
    norm_num
  have cN : Continuous fun q => -(2 * W ω z' z (P q)) :=
    (continuous_const.mul ((W_smooth h.1 z' z).continuous.comp P_cont)).neg
  have hp : 0 < ∫ q, -(2 * W ω z' z (P q)) ∂m4 := by
    rw [integral_pos_iff_support_of_nonneg (fun q => (hN (P q)).le) (good_int g4 cN)]
    have : Function.support (fun q => -(2 * W ω z' z (P q))) = Set.univ := by
      ext q; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hN (P q)).ne'
    rw [this, measure_univ]; exact one_pos
  rw [integral_neg, key, neg_zero] at hp
  exact lt_irrefl _ hp

/-! ### The symplectic form -/

noncomputable def sig : E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (v 0 0 * v 1 1 - v 0 1 * v 1 0).re + (starRingEnd ℂ (v 0 2) * v 1 2).im
  map_update_add' := by
    intro inst v i x y
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro inst v i c x
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    have : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [this]
    simp; ring
  cont := by fun_prop

theorem sig_apply (v : Fin 2 → E) :
    sig v = (v 0 0 * v 1 1 - v 0 1 * v 1 0).re + (starRingEnd ℂ (v 0 2) * v 1 2).im := rfl

theorem sig_closed : ClosedForm fun _ => sig := by
  refine ⟨contDiff_const, ?_, fun g p => ?_⟩
  · funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, act_deriv_real, sig_apply, sig_apply]
    simp only [Function.comp, ContinuousLinearMap.coe_restrictScalars', lin_apply]
    congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem sig_nondeg (v : E) (h : ∀ w, sig ![v, w] = 0) : v = 0 := by
  have h0 := h ![0, starRingEnd ℂ (v 0), 0]
  have h1 := h ![starRingEnd ℂ (v 1), 0, 0]
  have h2 := h ![0, 0, Complex.I * v 2]
  simp only [sig_apply] at h0 h1 h2
  have q : ∀ a : ℂ, a.re * a.re + a.im * a.im = 0 → a = 0 := fun a ha =>
    Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; exact ha)
  funext i
  fin_cases i
  · refine q _ ?_; simp at h0; simp; linarith
  · refine q _ ?_; simp at h1; simp; linarith
  · refine q _ ?_; simp at h2; simp; linarith

/-! ### The quotient -/

theorem tre (x : GaussianInt) : (GaussianInt.toComplex x).re = x.re := GaussianInt.re_toComplex x.re x.im
theorem tim (x : GaussianInt) : (GaussianInt.toComplex x).im = x.im := GaussianInt.im_toComplex x.re x.im

theorem fin_ball (R : ℝ) : {x : GaussianInt | ‖GaussianInt.toComplex x‖ ≤ R}.Finite := by
  refine Set.Finite.subset (((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).image
    fun a : ℤ × ℤ => (⟨a.1, a.2⟩ : GaussianInt)) ?_
  intro x hx
  have hx' : ‖GaussianInt.toComplex x‖ ≤ R := hx
  have h1 := (Complex.abs_re_le_norm _).trans hx'
  have h2 := (Complex.abs_im_le_norm _).trans hx'
  rw [tre] at h1
  rw [tim] at h2
  have c : ∀ k : ℤ, |(k : ℝ)| ≤ R → k ∈ Set.Icc (-⌈R⌉) ⌈R⌉ := fun k hk => by
    have h3 : |k| ≤ ⌈R⌉ := by exact_mod_cast hk.trans (Int.le_ceil R)
    exact abs_le.1 h3
  exact ⟨(x.re, x.im), ⟨c _ h1, c _ h2⟩, rfl⟩

theorem round_c (w : ℂ) : ∃ a : GaussianInt, ‖w + a.toComplex‖ ≤ 1 := by
  refine ⟨⟨-round w.re, -round w.im⟩, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [Complex.add_re, Complex.add_im, tre, tim]
  have h1 := abs_sub_round w.re
  have h2 := abs_sub_round w.im
  push_cast
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]; linarith

end OMA.P135113

open OMA.P135113 in
theorem OMA.solution : type_of% @OMA.S_mo_135113.main := by
  refine ⟨⟨fun p => ?_, fun g h => ⟨(g.1 + h.1, g.2.1 + h.2.1 + star g.1 * h.1, g.2.2 + h.2.2), fun p => ?_⟩,
    fun g => ⟨(-g.1, -g.2.1 + star g.1 * g.1, -g.2.2), fun p => ?_⟩⟩, fun g p h => ?_, fun K hK => ?_,
    ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun p => ?_⟩, fun g => ⟨fun p => (act_deriv g p).differentiableAt,
    fun p => ?_⟩, ⟨fun _ => sig, sig_closed, fun _ => sig_nondeg⟩, fun ⟨ω, h, hpos⟩ => no_taming ω h hpos⟩
  · funext i; fin_cases i <;> simp [act]
  · funext i; fin_cases i <;> simp [act, GaussianInt.toComplex_star] <;> ring
  · funext i; fin_cases i <;> simp [act, GaussianInt.toComplex_star]; ring
  · have h0 : p 0 + g.1.toComplex = p 0 := congrFun h 0
    have h1 : p 1 + starRingEnd ℂ g.1.toComplex * p 0 + g.2.1.toComplex = p 1 := congrFun h 1
    have h2 : p 2 + g.2.2.toComplex = p 2 := congrFun h 2
    have a0 : g.1.toComplex = 0 := add_eq_left.1 h0
    rw [a0, map_zero, zero_mul, add_zero] at h1
    have a1 := add_eq_left.1 h1
    have a2 := add_eq_left.1 h2
    exact Prod.ext (GaussianInt.toComplex_eq_zero.1 a0) (Prod.ext (GaussianInt.toComplex_eq_zero.1 a1)
      (GaussianInt.toComplex_eq_zero.1 a2))
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine Set.Finite.subset ((fin_ball (2 * R)).prod ((fin_ball (2 * R + 2 * R * R)).prod (fin_ball (2 * R)))) ?_
    rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have b : ∀ i, ‖p i‖ ≤ R := fun i => (norm_le_pi_norm p i).trans (hR p hp)
    have b' : ∀ i, ‖act g p i‖ ≤ R := fun i => (norm_le_pi_norm _ i).trans (hR _ hq)
    have t0 : ‖g.1.toComplex‖ ≤ 2 * R := by
      have e : g.1.toComplex = act g p 0 - p 0 := by simp [act]
      rw [e]; exact (norm_sub_le _ _).trans (by linarith [b 0, b' 0])
    refine ⟨t0, ?_, ?_⟩
    · have e : g.2.1.toComplex = act g p 1 - p 1 - starRingEnd ℂ g.1.toComplex * p 0 := by simp [act]; ring
      change ‖g.2.1.toComplex‖ ≤ _
      rw [e]
      have h3 : ‖starRingEnd ℂ g.1.toComplex * p 0‖ ≤ 2 * R * R := by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul t0 (b 0) (norm_nonneg _) ((norm_nonneg _).trans t0)
      exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (act g p 1) (p 1), b 1, b' 1])
    · have e : g.2.2.toComplex = act g p 2 - p 2 := by simp [act]
      change ‖g.2.2.toComplex‖ ≤ _
      rw [e]; exact (norm_sub_le _ _).trans (by linarith [b 2, b' 2])
  · obtain ⟨a, ha⟩ := round_c (p 0)
    obtain ⟨b, hb⟩ := round_c (p 1 + starRingEnd ℂ a.toComplex * p 0)
    obtain ⟨c, hc⟩ := round_c (p 2)
    refine ⟨(a, b, c), ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · rw [(act_deriv g p).fderiv]
    change LinearMap.det (lin g : E →ₗ[ℂ] E) = 1
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
    simp [LinearMap.toMatrix'_apply, lin_apply]
