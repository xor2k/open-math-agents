import OMAStatements.S_mo_417762

open scoped Manifold ContDiff

namespace OMA.Helper

open Real

noncomputable section

lemma exists_phi : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ (2*π) = 0 ∧ ∃ w, φ w = 1 := by
  set P : Submodule ℚ ℝ := Submodule.span ℚ {2*π}
  have hPc : (P : Set ℝ).Countable := by
    apply (Set.countable_range (fun q : ℚ => q • (2*π))).mono
    intro x hx
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨q, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v ∉ P := by
    by_contra h
    push Not at h
    exact Set.not_countable_univ (hPc.mono (fun x _ => h x))
  have hne : P.mkQ v ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hv
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℚ (ℝ ⧸ P), ψ (P.mkQ v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  refine ⟨ψ ∘ₗ P.mkQ, ?_, (ψ (P.mkQ v))⁻¹ • v, ?_⟩
  · simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span rfl)]
  · rw [map_smul]; simpa using inv_mul_cancel₀ hψ

variable (φ : ℝ →ₗ[ℚ] ℚ)

def A : Subgroup Circle where
  carrier := {z | ∃ b, φ b = 0 ∧ Circle.exp b = z}
  one_mem' := ⟨0, by simp, Circle.exp_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by simp [ha, hb], Circle.exp_add a b⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simp [ha], ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← Circle.exp_add]; simp

lemma arg_mem (h2 : φ (2*π) = 0) {z : Circle} (hz : z ∈ A φ) : φ (Complex.arg z) = 0 := by
  obtain ⟨b, hb, rfl⟩ := hz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp b))
  rw [hm, map_add, hb, show ((m:ℝ) * (2*π)) = m • (2*π) by rw [zsmul_eq_mul], map_zsmul, h2]
  simp

lemma no_interval (w : ℝ) (hw : φ w = 1) {r : ℝ} (hr : 0 < r)
    (h : Set.Icc 0 r ⊆ {t | φ t = 0}) : False := by
  set k := ⌊w / r⌋
  have h1 : w - k * r ∈ Set.Icc 0 r := by
    constructor
    · have := Int.floor_le (w / r); rw [le_div_iff₀ hr] at this; linarith
    · have := Int.lt_floor_add_one (w / r); rw [div_lt_iff₀ hr] at this; linarith
  have h2 : φ (w - k * r) = 0 := h h1
  have h3 : φ r = 0 := h ⟨hr.le, le_rfl⟩
  have : φ w = φ (w - k*r) + k • φ r := by
    rw [← map_zsmul, ← map_add, zsmul_eq_mul]; ring_nf
  rw [hw, h2, h3] at this; simp at this

lemma hom_trivial (h2 : φ (2*π) = 0) (w : ℝ) (hw : φ w = 1) (c : ℝ → Circle)
    (hc : Continuous c) (hadd : ∀ s t, c (s+t) = c s * c t) (hA : ∀ t, c t ∈ A φ) :
    ∀ t, c t = 1 := by
  have h0 : c 0 = 1 := by
    have := hadd 0 0; rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  set U : Set Circle := {z | 0 < (z : ℂ).re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have h0U : c 0 ∈ U := by simp [U, h0]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0U
  have small : ∀ s, 0 ≤ s → s < δ → c s = 1 := by
    intro s hs0 hsδ
    have hin : ∀ t ∈ Set.Icc 0 s, c t ∈ U := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    set f : ℝ → ℝ := fun t => Complex.arg (c t : ℂ)
    have hf : ContinuousOn f (Set.Icc 0 s) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply (Complex.continuousAt_arg _).comp (continuous_subtype_val.comp hc).continuousAt
      exact Or.inl (hin t ht)
    have hfB : ∀ t ∈ Set.Icc 0 s, φ (f t) = 0 := fun t _ => arg_mem φ h2 (hA t)
    have hf0 : f 0 = 0 := by simp [f, h0]
    have hfs : f s = 0 := by
      rcases lt_trichotomy (f s) 0 with hlt | heq | hgt
      · exfalso
        apply no_interval φ w hw (neg_pos.mpr hlt)
        intro x hx
        have : -x ∈ f '' Set.Icc 0 s :=
          intermediate_value_Icc' hs0 hf ⟨by linarith [hx.2], by rw [hf0]; linarith [hx.1]⟩
        obtain ⟨t, ht, hft⟩ := this
        have := hfB t ht
        rw [hft, map_neg] at this
        simpa using this
      · exact heq
      · exfalso
        apply no_interval φ w hw hgt
        intro x hx
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hs0 hf ⟨by rw [hf0]; exact hx.1, hx.2⟩
        have := hfB t ht
        rw [hft] at this; exact this
    rw [← Circle.exp_arg (c s)]
    show Circle.exp (f s) = 1
    rw [hfs, Circle.exp_zero]
  have pow : ∀ u, c u = 1 → ∀ N : ℕ, c (N * u) = 1 := by
    intro u hu N
    induction N with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, hu, one_mul]
  have nonneg : ∀ t, 0 ≤ t → c t = 1 := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg ht hδ.le) hN
    have := pow (t / N) (small _ (div_nonneg ht hNpos.le) (by
      rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hδ] at hN; linarith [mul_comm δ (N:ℝ)])) N
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  intro t
  rcases le_total 0 t with ht | ht
  · exact nonneg t ht
  · have h1 := hadd t (-t)
    rw [add_neg_cancel, h0, nonneg (-t) (by linarith), mul_one] at h1
    exact h1.symm

lemma B_uncountable (w : ℝ) (hw : φ w = 1) : ¬ ({t : ℝ | φ t = 0}).Countable := by
  intro hB
  apply Set.not_countable_univ (α := ℝ)
  have : (Set.univ : Set ℝ) ⊆ Set.image2 (fun b (q:ℚ) => b + q • w) {t | φ t = 0} Set.univ := by
    intro x _
    refine ⟨x - φ x • w, ?_, φ x, trivial, by simp⟩
    simp [map_sub, map_smul, hw]
  exact ((hB.image2 Set.countable_univ _).mono this)

lemma A_uncountable (w : ℝ) (hw : φ w = 1) : Uncountable (A φ) := by
  rw [← not_countable_iff]
  intro hA
  apply B_uncountable φ w hw
  have : {t : ℝ | φ t = 0} ⊆
      Set.range (fun p : A φ × ℤ => Complex.arg (p.1 : ℂ) + p.2 * (2*π)) := by
    intro b hb
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp b)).symm
    exact ⟨(⟨Circle.exp b, b, hb, rfl⟩, m), hm.symm⟩
  exact (Set.countable_range _).mono this

def G : Subgroup (Equiv.Perm Circle) := (A φ).map (MulAction.toPermHom Circle Circle)

lemma G_uncountable (w : ℝ) (hw : φ w = 1) : Uncountable (G φ) := by
  have := A_uncountable φ w hw
  refine Function.Injective.uncountable (f := fun a : A φ =>
    (⟨MulAction.toPermHom Circle Circle a, Subgroup.mem_map_of_mem _ a.2⟩ : G φ)) ?_
  intro a b hab
  have := congrArg (fun g : G φ => g.val 1) hab
  simp at this
  exact this

lemma flow_trivial (h2 : φ (2*π) = 0) (w : ℝ) (hw : φ w = 1)
    {X : OMA.S_mo_417762.Field 1 Circle} (F : OMA.S_mo_417762.FlowIn (G φ) X) :
    ∀ t, F.timeMap t = 1 := by
  have hmem : ∀ t, ∃ a ∈ A φ, ∀ x, (F.timeMap t).val x = a * x := by
    intro t
    obtain ⟨a, ha, hga⟩ := (F.timeMap t).2
    exact ⟨a, ha, fun x => by rw [← hga]; simp⟩
  set c : ℝ → Circle := fun t => (F.timeMap t).val 1
  have hcx : ∀ t x, (F.timeMap t).val x = c t * x := by
    intro t x; obtain ⟨a, _, h⟩ := hmem t; simp only [c, h, mul_one]
  have hcA : ∀ t, c t ∈ A φ := by
    intro t; obtain ⟨a, ha, h⟩ := hmem t; simp only [c, h, mul_one]; exact ha
  have hcont : Continuous c :=
    continuous_iff_continuousAt.mpr fun t => (F.integral_curve 1 t).continuousAt
  have hadd : ∀ s t, c (s+t) = c s * c t := by
    intro s t; simp only [c]; rw [F.time_add, Subgroup.coe_mul, Equiv.Perm.mul_apply, hcx s]
  have := hom_trivial φ h2 w hw c hcont hadd hcA
  intro t; ext x; rw [hcx, this]; simp

lemma field_zero (h2 : φ (2*π) = 0) (w : ℝ) (hw : φ w = 1)
    {X : OMA.S_mo_417762.Field 1 Circle} (F : OMA.S_mo_417762.FlowIn (G φ) X) : X = 0 := by
  have ht := flow_trivial φ h2 w hw F
  funext x
  have h := F.integral_curve x 0
  have hγ : (fun t => (F.timeMap t).val x) = fun _ => x := by funext t; rw [ht]; rfl
  rw [hγ] at h
  have h' := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) x (0:ℝ)
  have h4 := h.mfderiv.symm.trans h'.mfderiv
  have h3 := congrArg (fun L => L 1) h4
  have e : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (X x : EuclideanSpace ℝ (Fin 1))) 1 = X x := by simp
  calc X x = _ := e.symm
    _ = 0 := h3

end

end OMA.Helper

open OMA.S_mo_417762 in
theorem OMA.solution : type_of% @OMA.S_mo_417762.main := by
  obtain ⟨φ, h2, w, hw⟩ := OMA.Helper.exists_phi
  refine ⟨1, Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, OMA.Helper.G φ, ?_, ?_, ?_⟩
  · rintro ⟨g, a, ha, rfl⟩
    have : ((MulAction.toPermHom Circle Circle a : Equiv.Perm Circle) : Circle → Circle) =
        fun x => a * x := by funext x; simp
    simp only [this]
    exact (contMDiff_mul_left (n := ω)).of_le le_top
  · have hflow : ∀ X, X ∈ flowingFields (n := 1) (OMA.Helper.G φ) → X = 0 :=
      fun X ⟨F⟩ => OMA.Helper.field_zero φ h2 w hw F
    have : generatedLieAlgebra (n := 1) (OMA.Helper.G φ) = ⊥ := by
      apply le_bot_iff.mp
      apply sInf_le
      refine ⟨fun X hX => by simpa using hflow X hX, ?_⟩
      intro X hX Y hY
      rw [Submodule.mem_bot] at hX hY ⊢
      subst hX; subst hY
      exact VectorField.mlieBracket_zero_left
    rw [this]; infer_instance
  · have : flowSubgroup (n := 1) (OMA.Helper.G φ) = ⊥ := by
      rw [eq_bot_iff, flowSubgroup, Subgroup.closure_le]
      rintro g ⟨X, F, t, rfl⟩
      simp [OMA.Helper.flow_trivial φ h2 w hw F t]
    rw [this]
    have := OMA.Helper.G_uncountable φ w hw
    exact (QuotientGroup.quotientBot (G := OMA.Helper.G φ)).symm.injective.uncountable
