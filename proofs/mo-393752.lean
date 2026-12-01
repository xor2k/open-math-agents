import OMAStatements.S_mo_393752

/-!
Separates the Baire-measurable sigma-algebra of the strong operator topology from that of
the operator norm topology on an infinite-dimensional separable complex Hilbert space:
norm-closed balls are SOT-closed with empty SOT-interior so every subset is SOT-meagre
and hence SOT-Baire-measurable, while pulling back a Vitali subset of ℝ via a real
functional produces a set without the Baire property for the operator norm topology.
-/

namespace MO393752Proof

open scoped InnerProductSpace Topology
open Set Filter

lemma B_isClosed_strong (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :
    @IsClosed (H →L[ℂ] H) (OMA.S_mo_393752.strong H) {A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)} := by
  let ev : (H →L[ℂ] H) → (H → H) := fun A v => A v
  have hEq : {A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)} =
      ⋂ v : H, ev ⁻¹' {g : H → H | ‖g v‖ ≤ (n : ℝ) * ‖v‖} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, ev]
    constructor
    · intro hA v
      exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    · intro h
      exact ContinuousLinearMap.opNorm_le_bound A (Nat.cast_nonneg n) h
  rw [hEq]
  let _inst : TopologicalSpace (H →L[ℂ] H) := OMA.S_mo_393752.strong H
  refine isClosed_iInter fun v => ?_
  have hcls : IsClosed {g : H → H | ‖g v‖ ≤ (n : ℝ) * ‖v‖} :=
    isClosed_le (continuous_apply v).norm continuous_const
  change @IsClosed (H →L[ℂ] H) (TopologicalSpace.induced ev inferInstance) _
  exact isClosed_induced_iff.mpr ⟨_, hcls, rfl⟩

lemma B_compl_dense_strong (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) (n : ℕ) :
    @Dense (H →L[ℂ] H) (OMA.S_mo_393752.strong H) ({A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)}ᶜ) := by
  let _inst : TopologicalSpace (H →L[ℂ] H) := OMA.S_mo_393752.strong H
  rw [dense_iff_inter_open]
  intro U hU ⟨A, hAU⟩
  change @IsOpen (H →L[ℂ] H) (TopologicalSpace.induced (fun A : H →L[ℂ] H => fun v : H => A v) inferInstance) U at hU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨W, hW, rfl⟩
  change (fun v : H => A v) ∈ W at hAU
  rw [isOpen_pi_iff] at hW
  rcases hW (fun v => A v) hAU with ⟨F, t, hFt, hsub⟩
  let K : Submodule ℂ H := Submodule.span ℂ (F : Set H)
  have _instFin : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have _instComp : CompleteSpace K := FiniteDimensional.complete ℂ K
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hfinH : FiniteDimensional ℂ H :=
      LinearEquiv.finiteDimensional (LinearEquiv.ofTop K htop)
    exact hinf hfinH
  obtain ⟨x, hx⟩ : ∃ x : H, x ∉ K := by
    by_contra h
    push Not at h
    exact hK_ne_top (eq_top_iff.mpr fun y _ => h y)
  let w : H := x - K.starProjection x
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hxEq : x = K.starProjection x := sub_eq_zero.mp hw0
    exact hx (hxEq ▸ K.starProjection_apply_mem x)
  have hw_orth : ∀ v ∈ K, ⟪w, v⟫_ℂ = 0 := fun v hv => K.starProjection_inner_eq_zero x v hv
  let u : H := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  have hu_orth : ∀ v ∈ K, ⟪u, v⟫_ℂ = 0 := by
    intro v hv
    rw [show u = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, inner_smul_left, hw_orth v hv, mul_zero]
  let c : ℝ := (n : ℝ) + 1 + ‖A‖
  let R : H →L[ℂ] H := (c : ℂ) • (InnerProductSpace.toDualMap ℂ H u).smulRight u
  have hR_def : ∀ z : H, R z = (c : ℂ) • (⟪u, z⟫_ℂ • u) := fun z => rfl
  let T : H →L[ℂ] H := A + R
  refine ⟨T, ?_, ?_⟩
  · apply hsub
    intro v hv
    have hvK : v ∈ K := Submodule.subset_span hv
    have huv : ⟪u, v⟫_ℂ = 0 := hu_orth v hvK
    have hRv : R v = 0 := by simp [hR_def, huv]
    have hTv : T v = A v := by simp [T, hRv]
    change T v ∈ t v
    rw [hTv]
    exact (hFt v hv).2
  · simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    have huu : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have hRu : R u = (c : ℂ) • u := by rw [hR_def, huu, one_smul]
    have hRu_norm : ‖R u‖ = c := by
      rw [hRu, norm_smul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      dsimp [c]
      positivity
    have hR_eq : R u = T u - A u := by simp [T]
    have hle1 : c ≤ ‖T u‖ + ‖A u‖ := by
      calc
        c = ‖R u‖ := hRu_norm.symm
        _ = ‖T u - A u‖ := by rw [hR_eq]
        _ ≤ ‖T u‖ + ‖A u‖ := norm_sub_le _ _
    have hle2 : ‖T u‖ + ‖A u‖ ≤ ‖T‖ + ‖A‖ := by
      have h1 : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      have h2 : ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
      rw [hu_norm, mul_one] at h1 h2
      linarith
    dsimp [c] at hle1
    linarith

lemma strong_baireMeasurable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) (s : Set (H →L[ℂ] H)) :
    @BaireMeasurableSet (H →L[ℂ] H) (OMA.S_mo_393752.strong H) s := by
  let _inst : TopologicalSpace (H →L[ℂ] H) := OMA.S_mo_393752.strong H
  have hres : ∀ n : ℕ, ({A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)}ᶜ) ∈ residual (H →L[ℂ] H) := by
    intro n
    exact residual_of_dense_open (B_isClosed_strong H n).isOpen_compl
      (B_compl_dense_strong H hinf n)
  have hinter : (⋂ n : ℕ, ({A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)}ᶜ)) ∈ residual (H →L[ℂ] H) :=
    countable_iInter_mem.mpr hres
  have hempty : (⋂ n : ℕ, ({A : H →L[ℂ] H | ‖A‖ ≤ (n : ℝ)}ᶜ)) = ∅ := by
    ext A
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, not_le, mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact ⟨⌈‖A‖⌉₊, Nat.le_ceil ‖A‖⟩
  rw [hempty] at hinter
  have hmeagre : IsMeagre s := mem_of_superset hinter (empty_subset sᶜ)
  exact hmeagre.baireMeasurableSet

def ratSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = (q : ℝ)
  iseqv :=
    ⟨fun _ => ⟨0, by simp⟩,
     fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩,
     fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₁ + q₂, by push_cast; linarith⟩⟩

noncomputable def vitaliSet : Set ℝ :=
  Set.range (Quotient.out : Quotient ratSetoid → ℝ)

lemma vitali_cover (x : ℝ) : ∃ q : ℚ, x - (q : ℝ) ∈ vitaliSet := by
  let y : ℝ := Quotient.out (⟦x⟧ : Quotient ratSetoid)
  have hrel : ratSetoid.r x y := Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient ratSetoid)).symm
  rcases hrel with ⟨q, hq⟩
  refine ⟨q, ⟨⟦x⟧, ?_⟩⟩
  change y = x - (q : ℝ)
  linarith

lemma vitali_disjoint {x : ℝ} {q₁ q₂ : ℚ}
    (h₁ : x - (q₁ : ℝ) ∈ vitaliSet) (h₂ : x - (q₂ : ℝ) ∈ vitaliSet) : q₁ = q₂ := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  have hrel : ratSetoid.r (Quotient.out a) (Quotient.out b) := by
    refine ⟨q₂ - q₁, ?_⟩
    rw [ha, hb]
    push_cast
    ring
  have hab : a = b := by
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound hrel
  have hout : Quotient.out a = Quotient.out b := congrArg Quotient.out hab
  rw [ha, hb] at hout
  have hcast : (q₁ : ℝ) = (q₂ : ℝ) := by linarith
  exact Rat.cast_injective hcast

lemma exists_not_baireMeasurable_norm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ S : Set (H →L[ℂ] H), ¬ BaireMeasurableSet S := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : H, e₀ ≠ 0 := by
    by_contra h
    push Not at h
    have _instSub : Subsingleton H := ⟨fun x y => by rw [h x, h y]⟩
    exact hinf inferInstance
  let e : H := ((‖e₀‖⁻¹ : ℝ) : ℂ) • e₀
  have he_norm : ‖e‖ = 1 := by
    have hn : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he_norm]
    simp
  let I : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  let φ : (H →L[ℂ] H) → ℝ := fun A => (⟪e, A e⟫_ℂ).re
  let S : Set (H →L[ℂ] H) := φ ⁻¹' vitaliSet
  let τ : ℚ → (H →L[ℂ] H) ≃ₜ (H →L[ℂ] H) := fun q => Homeomorph.addRight ((-(q : ℂ)) • I)
  have hφ_shift : ∀ (q : ℚ) (A : H →L[ℂ] H), φ (τ q A) = φ A - (q : ℝ) := by
    intro q A
    dsimp [φ, τ, I]
    simp only [FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.add_apply, Pi.smul_apply, id_eq, inner_add_right,
      inner_smul_right, hee, mul_one, Complex.add_re, Complex.neg_re, Complex.ratCast_re]
    ring
  have hcover : (⋃ q : ℚ, (τ q) ⁻¹' S) = univ := by
    ext A
    simp only [mem_iUnion, mem_preimage, S, hφ_shift, mem_univ, iff_true]
    exact vitali_cover (φ A)
  have hdisj : ∀ q : ℚ, q ≠ 0 → S ∩ (τ q) ⁻¹' S = ∅ := by
    intro q hq0
    ext A
    simp only [mem_inter_iff, mem_preimage, S, hφ_shift, mem_empty_iff_false, iff_false, not_and]
    intro h0 hq
    have h0' : φ A - ((0 : ℚ) : ℝ) ∈ vitaliSet := by simpa using h0
    exact hq0 (vitali_disjoint h0' hq).symm
  refine ⟨S, fun hS => ?_⟩
  rcases hS.residualEq_isOpen with ⟨U, hU, hSU⟩
  by_cases hUemp : U = ∅
  · rw [hUemp] at hSU
    have hmeagreS : IsMeagre S := by
      change ∀ᶠ A in residual (H →L[ℂ] H), A ∈ Sᶜ
      filter_upwards [Filter.eventuallyEq_set.mp hSU] with A hA
      simpa using hA
    have hmeagre_shift : ∀ q : ℚ, IsMeagre ((τ q) ⁻¹' S) := fun q =>
      hmeagreS.preimage_of_isOpenMap (τ q).continuous (τ q).isOpenMap
    have hmeagre_union : IsMeagre (⋃ q : ℚ, (τ q) ⁻¹' S) := by
      rw [IsMeagre, Set.compl_iUnion]
      exact countable_iInter_mem.mpr fun q => hmeagre_shift q
    rw [hcover] at hmeagre_union
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre_union
  · obtain ⟨A₀, hA₀⟩ := Set.nonempty_iff_ne_empty.mpr hUemp
    rcases Metric.isOpen_iff.mp hU A₀ hA₀ with ⟨δ, hδ, hball⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    let q : ℚ := 1 / ((m : ℚ) + 1)
    have hq_pos : 0 < (q : ℝ) := by
      dsimp [q]
      push_cast
      positivity
    have hq_ne : q ≠ 0 := by
      intro hq0
      have : (q : ℝ) = 0 := by exact_mod_cast hq0
      linarith
    have hq_lt : (q : ℝ) < δ := by
      simpa [q] using hm
    let W : Set (H →L[ℂ] H) := U ∩ (τ q) ⁻¹' U
    have hWopen : IsOpen W := hU.inter (hU.preimage (τ q).continuous)
    have hWne : W.Nonempty := by
      let A₁ : H →L[ℂ] H := A₀ + (q : ℂ) • I
      refine ⟨A₁, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : A₁ - A₀ = (q : ℂ) • I := by
          dsimp [A₁]
          abel
        rw [hdiff, norm_smul]
        have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by
          rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
        rw [hqnorm]
        have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        nlinarith
      · change A₁ + (-(q : ℂ)) • I ∈ U
        have hzero : A₁ + (-(q : ℂ)) • I = A₀ := by
          dsimp [A₁]
          rw [neg_smul]
          abel
        rw [hzero]
        exact hA₀
    have hSU_shift : (τ q) ⁻¹' S =ᵇ (τ q) ⁻¹' U :=
      hSU.filter_mono (tendsto_residual_of_isOpenMap (τ q).continuous (τ q).isOpenMap)
    have hW_eq : (S ∩ (τ q) ⁻¹' S : Set (H →L[ℂ] H)) =ᵇ W := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [Filter.eventuallyEq_set.mp hSU,
        Filter.eventuallyEq_set.mp hSU_shift] with A h1 h2
      exact and_congr h1 h2
    rw [hdisj q hq_ne] at hW_eq
    have hWmeagre : IsMeagre W := by
      change ∀ᶠ A in residual (H →L[ℂ] H), A ∈ Wᶜ
      filter_upwards [Filter.eventuallyEq_set.mp hW_eq] with A hA
      exact fun hAW => hA.mpr hAW
    exact not_isMeagre_of_isOpen hWopen hWne hWmeagre

end MO393752Proof

theorem OMA.solution : type_of% @OMA.S_mo_393752.main := by
  intro H _ _ _ _ hinf heq
  obtain ⟨S, hnotBM⟩ := MO393752Proof.exists_not_baireMeasurable_norm H hinf
  have hS_strong : S ∈ {s | @BaireMeasurableSet (H →L[ℂ] H) (OMA.S_mo_393752.strong H) s} :=
    MO393752Proof.strong_baireMeasurable H hinf S
  rw [heq] at hS_strong
  exact hnotBM hS_strong
