import OMAStatements.S_mo_169119

open scoped ComplexConjugate ComplexInnerProductSpace NNReal

namespace Mo169119Proof

open LinearPMap OMA.S_mo_169119

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem conj_eq_neg {c : ℂ} (hc : c.re = 0) : conj c = -c := by
  apply Complex.ext <;> simp [hc]

private theorem formalAdjoint_self {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.IsFormalAdjoint A := by
  simpa only [isSelfAdjoint_def.mp hA] using adjoint_isFormalAdjoint hA.dense_domain

private def shift (A : H →ₗ.[ℂ] H) (c : ℂ) : A.domain →ₗ[ℂ] H :=
  A.toFun + c • A.domain.subtype

omit [CompleteSpace H] in
private theorem shift_apply (A : H →ₗ.[ℂ] H) (c : ℂ) (x : A.domain) :
    shift A c x = A x + c • (x : H) := rfl

omit [CompleteSpace H] in
private theorem shift_bounds {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {c : ℂ} (hc : c.re = 0) (x : A.domain) :
    ‖A x‖ ≤ ‖shift A c x‖ ∧ ‖c‖ * ‖(x : H)‖ ≤ ‖shift A c x‖ := by
  have him : (⟪A x, (x : H)⟫).im = 0 := by
    have hconj := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (A x) (x : H))
    rw [Complex.conj_im, ← hA x x] at hconj
    linarith
  have hcross : RCLike.re ⟪A x, c • (x : H)⟫ = 0 := by
    simp [RCLike.re_to_complex, hc, him]
  have hsq : ‖shift A c x‖ ^ 2 = ‖A x‖ ^ 2 + (‖c‖ * ‖(x : H)‖) ^ 2 := by
    rw [shift_apply, norm_add_sq (𝕜 := ℂ), hcross, mul_zero, add_zero, norm_smul]
  constructor
  · exact le_of_sq_le_sq (hsq ▸ le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  · exact le_of_sq_le_sq (hsq ▸ le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

-- The imaginary shift is bounded below on the closed graph, so its range is closed.
private theorem shift_closed_range {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℂ} (hc : c.re = 0) (hc₀ : c ≠ 0) :
    IsClosed (Set.range (shift A c)) := by
  let F : A.graph →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H + c • ContinuousLinearMap.fst ℂ H H).comp
      A.graph.subtypeL
  have hF (p : A.graph) : F p = (p : H × H).2 + c • (p : H × H).1 := rfl
  have hrange : Set.range F = Set.range (shift A c) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨x, hx, hAx⟩ := A.mem_graph_iff.mp p.property
      exact ⟨x, by rw [shift_apply, hF, hx, hAx]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨(x, A x), A.mem_graph x⟩, rfl⟩
  let : IsClosed (A.graph : Set (H × H)) := hA.isClosed
  let K : ℝ≥0 := ⟨max ‖c‖⁻¹ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hbound (p : A.graph) : ‖p‖ ≤ (K : ℝ) * ‖F p‖ := by
    obtain ⟨x, hx, hAx⟩ := A.mem_graph_iff.mp p.property
    have hp : F p = shift A c x := by rw [shift_apply, hF, hx, hAx]
    have hxF := shift_bounds (formalAdjoint_self hA) hc x
    change max ‖(p : H × H).1‖ ‖(p : H × H).2‖ ≤ max ‖c‖⁻¹ 1 * ‖F p‖
    rw [← hx, ← hAx, hp, max_le_iff]
    constructor
    · calc
        ‖(x : H)‖ ≤ ‖c‖⁻¹ * ‖shift A c x‖ :=
          (le_inv_mul_iff₀ (norm_pos_iff.mpr hc₀)).mpr hxF.2
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · calc
        ‖A x‖ ≤ ‖shift A c x‖ := hxF.1
        _ = 1 * ‖shift A c x‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hanti : AntilipschitzWith K F := AntilipschitzWith.of_le_mul_dist fun p q => by
    simpa only [dist_eq_norm, _root_.map_sub] using hbound (p - q)
  rw [← hrange]
  exact hanti.isClosed_range F.uniformContinuous

private theorem shift_bijective {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℂ} (hc : c.re = 0) (hc₀ : c ≠ 0) : Function.Bijective (shift A c) := by
  have hs := formalAdjoint_self hA
  have hz (d : ℂ) (hd : d.re = 0) (hd₀ : d ≠ 0)
      (x : A.domain) (hx : shift A d x = 0) : (x : H) = 0 := by
    have h := (shift_bounds hs hd x).2
    rw [hx, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h (norm_pos_iff.mpr hd₀)) (norm_nonneg _))
  constructor
  · apply LinearMap.ker_eq_bot.mp
    exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      Subtype.ext (hz c hc hc₀ x (LinearMap.mem_ker.mp hx))
  · let R := LinearMap.range (shift A c)
    let : IsClosed (R : Set H) := shift_closed_range hA hc hc₀
    apply LinearMap.range_eq_top.mp
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    have hinner (x : A.domain) : ⟪y, shift A c x⟫ = 0 := by
      rw [← inner_conj_symm]
      rw [(Submodule.mem_orthogonal R y).mp hy _ (LinearMap.mem_range_self _ x), _root_.map_zero]
    have hrep (x : A.domain) : ⟪c • y, (x : H)⟫ = ⟪y, A x⟫ := by
      have hh := hinner x
      rw [shift_apply, inner_add_right, inner_smul_right] at hh
      rw [inner_smul_left, conj_eq_neg hc, neg_mul]
      exact (eq_neg_of_add_eq_zero_left hh).symm
    have hy' : y ∈ A.adjoint.domain := mem_adjoint_domain_of_exists y ⟨c • y, hrep⟩
    have hyA : y ∈ A.domain := by simpa only [isSelfAdjoint_def.mp hA] using hy'
    have hAy : A ⟨y, hyA⟩ = c • y := by
      have he (h : y ∈ A.adjoint.domain) : A.adjoint ⟨y, h⟩ = c • y :=
        adjoint_apply_eq hA.dense_domain ⟨y, h⟩ hrep
      rw [isSelfAdjoint_def.mp hA] at he
      exact he hyA
    exact hz (-c) (by simp [hc]) (neg_ne_zero.mpr hc₀) ⟨y, hyA⟩
      (by rw [shift_apply, hAy, neg_smul, add_neg_cancel])

-- Factoring through the imaginary shift gives a bounded perturbation of the identity.
private theorem perturbed_shift_surjective {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    {c d : ℂ} (hc : c.re = 0) (hc₀ : c ≠ 0) (hd : ‖d‖ = 1)
    (hk : a + b / ‖c‖ < 1) (y : H) :
    ∃ x : A.domain, A x + d • B ⟨x.1, hdom x.2⟩ + c • (x : H) = y := by
  let e : A.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective (shift A c) (shift_bijective hA hc hc₀)
  have he (v : H) : shift A c (e.symm v) = v := e.apply_symm_apply v
  let B' := B.toFun.comp (Submodule.inclusion hdom)
  let M : H →ₗ[ℂ] H := (-(d • B')).comp e.symm.toLinearMap
  have hM_apply (v : H) : M v = -(d • B' (e.symm v)) := rfl
  have hM (v : H) : ‖M v‖ ≤ (a + b / ‖c‖) * ‖v‖ := by
    let x := e.symm v
    have h := shift_bounds (formalAdjoint_self hA) hc x
    have hxv : shift A c x = v := he v
    have hB : ‖B' x‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := hbound x
    rw [hxv] at h
    calc
      ‖M v‖ = ‖B' x‖ := by rw [hM_apply, norm_neg, norm_smul, hd, one_mul]
      _ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := hB
      _ = a * ‖A x‖ + (b / ‖c‖) * (‖c‖ * ‖(x : H)‖) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc₀)]
      _ ≤ a * ‖v‖ + (b / ‖c‖) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h.1 ha)
          (mul_le_mul_of_nonneg_left h.2 (div_nonneg hb (norm_nonneg _)))
      _ = _ := (add_mul _ _ _).symm
  let P := M.mkContinuous (a + b / ‖c‖) hM
  have hP : ‖P‖ < 1 :=
    (P.opNorm_le_bound (by positivity) hM).trans_lt hk
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hP
  let v : H := (↑u⁻¹ : H →L[ℂ] H) y
  have hv : (1 - P) v = y := by
    rw [← hu]
    simpa only [mul_apply_eq_comp, one_apply_eq_self, v] using
      congrArg (fun f : H →L[ℂ] H => f y) u.mul_inv
  refine ⟨e.symm v, ?_⟩
  have hsum : shift A c (e.symm v) + d • B' (e.symm v) = y := by
    change v - M v = y at hv
    rw [he]
    rwa [hM_apply, sub_neg_eq_add] at hv
  change A (e.symm v) + d • B' (e.symm v) + c • ((e.symm v : A.domain) : H) = y
  simpa only [shift_apply, add_right_comm] using hsum

-- Surjectivity of the two conjugate shifts forces the formal adjoint to be maximal.
private theorem adjoint_eq_of_surjective_shifts {T S : H →ₗ.[ℂ] H}
    (hT : Dense (T.domain : Set H)) (h : T.IsFormalAdjoint S) (c : ℂ)
    (hTc : Function.Surjective (shift T c))
    (hSc : Function.Surjective (shift S (conj c))) : T.adjoint = S := by
  have pairing {Q : H →ₗ.[ℂ] H} (hQ : T.IsFormalAdjoint Q) (w : T.domain) (z : Q.domain) :
      ⟪shift T c w, (z : H)⟫ = ⟪(w : H), shift Q (conj c) z⟫ := by
    simp only [shift_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hQ w z]
  have hle := h.le_adjoint hT
  refine le_antisymm ?_ hle
  refine ⟨?_, fun _ _ he => (hle.2 he.symm).symm⟩
  intro x hx
  let z : T.adjoint.domain := ⟨x, hx⟩
  obtain ⟨y, hy⟩ := hSc (shift T.adjoint (conj c) z)
  have he : (y : H) = x := by
    apply ext_inner_left (𝕜 := ℂ)
    intro v
    obtain ⟨w, rfl⟩ := hTc v
    rw [pairing h w y, hy, ← pairing (adjoint_isFormalAdjoint hT).symm w z]
  exact he ▸ y.property

private theorem solution {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : B.IsFormalAdjoint B) (hrel : HasRelBoundLtOne A B) :
    (A + Complex.I • B).adjoint = A - Complex.I • B := by
  obtain ⟨hdom, a, b, ha, ha₁, hb, hbound⟩ := hrel
  let B' := B.toFun.comp (Submodule.inclusion hdom)
  let T : H →ₗ.[ℂ] H := ⟨A.domain, A.toFun + Complex.I • B'⟩
  let S : H →ₗ.[ℂ] H := ⟨A.domain, A.toFun + (-Complex.I) • B'⟩
  have hT : T = A + Complex.I • B := by
    apply LinearPMap.ext ((inf_eq_left.mpr hdom).symm)
    intros
    rfl
  have hS : S = A - Complex.I • B := by
    apply LinearPMap.ext ((inf_eq_left.mpr hdom).symm)
    intro x h₁ h₂
    change A ⟨x, h₁⟩ + (-Complex.I) • B ⟨x, hdom h₁⟩ =
      A ⟨x, h₁⟩ - Complex.I • B ⟨x, hdom h₁⟩
    rw [neg_smul, sub_eq_add_neg]
  rw [← hT, ← hS]
  have hTS : T.IsFormalAdjoint S := by
    intro x y
    change ⟪A x + Complex.I • B' x, (y : H)⟫ = ⟪(x : H), A y + (-Complex.I) • B' y⟫
    have hB' : ⟪B' x, (y : H)⟫ = ⟪(x : H), B' y⟫ :=
      hB (Submodule.inclusion hdom x) (Submodule.inclusion hdom y)
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      formalAdjoint_self hA x y, hB', Complex.conj_I]
  let t : ℝ := (b + 1) / (1 - a)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have hbt : a + b / t < 1 := by
    have hmul : t * (1 - a) = b + 1 := div_mul_cancel₀ _ (by linarith)
    have hlt : b / t < 1 - a := (div_lt_iff₀ ht).mpr (by rw [mul_comm, hmul]; linarith)
    linarith
  let c : ℂ := (t : ℂ) * Complex.I
  have hc : c.re = 0 := by simp [c, Complex.mul_re]
  have hnorm : ‖c‖ = t := by simp [c, Complex.norm_real, abs_of_pos ht]
  have hc₀ : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact ht.ne')
  have hk : a + b / ‖c‖ < 1 := by simpa only [hnorm] using hbt
  have hk' : a + b / ‖-c‖ < 1 := by simpa only [norm_neg] using hk
  apply adjoint_eq_of_surjective_shifts (T := T) hA.dense_domain hTS c
  · intro y
    exact perturbed_shift_surjective hA hdom ha hb hbound hc hc₀ Complex.norm_I hk y
  · rw [conj_eq_neg hc]
    intro y
    exact perturbed_shift_surjective hA hdom ha hb hbound (by simp [hc])
      (neg_ne_zero.mpr hc₀) (by simp) hk' y

end Mo169119Proof

theorem OMA.solution : type_of% @OMA.S_mo_169119.main := by
  intro H _ _ _ A B hA hB hrel
  exact Mo169119Proof.solution hA hB hrel
