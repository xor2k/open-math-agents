import OMAStatements.S_mo_184288
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace OMA.Solution_mo_184288

private lemma finiteDimensional_map {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (K : Submodule ℂ E)
    (hK : FiniteDimensional ℂ K) : FiniteDimensional ℂ (K.map f) := by
  have : FiniteDimensional ℂ K := hK
  exact FiniteDimensional.of_surjective
    ((f.comp K.subtype).codRestrict (K.map f) (fun u => ⟨u.1, u.2, rfl⟩))
    (fun ⟨w, hw⟩ => by
      rcases hw with ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩)

private lemma part1 {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (ε : ℝ)
    (hZ : IsClosed (Z : Set (H × X)))
    (hε : ε < 1)
    (hbound : ∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) :
    ∃ P : (H × X) →L[ℂ] (H × X),
      (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧ (∀ w, ‖P w‖ ≤ ‖w‖) := by
  have h_norm : ∀ z ∈ Z, ‖z.2‖ ≤ ‖z.1‖ := by
    intro z hz
    by_contra! hlt
    have hmax : ‖z‖ = ‖z.2‖ := by
      rw [Prod.norm_def, max_eq_right hlt.le]
    have h1 : ‖z.2‖ ≤ ε * ‖z.2‖ := by simpa [hmax] using hbound z hz
    have hpos : 0 < ‖z.2‖ := lt_of_le_of_lt (norm_nonneg z.1) hlt
    nlinarith
  have h_eq_fst : ∀ z ∈ Z, ‖z‖ = ‖z.1‖ := by
    intro z hz
    rw [Prod.norm_def, max_eq_left (h_norm z hz)]
  let Y : Submodule ℂ H := Z.map (LinearMap.fst ℂ H X)
  have hY_mem : ∀ h : H, h ∈ Y ↔ ∃ x : X, (h, x) ∈ Z := by
    intro h
    simp [Y, Submodule.mem_map]
  have h_uniq : ∀ h : H, ∀ x₁ x₂ : X, (h, x₁) ∈ Z → (h, x₂) ∈ Z → x₁ = x₂ := by
    intro h x₁ x₂ hx₁ hx₂
    have hsub : ((0 : H), x₁ - x₂) ∈ Z := by
      convert Z.sub_mem hx₁ hx₂ using 1
      ext <;> simp
    have h0 := h_norm _ hsub
    simp only [norm_zero, norm_le_zero_iff] at h0
    exact sub_eq_zero.mp h0
  have hY_closed : IsClosed (Y : Set H) := by
    refine IsSeqClosed.isClosed ?_
    intro u h hu_mem hu_tend
    choose x hx using fun n => (hY_mem (u n)).mp (hu_mem n)
    have h_cauchy_u : CauchySeq u := hu_tend.cauchySeq
    have h_cauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h_cauchy_u δ hδ
      refine ⟨N, fun m hm n hn => ?_⟩
      have hsub : (u m - u n, x m - x n) ∈ Z := Z.sub_mem (hx m) (hx n)
      have hle := h_norm _ hsub
      simp only [← dist_eq_norm] at hle
      exact lt_of_le_of_lt hle (hN m hm n hn)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete h_cauchy_x
    have h_pair : Filter.Tendsto (fun n => (u n, x n)) Filter.atTop (nhds (h, x₀)) :=
      hu_tend.prodMk_nhds hx₀
    have hz₀ : (h, x₀) ∈ Z := hZ.mem_of_tendsto h_pair (Filter.Eventually.of_forall hx)
    exact (hY_mem h).mpr ⟨x₀, hz₀⟩
  haveI : CompleteSpace Y := hY_closed.completeSpace_coe
  let Φ_fun : Y → H × X := fun y => (y.1, Classical.choose ((hY_mem y.1).mp y.2))
  have hΦ_mem : ∀ y : Y, Φ_fun y ∈ Z := fun y =>
    Classical.choose_spec ((hY_mem y.1).mp y.2)
  let Φ_lin : Y →ₗ[ℂ] H × X :=
    { toFun := Φ_fun
      map_add' := fun y₁ y₂ => by
        have h1 : (y₁.1 + y₂.1, (Φ_fun y₁).2 + (Φ_fun y₂).2) ∈ Z :=
          Z.add_mem (hΦ_mem y₁) (hΦ_mem y₂)
        have h2 := hΦ_mem (y₁ + y₂)
        have heq := h_uniq (y₁.1 + y₂.1) (Φ_fun (y₁ + y₂)).2 ((Φ_fun y₁).2 + (Φ_fun y₂).2) h2 h1
        ext
        · rfl
        · exact heq
      map_smul' := fun c y => by
        have h1 : (c • y.1, c • (Φ_fun y).2) ∈ Z := Z.smul_mem c (hΦ_mem y)
        have h2 := hΦ_mem (c • y)
        have heq := h_uniq (c • y.1) (Φ_fun (c • y)).2 (c • (Φ_fun y).2) h2 h1
        ext
        · rfl
        · exact heq }
  have hΦnorm : ∀ y, ‖Φ_lin y‖ = ‖y‖ := fun y => by
    show ‖Φ_fun y‖ = ‖y‖
    rw [h_eq_fst _ (hΦ_mem y)]
    rfl
  let Φ : Y →L[ℂ] H × X := LinearMap.mkContinuous Φ_lin 1 (fun y => by
    rw [hΦnorm, one_mul])
  let Q : H →L[ℂ] Y := Y.orthogonalProjectionOnto
  let P : (H × X) →L[ℂ] (H × X) := Φ.comp (Q.comp (ContinuousLinearMap.fst ℂ H X))
  have hQself : ∀ (h : H) (hh : h ∈ Y), Q h = ⟨h, hh⟩ := fun h hh =>
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Y) ⟨h, hh⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro w
    have hw : P w ∈ Z := hΦ_mem (Q w.1)
    have hQ := hQself (P w).1 ((hY_mem _).mpr ⟨(P w).2, hw⟩)
    have h_eq : Φ ⟨(P w).1, (hY_mem _).mpr ⟨(P w).2, hw⟩⟩ = P w := by
      have heq := h_uniq (P w).1 (Φ_fun ⟨(P w).1, (hY_mem _).mpr ⟨(P w).2, hw⟩⟩).2 (P w).2
        (hΦ_mem _) hw
      ext
      · rfl
      · exact heq
    change Φ (Q (P w).1) = P w
    rw [hQ, h_eq]
  · intro w
    exact hΦ_mem (Q w.1)
  · intro z hz
    have hz1 : z.1 ∈ Y := (hY_mem z.1).mpr ⟨z.2, hz⟩
    have hQ := hQself z.1 hz1
    change Φ (Q z.1) = z
    rw [hQ]
    have heq := h_uniq z.1 (Φ_fun ⟨z.1, hz1⟩).2 z.2 (hΦ_mem ⟨z.1, hz1⟩) hz
    ext
    · rfl
    · exact heq
  · intro w
    calc ‖P w‖ = ‖Φ (Q w.1)‖ := rfl
      _ = ‖Q w.1‖ := hΦnorm _
      _ ≤ 1 * ‖w.1‖ := Q.le_of_opNorm_le (Submodule.orthogonalProjectionOnto_norm_le Y) w.1
      _ = ‖w.1‖ := one_mul _
      _ ≤ ‖w‖ := norm_fst_le w

private lemma part2a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Submodule ℂ E) (hF : FiniteDimensional ℂ F) :
    OMA.S_mo_184288.IsComplemented F := by
  let b := Module.finBasis ℂ F
  have hcont : ∀ i, Continuous (b.coord i) := fun i =>
    (b.coord i).continuous_of_finiteDimensional
  choose g hg using fun i =>
    exists_extension_norm_eq F ⟨b.coord i, hcont i⟩
  let P : E →L[ℂ] E := ∑ i, (g i).smulRight (b i : E)
  have hmem : ∀ x, P x ∈ F := fun x => by
    simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem F (fun i _ => Submodule.smul_mem F _ (b i).2)
  have hfix : ∀ z ∈ F, P z = z := fun z hz => by
    let y : F := ⟨z, hz⟩
    simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    have h1 : ∀ i, g i z = b.repr y i := fun i => (hg i).1 y
    simp_rw [h1]
    have := congr_arg Subtype.val (b.sum_repr y)
    rw [Submodule.coe_sum] at this
    simpa using this
  exact ⟨P, fun x => hfix _ (hmem x), hmem, hfix⟩

private lemma part2b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z₁ Z₂ : Submodule ℂ E) (hZ₁ : OMA.S_mo_184288.IsComplemented Z₁)
    (hZ₂ : FiniteDimensional ℂ Z₂) :
    OMA.S_mo_184288.IsComplemented (Z₁ ⊔ Z₂) := by
  rcases hZ₁ with ⟨P₁, -, hP₁_mem, hP₁_fix⟩
  let R : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - P₁
  let W : Submodule ℂ E := Z₂.map R.toLinearMap
  have hW_fd : FiniteDimensional ℂ W := finiteDimensional_map R.toLinearMap Z₂ hZ₂
  rcases part2a W hW_fd with ⟨Q, -, hQ_mem, hQ_fix⟩
  let P : E →L[ℂ] E := P₁ + Q.comp R
  have hW_sub : W ≤ Z₁ ⊔ Z₂ := by
    rintro w ⟨z₂, hz₂, rfl⟩
    change z₂ - P₁ z₂ ∈ Z₁ ⊔ Z₂
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hz₂) (Submodule.mem_sup_left (hP₁_mem z₂))
  have hmem : ∀ x, P x ∈ Z₁ ⊔ Z₂ := fun x =>
    Submodule.add_mem _ (Submodule.mem_sup_left (hP₁_mem x)) (hW_sub (hQ_mem (R x)))
  have hfix : ∀ z ∈ Z₁ ⊔ Z₂, P z = z := by
    intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hR : R (z₁ + z₂) ∈ W := by
      refine ⟨z₂, hz₂, ?_⟩
      change z₂ - P₁ z₂ = (z₁ + z₂) - P₁ (z₁ + z₂)
      rw [map_add, hP₁_fix z₁ hz₁]
      abel
    change P₁ (z₁ + z₂) + Q (R (z₁ + z₂)) = z₁ + z₂
    rw [hQ_fix _ hR]
    change P₁ (z₁ + z₂) + ((z₁ + z₂) - P₁ (z₁ + z₂)) = z₁ + z₂
    abel
  exact ⟨P, fun x => hfix _ (hmem x), hmem, hfix⟩

private lemma part3 {H₀ X : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : H₀ →L[ℂ] X) (ε : ℝ)
    (hT : OMA.S_mo_184288.IsFiniteRankApprox T) (hε : 0 < ε) :
    ∃ K₁ K₂ : Submodule ℂ H₀,
      IsClosed (K₁ : Set H₀) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
      ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖ := by
  obtain ⟨F, hF_fd, hF_approx⟩ := hT ε hε
  let K₁ : Submodule ℂ H₀ := LinearMap.ker F.toLinearMap
  have hK₁_closed : IsClosed (K₁ : Set H₀) :=
    (isClosed_singleton (x := (0 : X))).preimage F.continuous
  haveI : CompleteSpace K₁ := hK₁_closed.completeSpace_coe
  let K₂ : Submodule ℂ H₀ := K₁ᗮ
  have hsup : K₁ ⊔ K₂ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hK₂_fd : FiniteDimensional ℂ K₂ := by
    have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF_fd
    let φ : K₂ →ₗ[ℂ] LinearMap.range F.toLinearMap :=
      F.toLinearMap.rangeRestrict.comp K₂.subtype
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hFu : F u.1 = 0 := congr_arg Subtype.val hu
      have hbot : u.1 ∈ K₁ ⊓ K₁ᗮ := ⟨hFu, u.2⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hbot
      exact Subtype.ext hbot
    exact FiniteDimensional.of_injective φ hφ_inj
  refine ⟨K₁, K₂, hK₁_closed, hK₂_fd, hsup, ?_⟩
  intro u hu
  have hFu : F u = 0 := hu
  simpa [hFu] using hF_approx u

private lemma part4 {H H₀ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (e : H₀ ≃L[ℂ] Z)
    (hZ : IsClosed (Z : Set (H × X)))
    (hT : OMA.S_mo_184288.IsFiniteRankApprox
      ((ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap))) :
    OMA.S_mo_184288.IsComplemented Z := by
  let T := (ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap)
  let C : ℝ := ‖(e.symm : Z →L[ℂ] H₀)‖
  have hC : 0 ≤ C := norm_nonneg (e.symm : Z →L[ℂ] H₀)
  let ε : ℝ := 1 / (2 * (C + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨K₁, K₂, hK₁_closed, hK₂_fd, hK_sup, hK₁_bound⟩ := part3 T ε hT hε_pos
  let f : H₀ →ₗ[ℂ] (H × X) := Z.subtype.comp e.toLinearMap
  let Z₁ : Submodule ℂ (H × X) := K₁.map f
  let Z₂ : Submodule ℂ (H × X) := K₂.map f
  have hZ_eq : Z₁ ⊔ Z₂ = Z := by
    rw [← Submodule.map_sup, hK_sup]
    ext w
    constructor
    · rintro ⟨u, -, rfl⟩
      exact (e u).2
    · intro hw
      refine ⟨e.symm ⟨w, hw⟩, trivial, ?_⟩
      change (e (e.symm ⟨w, hw⟩) : H × X) = w
      simp
  have hZ₁_closed : IsClosed (Z₁ : Set (H × X)) := by
    have h_img : (Z₁ : Set (H × X)) = Subtype.val '' ((e.symm : Z → H₀) ⁻¹' (K₁ : Set H₀)) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨e u, ?_, rfl⟩
        simpa using hu
      · rintro ⟨⟨z, hz⟩, hzK, rfl⟩
        refine ⟨e.symm ⟨z, hz⟩, hzK, ?_⟩
        change (e (e.symm ⟨z, hz⟩) : H × X) = z
        simp
    rw [h_img]
    exact IsClosed.trans (hK₁_closed.preimage e.symm.continuous) hZ
  have hZ₁_bound : ∀ z ∈ Z₁, ‖z.2‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    rintro z ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ C * ‖(e u : H × X)‖ := by
      have h1 : u = (e.symm : Z →L[ℂ] H₀) (e u) := by simp
      calc ‖u‖ = ‖(e.symm : Z →L[ℂ] H₀) (e u)‖ := congrArg norm h1
        _ ≤ C * ‖e u‖ := ContinuousLinearMap.le_opNorm _ _
        _ = C * ‖(e u : H × X)‖ := rfl
    have hz2 : ((f u) : H × X).2 = T u := rfl
    have hεC : ε * C ≤ 1 / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ‖(f u).2‖ = ‖T u‖ := by rw [hz2]
      _ ≤ ε * ‖u‖ := hK₁_bound u hu
      _ ≤ ε * (C * ‖f u‖) := mul_le_mul_of_nonneg_left hu_norm hε_pos.le
      _ = (ε * C) * ‖f u‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖f u‖ := mul_le_mul_of_nonneg_right hεC (norm_nonneg _)
  obtain ⟨P₁, hP₁_idem, hP₁_mem, hP₁_fix, -⟩ :=
    part1 Z₁ (1 / 2) hZ₁_closed (by norm_num) hZ₁_bound
  have hZ₁_comp : OMA.S_mo_184288.IsComplemented Z₁ := ⟨P₁, hP₁_idem, hP₁_mem, hP₁_fix⟩
  have hZ₂_fd : FiniteDimensional ℂ Z₂ := finiteDimensional_map f K₂ hK₂_fd
  have h_sup := part2b Z₁ Z₂ hZ₁_comp hZ₂_fd
  rwa [hZ_eq] at h_sup

end OMA.Solution_mo_184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main :=
  ⟨fun Z ε hZ hε hbound => OMA.Solution_mo_184288.part1 Z ε hZ hε hbound,
   fun F hF => OMA.Solution_mo_184288.part2a F hF,
   fun Z₁ Z₂ hZ₁ hZ₂ => OMA.Solution_mo_184288.part2b Z₁ Z₂ hZ₁ hZ₂,
   fun T ε hT hε => OMA.Solution_mo_184288.part3 T ε hT hε,
   fun Z e hZ hT => OMA.Solution_mo_184288.part4 Z e hZ hT⟩
