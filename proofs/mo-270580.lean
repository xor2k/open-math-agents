import OMAStatements.S_mo_270580

open Matrix

open scoped Matrix.Norms.L2Operator in
theorem OMA.unitary_root_mo270580 (n : ℕ) : ∀ k : ℕ, 0 < k → ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
    ∃ v : Matrix.unitaryGroup (Fin n) ℂ, v ^ k = u := by
  intro k hk u
  have hu : (u.val : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := u.2
  have hn : IsStarNormal u.val := by
    constructor
    have h1 := Unitary.star_mul_self_of_mem hu
    have h2 := Unitary.mul_star_self_of_mem hu
    exact h1.trans h2.symm
  have hfin : (spectrum ℂ u.val).Finite := Matrix.finite_spectrum u.val
  have hcont : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ u.val) := fun g => hfin.continuousOn g
  let r : ℂ → ℂ := fun z => z ^ ((k : ℂ)⁻¹)
  have hnorm : ∀ z ∈ spectrum ℂ u.val, ‖z‖ = 1 := by
    intro z hz
    have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hu hz
    simpa using this
  have hr : ∀ z ∈ spectrum ℂ u.val, star (r z) * r z = 1 := by
    intro z hz
    have h1 : ‖r z‖ = 1 := by
      have hpow : (r z) ^ k = z := Complex.cpow_nat_inv_pow z (by omega)
      have h2 : ‖r z‖ ^ k = 1 := by rw [← norm_pow, hpow]; exact hnorm z hz
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2
    rw [Complex.star_def, Complex.conj_mul', h1]
    simp
  have hmem : cfc r u.val ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    (cfc_unitary_iff r u.val hn (hcont r)).2 hr
  refine ⟨⟨cfc r u.val, hmem⟩, ?_⟩
  apply Subtype.ext
  show (cfc r u.val) ^ k = u.val
  rw [← cfc_pow r k u.val (hcont r) hn]
  have : spectrum ℂ u.val |>.EqOn (fun z => r z ^ k) id := by
    intro z _
    exact Complex.cpow_nat_inv_pow z (by omega)
  rw [cfc_congr this, cfc_id ℂ u.val hn]

theorem OMA.solution : type_of% @OMA.S_mo_270580.main := by
  classical
  intro n
  have root := OMA.unitary_root_mo270580 n
  refine ⟨root, ?_, ?_⟩
  · intro m f
    ext1 u
    have hc : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    obtain ⟨v, hv⟩ := root _ hc u
    rw [← hv, map_pow, pow_card_eq_one]
    rfl
  · let L : Matrix.unitaryGroup (Fin n) ℂ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun a z => Matrix.toEuclideanLin a.val z
    have Lmul : ∀ a b z, L (a * b) z = L a (L b z) := by
      intro a b z
      simp [L, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have Lone : ∀ z, L 1 z = z := by
      intro z
      simp [L, Matrix.toLpLin_apply]
    have Lcont : Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × EuclideanSpace ℂ (Fin n) =>
        L p.1 p.2) := by
      have : (fun p : Matrix.unitaryGroup (Fin n) ℂ × EuclideanSpace ℂ (Fin n) => L p.1 p.2)
          = fun p => WithLp.toLp 2 (p.1.val *ᵥ WithLp.ofLp p.2) := by
        funext p; simp [L, Matrix.toLpLin_apply]
      rw [this]
      refine (PiLp.continuous_toLp 2 _).comp ?_
      exact Continuous.matrix_mulVec (continuous_subtype_val.comp continuous_fst)
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have Lnorm : ∀ a z, ‖L a z‖ = ‖z‖ := by
      intro a z
      have hu : a.val.conjTranspose * a.val = 1 := by
        have := Unitary.star_mul_self_of_mem a.2
        exact this
      have h : inner ℂ (L a z) (L a z) = inner ℂ z z := by
        simp only [L, Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp]
        rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hu, Matrix.one_mulVec, dotProduct_comm]
        rw [EuclideanSpace.inner_eq_star_dotProduct]
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
    have hL : ∀ a z, L a z = Matrix.toEuclideanLin a.val z := fun _ _ => rfl
    clear_value L
    let H : Matrix.unitaryGroup (Fin n) ℂ → EuclideanSpace ℂ (Fin n) ≃ₜ EuclideanSpace ℂ (Fin n) :=
      fun a =>
        { toFun := L a
          invFun := L a⁻¹
          left_inv := fun z => by rw [← Lmul, inv_mul_cancel, Lone]
          right_inv := fun z => by rw [← Lmul, mul_inv_cancel, Lone]
          continuous_toFun := Lcont.comp (Continuous.prodMk_right a)
          continuous_invFun := Lcont.comp (Continuous.prodMk_right a⁻¹) }
    let J := fun a => (H a).onePointCongr
    have Jsome : ∀ a z, J a (OnePoint.some z) = OnePoint.some (L a z) := fun a z => rfl
    have Jinf : ∀ a, J a OnePoint.infty = OnePoint.infty := fun a => rfl
    refine ⟨J, ?_, ?_, Jinf, fun a z => by rw [Jsome, hL], ?_⟩
    · intro a b x
      induction x using OnePoint.rec with
      | infty => rw [Jinf, Jinf, Jinf]
      | coe z => rw [Jsome, Jsome, Jsome, Lmul]
    · intro a b hab
      apply Subtype.ext
      apply Matrix.toEuclideanLin.injective
      apply LinearMap.ext
      intro z
      have := congrArg (fun e => e (OnePoint.some z)) hab
      simp only [Jsome, hL] at this
      exact OnePoint.coe_injective this
    · rw [continuous_iff_continuousAt]
      rintro ⟨a, x⟩
      induction x using OnePoint.rec with
      | coe z =>
        have he : Topology.IsOpenEmbedding
            (Prod.map (id : Matrix.unitaryGroup (Fin n) ℂ → _)
              ((↑) : EuclideanSpace ℂ (Fin n) → OnePoint (EuclideanSpace ℂ (Fin n)))) :=
          Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
        have := (he.continuousAt_iff (g := fun p => J p.1 p.2) (x := (a, z))).1
        apply this
        exact (OnePoint.continuous_coe.comp Lcont).continuousAt
      | infty =>
        unfold ContinuousAt
        show Filter.Tendsto _ _ (nhds (J a OnePoint.infty))
        rw [Jinf]
        rw [(OnePoint.hasBasis_nhds_infty.tendsto_right_iff)]
        rintro K ⟨hKc, hK⟩
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        have hU : (((↑) : EuclideanSpace ℂ (Fin n) → OnePoint _) '' (Metric.closedBall 0 R)ᶜ ∪ {OnePoint.infty})
            ∈ nhds (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin n))) := by
          rw [OnePoint.hasBasis_nhds_infty.mem_iff]
          exact ⟨Metric.closedBall 0 R, ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩, subset_rfl⟩
        have := (continuous_snd.tendsto (a, (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin n))))) hU
        filter_upwards [this] with p hp
        rcases p with ⟨b, y⟩
        rcases hp with ⟨w, hw, hwy⟩ | hy
        · subst hwy
          left
          refine ⟨L b w, ?_, rfl⟩
          intro hmem
          have h1 := hR hmem
          rw [Metric.mem_closedBall, dist_zero_right, Lnorm] at h1
          apply hw
          rwa [Metric.mem_closedBall, dist_zero_right]
        · right
          simp only [Set.mem_singleton_iff] at hy ⊢
          subst hy
          exact Jinf b
