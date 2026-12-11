import OMAStatements.S_mo_357957

namespace OMA.S_mo_357957_proof

open scoped ContDiff NNReal Topology

private lemma lipschitz_partial {d : ℕ} {h : OMA.S_mo_357957.SmoothPerm d}
    (hlip : LipschitzWith (1 / 2) (fun x => h.val x - x)) (k : ℕ) :
    LipschitzWith (1 / 2) (fun x : Fin d → ℝ =>
      (fun j : Fin d => if (j : ℕ) < k then h.val x j else x j) - x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
  by_cases hj : (j : ℕ) < k
  · simp only [Pi.sub_apply, hj, ↓reduceIte]
    have h1 : dist (h.val x j - x j) (h.val y j - y j) ≤ dist (h.val x - x) (h.val y - y) :=
      dist_le_pi_dist (h.val x - x) (h.val y - y) j
    exact h1.trans (hlip.dist_le_mul x y)
  · simp only [Pi.sub_apply, hj, ↓reduceIte, sub_self, dist_self]
    positivity

private lemma bijective_of_sub_id_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E → E} (hlip : LipschitzWith (1 / 2) (fun x => T x - x)) :
    Function.Bijective T := by
  constructor
  · intro x₁ x₂ hT
    have hsub : T x₁ - x₁ - (T x₂ - x₂) = x₂ - x₁ := by rw [hT]; abel
    have hd : dist x₁ x₂ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x₁ x₂ := by
      calc dist x₁ x₂ = dist x₂ x₁ := dist_comm x₁ x₂
        _ = ‖x₂ - x₁‖ := dist_eq_norm x₂ x₁
        _ = ‖(T x₁ - x₁) - (T x₂ - x₂)‖ := by rw [hsub]
        _ = dist (T x₁ - x₁) (T x₂ - x₂) := (dist_eq_norm _ _).symm
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x₁ x₂ := hlip.dist_le_mul x₁ x₂
    have hd0 : dist x₁ x₂ = 0 := by
      have hnn : 0 ≤ dist x₁ x₂ := dist_nonneg
      norm_num at hd
      linarith
    exact dist_eq_zero.mp hd0
  · intro y
    let F : E → E := fun x => y - (T x - x)
    have hF_lip : LipschitzWith (1 / 2) F := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      have hd : dist (F x₁) (F x₂) = dist (T x₁ - x₁) (T x₂ - x₂) := by
        simp only [F, dist_eq_norm, sub_sub_sub_cancel_left]
        rw [norm_sub_rev]
      rw [hd]
      exact hlip.dist_le_mul x₁ x₂
    have hF_cont : ContractingWith (1 / 2) F := ⟨by norm_num, hF_lip⟩
    refine ⟨hF_cont.fixedPoint F, ?_⟩
    have hfix := hF_cont.fixedPoint_isFixedPt
    dsimp [Function.IsFixedPt, F] at hfix
    rw [sub_eq_iff_eq_add] at hfix
    calc T (hF_cont.fixedPoint F)
        = hF_cont.fixedPoint F + (T (hF_cont.fixedPoint F) - hF_cont.fixedPoint F) :=
          (add_sub_cancel _ _).symm
      _ = y := hfix.symm

private lemma inv_contDiff_of_sub_id_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {e : Equiv.Perm E} (hT : ContDiff ℝ ∞ (⇑e))
    (hlip : LipschitzWith (1 / 2) (fun x => e x - x)) :
    ContDiff ℝ ∞ (⇑e⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x : E := e⁻¹ y
  have hx : e x = y := e.apply_symm_apply y
  have hφ : ContDiff ℝ ∞ (fun z => e z - z) := hT.sub contDiff_id
  have hφ_diff : DifferentiableAt ℝ (fun z => e z - z) x :=
    (hφ.differentiable (by simp)).differentiableAt
  let A : E →L[ℝ] E := fderiv ℝ (fun z => e z - z) x
  have hA_norm : ‖-A‖ < 1 := by
    rw [norm_neg]
    have hle : ‖A‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) := norm_fderiv_le_of_lipschitz ℝ hlip
    norm_num at hle
    linarith
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hA_norm
  have hu_eq : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + A := by
    rw [hu, sub_neg_eq_add]; rfl
  let L : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := u.val
          invFun := u.inv
          left_inv := fun v => by simp [← mul_apply_eq_comp]
          right_inv := fun v => by simp [← mul_apply_eq_comp]
          map_add' := map_add u.val
          map_smul' := map_smul u.val }
      continuous_toFun := u.val.continuous
      continuous_invFun := u.inv.continuous }
  have hL_fderiv : HasFDerivAt (⇑e) (L : E →L[ℝ] E) x := by
    have h1 : HasFDerivAt (fun z => z + (e z - z)) (ContinuousLinearMap.id ℝ E + A) x :=
      (hasFDerivAt_id x).add hφ_diff.hasFDerivAt
    have h2 : (fun z => z + (e z - z)) = ⇑e := by
      ext z; exact add_sub_cancel z (e z)
    rw [h2] at h1
    convert h1 using 1
    exact hu_eq
  have hT_at : ContDiffAt ℝ ∞ (⇑e) x := hT.contDiffAt
  have hloc : ContDiffAt ℝ ∞ (hT_at.localInverse hL_fderiv (by simp)) (e x) :=
    hT_at.to_localInverse hL_fderiv (by simp)
  have hev : hT_at.localInverse hL_fderiv (by simp) =ᶠ[𝓝 (e x)] (⇑e⁻¹) := by
    have hri := (hT_at.hasStrictFDerivAt' hL_fderiv (by simp)).eventually_right_inverse
    filter_upwards [hri] with z hz
    have hzz : e (hT_at.localInverse hL_fderiv (by simp) z) = z := hz
    calc hT_at.localInverse hL_fderiv (by simp) z
        = e⁻¹ (e (hT_at.localInverse hL_fderiv (by simp) z)) := (e.symm_apply_apply _).symm
      _ = e⁻¹ z := by rw [hzz]
  rw [← hx]
  exact hloc.congr_of_eventuallyEq hev.symm

private noncomputable def partialPerm {d : ℕ} (h : OMA.S_mo_357957.SmoothPerm d)
    (hlip : LipschitzWith (1 / 2) (fun x => h.val x - x)) (k : ℕ) :
    OMA.S_mo_357957.SmoothPerm d :=
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x j => if (j : ℕ) < k then h.val x j else x j
  have hT : ContDiff ℝ ∞ T := by
    refine contDiff_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) < k
    · simp only [T, hj, ↓reduceIte]
      exact (contDiff_apply ℝ ℝ j).comp h.prop.1
    · simp only [T, hj, ↓reduceIte]
      exact contDiff_apply ℝ ℝ j
  have hTlip : LipschitzWith (1 / 2) (fun x => T x - x) := lipschitz_partial hlip k
  have hbij : Function.Bijective T := bijective_of_sub_id_lipschitz hTlip
  let e : Equiv.Perm (Fin d → ℝ) := Equiv.ofBijective T hbij
  have he : ⇑e = T := Equiv.coe_ofBijective T hbij
  have hT' : ContDiff ℝ ∞ (⇑e) := by rw [he]; exact hT
  have hTlip' : LipschitzWith (1 / 2) (fun x => e x - x) := by rw [he]; exact hTlip
  ⟨e, hT', inv_contDiff_of_sub_id_lipschitz hT' hTlip'⟩

private lemma partialPerm_apply {d : ℕ} (h : OMA.S_mo_357957.SmoothPerm d)
    (hlip : LipschitzWith (1 / 2) (fun x => h.val x - x)) (k : ℕ)
    (x : Fin d → ℝ) (j : Fin d) :
    (partialPerm h hlip k).val x j = if (j : ℕ) < k then h.val x j else x j := rfl

private lemma partialPerm_zero {d : ℕ} (h : OMA.S_mo_357957.SmoothPerm d)
    (hlip : LipschitzWith (1 / 2) (fun x => h.val x - x)) :
    partialPerm h hlip 0 = 1 := by
  ext x j
  simp [partialPerm_apply]

private lemma partialPerm_self {d : ℕ} (h : OMA.S_mo_357957.SmoothPerm d)
    (hlip : LipschitzWith (1 / 2) (fun x => h.val x - x)) :
    partialPerm h hlip d = h := by
  ext x j
  simp [partialPerm_apply, j.isLt]

end OMA.S_mo_357957_proof

theorem OMA.solution : type_of% @OMA.S_mo_357957.main := by
  intro d _ _ X hcoord happrox
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  let H : Subgroup (OMA.S_mo_357957.SmoothPerm d) := (Subgroup.closure X).topologicalClosure
  change f ∈ (H : Set (OMA.S_mo_357957.SmoothPerm d))
  obtain ⟨g, hg_mem, hlip⟩ := happrox f
  have hgH : g ∈ H := Subgroup.le_topologicalClosure _ hg_mem
  have hhH : f * g⁻¹ ∈ H := by
    have hstep : ∀ k ≤ d, OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k ∈ H := by
      intro k hk
      induction k with
      | zero =>
        rw [OMA.S_mo_357957_proof.partialPerm_zero]
        exact H.one_mem
      | succ k ih =>
        have hk_lt : k < d := hk
        have ih' : OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k ∈ H := ih (Nat.le_of_lt hk_lt)
        let c := OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip (k + 1) *
          (OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k)⁻¹
        have hc_chg : OMA.S_mo_357957.ChangesOnly ⟨k, hk_lt⟩ c := by
          intro y j hj
          have hne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          let x := (OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k)⁻¹.val y
          have hx : (OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k).val x = y :=
            (OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k).val.apply_symm_apply y
          change (OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip (k + 1)).val x j = y j
          rw [← hx, OMA.S_mo_357957_proof.partialPerm_apply,
            OMA.S_mo_357957_proof.partialPerm_apply]
          have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
          simp only [hlt]
        have hcH : c ∈ H := hcoord ⟨k, hk_lt⟩ c hc_chg
        have hmul : OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip (k + 1) =
            c * OMA.S_mo_357957_proof.partialPerm (f * g⁻¹) hlip k := by
          simp [c]
        rw [hmul]
        exact H.mul_mem hcH ih'
    simpa [OMA.S_mo_357957_proof.partialPerm_self] using hstep d le_rfl
  have hf_eq : f = (f * g⁻¹) * g := by simp
  rw [hf_eq]
  exact H.mul_mem hhH hgH
