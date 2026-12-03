import OMAStatements.S_mo_387230

open OMA.S_mo_387230
open scoped BigOperators

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma oma_indicator {ι : Type*} (v : ι → E) (A : E →ₗ[ℝ] E)
    (a : ι → ℝ) (h : ∀ i, A (v i) = a i • v i) (r : ℝ)
    (s : Finset ℝ) :
    ∃ B : E →ₗ[ℝ] E, (∀ i, a i = r → B (v i) = v i) ∧
      ∀ i, a i ∈ s → a i ≠ r → B (v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, by simp, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨B, hr, hs⟩ := ih
    by_cases he : t = r
    · refine ⟨B, hr, ?_⟩
      intro i hi hn
      rcases Finset.mem_insert.mp hi with hi | hi
      · exact (hn (hi.trans he)).elim
      · exact hs i hi hn
    · refine ⟨B.comp ((r-t)⁻¹ • (A - t • LinearMap.id)), ?_, ?_⟩
      · intro i hi
        simp [hr i hi, h, hi, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm he))]
      · intro i hi hn
        rcases Finset.mem_insert.mp hi with hi | hi
        · simp [h, hi]
        · simp [h, ← sub_smul, map_smul, hs i hi hn]

lemma oma_spectrum {ι : Type*} [Fintype ι] (v : ι → E) (A : E →ₗ[ℝ] E)
    (a : ι → ℝ) (h : ∀ i, A (v i) = a i • v i) (f : ℝ → ℝ) :
    ∃ B : E →ₗ[ℝ] E, ∀ i, B (v i) = f (a i) • v i := by
  classical
  let s := Finset.univ.image a
  choose B hr hs using fun r => oma_indicator v A a h r s
  refine ⟨∑ r ∈ s, f r • B r, ?_⟩
  intro i
  have hi : a i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single (a i)]
  · rw [hr _ _ rfl]
  · intro r hr' hn
    rw [hs r i hi (Ne.symm hn), smul_zero]
  · exact fun hn => (hn hi).elim

def oma_good {ι : Type*} (v : ι → E) (σ : Equiv.Perm ι) : Prop :=
  ∃ (g : E ≃ₗ[ℝ] E) (a : ι → ℝ), ∀ i, g (v i) = Real.exp (a i) • v (σ i)

lemma oma_good_id {ι : Type*} (v : ι → E) : oma_good v (Equiv.refl ι) :=
  ⟨LinearEquiv.refl ℝ E, 0, by simp⟩

lemma oma_good_trans {ι : Type*} {v : ι → E} {σ τ : Equiv.Perm ι}
    (hσ : oma_good v σ) (hτ : oma_good v τ) : oma_good v (σ.trans τ) := by
  obtain ⟨g, a, hg⟩ := hσ
  obtain ⟨k, b, hk⟩ := hτ
  exact ⟨g.trans k, fun i => a i + b (σ i), fun i => by
    simp [hg, hk, smul_smul, Real.exp_add]⟩

lemma oma_good_symm {ι : Type*} {v : ι → E} {σ : Equiv.Perm ι}
    (hσ : oma_good v σ) : oma_good v σ.symm := by
  obtain ⟨g, a, hg⟩ := hσ
  refine ⟨g.symm, fun i => -a (σ.symm i), fun i => g.injective ?_⟩
  simp [hg, smul_smul, ← Real.exp_add]

noncomputable def oma_shift {ι : Type*} {v : ι → E}
    (σ : {σ : Equiv.Perm ι // oma_good v σ}) :
    {σ : Equiv.Perm ι // oma_good v σ} ≃ {σ : Equiv.Perm ι // oma_good v σ} where
  toFun τ := ⟨σ.val.trans τ.val, oma_good_trans σ.property τ.property⟩
  invFun τ := ⟨σ.val.symm.trans τ.val, oma_good_trans (oma_good_symm σ.property) τ.property⟩
  left_inv τ := by apply Subtype.ext; ext i; simp
  right_inv τ := by apply Subtype.ext; ext i; simp

lemma oma_weights {ι : Type*} [Fintype ι] (v : ι → E) :
    ∃ w : ι → E, (∀ i, ∃ t : ℝ, 0 < t ∧ w i = t • v i) ∧
      ∀ σ : Equiv.Perm ι, oma_good v σ → ∃ A : E →ₗ[ℝ] E, ∀ i, A (w i) = w (σ i) := by
  classical
  let G := {σ : Equiv.Perm ι // oma_good v σ}
  let : Fintype G := Fintype.ofFinite G
  let : Nonempty G := ⟨⟨Equiv.refl ι, oma_good_id v⟩⟩
  choose g a h using fun σ : G => σ.property
  let n : ℝ := Fintype.card G
  have hn : n ≠ 0 := by
    change (Fintype.card G : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  let m (i : ι) : ℝ := n⁻¹ * ∑ τ : G, a τ i
  let w (i : ι) := Real.exp (-(m i)) • v i
  refine ⟨w, fun i => ⟨_, Real.exp_pos _, rfl⟩, ?_⟩
  intro σ hσ
  let S : G := ⟨σ, hσ⟩
  let k (τ : G) (i : ι) := a S i + a τ (σ i) - a (oma_shift S τ) i
  have hk (τ : G) : ∃ B : E →ₗ[ℝ] E, ∀ i, B (v i) = k τ i • v i := by
    let C : E →ₗ[ℝ] E := ((g S).trans (g τ)).trans (g (oma_shift S τ)).symm
    have hc (i : ι) : C (v i) = Real.exp (k τ i) • v i := by
      change ((g (oma_shift S τ)).symm) (g τ (g S (v i))) = _
      apply (g (oma_shift S τ)).injective
      rw [LinearEquiv.apply_symm_apply, h S, map_smul, h τ, map_smul, h (oma_shift S τ)]
      change _ • _ • v (τ.val (σ i)) = _ • _ • v (τ.val (σ i))
      simp only [smul_smul, ← Real.exp_add]
      congr 2
      simp only [k]
      ring
    obtain ⟨B, hB⟩ := oma_spectrum v C _ hc Real.log
    exact ⟨B, fun i => by simpa using hB i⟩
  choose B hB using hk
  let D : E →ₗ[ℝ] E := n⁻¹ • ∑ τ : G, B τ
  have hD (i : ι) : D (v i) = (a S i + m (σ i) - m i) • v i := by
    have eqsum : (∑ τ : G, a (oma_shift S τ) i) = ∑ τ : G, a τ i :=
      (oma_shift S).sum_comp (fun τ => a τ i)
    simp only [D, LinearMap.smul_apply, LinearMap.sum_apply, hB, ← Finset.sum_smul, smul_smul]
    simp only [k, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, eqsum, m]
    change (n⁻¹ * (n * a S i + _ - _)) • v i = _
    congr 1
    field_simp
  obtain ⟨J, hJ⟩ := oma_spectrum v D _ hD (fun x => Real.exp (-x))
  refine ⟨(g S).toLinearMap.comp J, ?_⟩
  intro i
  simp only [w, LinearMap.comp_apply, map_smul, hJ, LinearEquiv.coe_coe, h S,
    smul_smul, ← Real.exp_add]
  change _ • v (σ i) = _ • v (σ i)
  congr 2
  ring

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

lemma oma_extend {ι : Type*} (v : ι → E) (σ : Equiv.Perm ι) (A : E →ₗ[ℝ] E)
    (h : ∀ i, A (v i) = v (σ i)) :
    ∃ B : E ≃ₗ[ℝ] E, ∀ i, B (v i) = v (σ i) := by
  let W := Submodule.span ℝ (Set.range v)
  have hv (i : ι) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have hW : ∀ x ∈ W, A x ∈ W := by
    apply (Submodule.span_le (p := W.comap A)).mpr
    rintro _ ⟨i, rfl⟩
    change A (v i) ∈ W
    rw [h]
    exact hv _
  let L : W →ₗ[ℝ] W := A.restrict hW
  have hL : Function.Surjective L := by
    have H : W ≤ (W.subtype.comp L).range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨v (σ.symm i), hv _⟩, ?_⟩
      change A (v (σ.symm i)) = v i
      rw [h, σ.apply_symm_apply]
    intro x
    obtain ⟨y, hy⟩ := H x.property
    exact ⟨y, Subtype.ext hy⟩
  let B₀ := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hL, hL⟩
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let e := W.prodEquivOfIsCompl U hU
  have he (i : ι) : e (⟨v i, hv i⟩, 0) = v i := by
    change v i + 0 = v i
    exact add_zero _
  refine ⟨(e.symm.trans (B₀.prodCongr (LinearEquiv.refl ℝ U))).trans e, ?_⟩
  intro i
  have he' : e.symm (v i) = (⟨v i, hv i⟩, 0) := e.symm_apply_eq.mpr (he i).symm
  have hb : B₀ ⟨v i, hv i⟩ = ⟨v (σ i), hv _⟩ := Subtype.ext (h i)
  simp [he', hb, he]

end

lemma oma_chart {d : ℕ} (l : Homogeneous d →ₗ[ℝ] ℝ) (c : Homogeneous d)
    (hc : l c = 1) (hn : c.1 ≠ 0) :
    ∃ T : Homogeneous d ≃ₗ[ℝ] Homogeneous d, (∀ y, (T y).1 = l y) ∧ T c = (1, 0) := by
  let p : Homogeneous d →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Space d)
  let q : Homogeneous d →ₗ[ℝ] Space d := LinearMap.snd ℝ ℝ (Space d)
  let f := l.prod (q - p.smulRight (c.1⁻¹ • c.2))
  have hf (y : Homogeneous d) : f y = (l y, y.2 - (y.1 * c.1⁻¹) • c.2) := by
    simp [f, p, q, smul_smul]
  have hfc : f c = (1, 0) := by simp [hf, hc, hn]
  have hinj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro y hy
    change f y = 0 at hy
    have h₁ : l y = 0 := congrArg Prod.fst ((hf y).symm.trans hy)
    have h₂ : y.2 = (y.1 * c.1⁻¹) • c.2 :=
      sub_eq_zero.mp (congrArg Prod.snd ((hf y).symm.trans hy))
    have h₃ : y = (y.1 * c.1⁻¹) • c := by
      apply Prod.ext
      · change y.1 = (y.1 * c.1⁻¹) * c.1
        field_simp
      · exact h₂
    have hz : y.1 * c.1⁻¹ = 0 := by
      have hh := congrArg l h₃
      rwa [map_smul, hc, smul_eq_mul, mul_one, h₁, eq_comm] at hh
    rw [h₃, hz, zero_smul]
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, ?_, hfc⟩
  intro y
  exact congrArg Prod.fst (hf y)

lemma oma_lift_project {d : ℕ} (y : Homogeneous d) (hy : y.1 ≠ 0) :
    y.1 • lift (project y) = y := by
  apply Prod.ext
  · simp [lift]
  · change y.1 • (y.1⁻¹ • y.2) = y.2
    rw [smul_smul, mul_inv_cancel₀ hy, one_smul]

lemma oma_positive_convex {d : ℕ} (l : Homogeneous d →ₗ[ℝ] ℝ) :
    Convex ℝ {x : Space d | 0 < l (lift x)} := by
  intro x hx y hy a b ha hb hab
  change 0 < l (lift x) at hx
  change 0 < l (lift y) at hy
  change 0 < l (lift (a • x + b • y))
  have h : lift (a • x + b • y) = a • lift x + b • lift y := by
    apply Prod.ext
    · change 1 = a * 1 + b * 1
      simpa using hab.symm
    · rfl
  rw [h, map_add, map_smul, map_smul]
  change 0 < a * l (lift x) + b * l (lift y)
  by_cases ha' : 0 < a
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)

lemma oma_linear_projective {d : ℕ} {ι : Type*} (v : ι → Space d) (σ : Equiv.Perm ι) :
    LinearAction v σ → ProjectiveAction v σ := by
  rintro ⟨g, hg⟩
  refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr g, fun i => ⟨1, zero_lt_one, ?_⟩⟩
  simp [lift, hg]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_387230.main := by
  classical
  intro d P hP
  obtain ⟨s, hs⟩ := hP
  let ι := P.extremePoints ℝ
  have hf : (P.extremePoints ℝ).Finite :=
    s.finite_toSet.subset (hs ▸ extremePoints_convexHull_subset)
  have hHull : convexHull ℝ (P.extremePoints ℝ) = P := by
    have hc : IsCompact P := hs.symm ▸ s.finite_toSet.isCompact_convexHull ℝ
    have hv : Convex ℝ P := hs.symm ▸ convex_convexHull ℝ _
    simpa only [(hf.isCompact_convexHull ℝ).isClosed.closure_eq] using
      closure_convexHull_extremePoints hc hv
  let : Fintype ι := hf.fintype
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨LinearEquiv.refl ℝ _, fun x hx => zero_lt_one, fun σ => ?_⟩
    constructor
    · intro _
      exact ⟨LinearEquiv.refl ℝ _, fun i => (hEmpty.false i).elim⟩
    · exact oma_linear_projective _ _
  let v (i : ι) := lift i.val
  obtain ⟨w, hw, hAct⟩ := oma_weights v
  let G := {σ : Equiv.Perm ι // oma_good v σ}
  let : Fintype G := Fintype.ofFinite G
  let : Nonempty G := ⟨⟨Equiv.refl ι, oma_good_id v⟩⟩
  let p := LinearMap.fst ℝ ℝ (Space d)
  choose A hA using fun σ : G => hAct σ.val σ.property
  let l : Homogeneous d →ₗ[ℝ] ℝ := ∑ τ : G, p.comp (A τ)
  have hp (i : ι) : 0 < (w i).1 := by
    obtain ⟨t, ht, he⟩ := hw i
    rw [he]
    simpa [v, lift] using ht
  have hl (i : ι) : l (w i) = ∑ τ : G, (w (τ.val i)).1 := by
    simp [l, p, LinearMap.sum_apply, hA]
  have hlw (i : ι) : 0 < l (w i) := by
    rw [hl]
    exact Finset.sum_pos (fun τ _ => hp (τ.val i)) Finset.univ_nonempty
  have hli (σ : G) (i : ι) : l (w (σ.val i)) = l (w i) := by
    rw [hl, hl]
    exact (oma_shift σ).sum_comp (fun τ => (w (τ.val i)).1)
  have hlv (i : ι) : 0 < l (v i) := by
    obtain ⟨t, ht, he⟩ := hw i
    have hh := hlw i
    rw [he, map_smul, smul_eq_mul] at hh
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hn)) hh
  have hlP (x : Space d) (hx : x ∈ P) : 0 < l (lift x) := by
    rw [← hHull] at hx
    exact convexHull_min (fun y hy => hlv ⟨y, hy⟩) (oma_positive_convex l) hx
  let u (i : ι) := (l (w i))⁻¹ • w i
  have hlu (i : ι) : l (u i) = 1 := by
    simp [u, smul_eq_mul, (hlw i).ne']
  have hAu (σ : G) (i : ι) : A σ (u i) = u (σ.val i) := by
    simp only [u, map_smul, hA, hli σ i]
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  let c : Homogeneous d := n⁻¹ • ∑ i : ι, u i
  have hc : l c = 1 := by
    simp only [c, map_smul, map_sum, hlu, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn.ne'
  have hpc : 0 < c.1 := by
    change 0 < p c
    simp only [c, map_smul, map_sum, smul_eq_mul]
    refine mul_pos (inv_pos.mpr hn) (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty)
    change 0 < (l (w i))⁻¹ * (w i).1
    exact mul_pos (inv_pos.mpr (hlw i)) (hp i)
  have hAc (σ : G) : A σ c = c := by
    simp only [c, map_smul, map_sum, hAu]
    rw [Equiv.sum_comp σ.val u]
  obtain ⟨T, hT, hTc⟩ := oma_chart l c hc hpc.ne'
  refine ⟨T, fun x hx => (hT _).symm ▸ hlP x hx, fun σ => ?_⟩
  let z (i : ι) := project (T (v i))
  change ProjectiveAction z σ ↔ LinearAction z σ
  refine ⟨?_, oma_linear_projective z σ⟩
  have hvT (i : ι) : T (v i) = l (v i) • lift (z i) := by
    rw [← hT (v i)]
    exact (oma_lift_project (T (v i)) ((hT _).trans_ne (hlv i).ne')).symm
  have huT (i : ι) : T (u i) = lift (z i) := by
    obtain ⟨t, ht, he⟩ := hw i
    have hh : l (w i) = t * l (v i) := by rw [he, map_smul, smul_eq_mul]
    have hTw : T (w i) = t • (l (v i) • lift (z i)) := by rw [he, map_smul, hvT]
    simp only [u, map_smul, hTw, smul_smul]
    rw [← hh, inv_mul_cancel₀ (hlw i).ne', one_smul]
  rintro ⟨g, hg⟩
  choose a ha he using hg
  have hσ : oma_good v σ := by
    refine ⟨(T.trans g).trans T.symm, fun i => Real.log (l (v i) * a i * (l (v (σ i)))⁻¹), ?_⟩
    intro i
    have hpos := mul_pos (mul_pos (hlv i) (ha i)) (inv_pos.mpr (hlv (σ i)))
    change T.symm (g (T (v i))) = _
    apply T.injective
    rw [Real.exp_log hpos, LinearEquiv.apply_symm_apply, map_smul, hvT (σ i), hvT i, map_smul, he]
    simp only [smul_smul]
    congr 1
    field_simp [(hlv (σ i)).ne']
  let S : G := ⟨σ, hσ⟩
  let C := T.toLinearMap.comp ((A S).comp T.symm.toLinearMap)
  have hC (i : ι) : C (lift (z i)) = lift (z (σ i)) := by
    rw [← huT i, ← huT (σ i)]
    simp [C, show A S (u i) = u (σ i) from hAu S i]
  have hC0 : C (1, 0) = (1, 0) := by
    rw [← hTc]
    simp [C, hAc]
  let D := (LinearMap.snd ℝ ℝ (Space d)).comp (C.comp (LinearMap.inr ℝ ℝ (Space d)))
  have hD (i : ι) : D (z i) = z (σ i) := by
    change (C (0, z i)).2 = _
    have hh : (0, z i) = lift (z i) - (1, 0) := by simp [lift]
    rw [hh, map_sub, hC, hC0]
    simp [lift]
  exact oma_extend z σ D hD
