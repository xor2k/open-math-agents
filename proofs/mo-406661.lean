import OMAStatements.S_mo_406661
open OMA.S_mo_406661

universe u v

lemma oma406661_unit_inner {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : UnitVec H) :
    ‖inner ℂ x.val y.val‖ = 1 ↔ ∃ a : ℂ, a ≠ 0 ∧ y.val = a • x.val := by
  have hx : x.val ≠ 0 := by
    intro h
    simpa [h] using x.property
  have hy : y.val ≠ 0 := by
    intro h
    simpa [h] using y.property
  simpa only [x.property, y.property, one_mul] using
    (norm_inner_eq_norm_iff (𝕜 := ℂ) hx hy)

lemma oma406661_phase {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y z : UnitVec H) (h : ‖inner ℂ x.val y.val‖ = 1) :
    ‖inner ℂ z.val y.val‖ = ‖inner ℂ z.val x.val‖ := by
  obtain ⟨a, _, ha⟩ := (oma406661_unit_inner x y).mp h
  have hnorm := congrArg (fun q : H => ‖q‖) ha
  have ha1 : ‖a‖ = 1 := by simpa [norm_smul, x.property, y.property] using hnorm.symm
  rw [ha, inner_smul_right, norm_mul, ha1, one_mul]

lemma oma406661_laws {X : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : X → X → ℝ} {p : UnitVec H → X} (hp : Represents f p) : RayLaws f := by
  obtain ⟨hs, hi, he⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [hi]
    exact ⟨norm_nonneg _, by simpa only [x.property, y.property, one_mul] using
      (norm_inner_le_norm (𝕜 := ℂ) x.val y.val)⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [hi, hi]
    exact norm_inner_symm x.val y.val
  · intro x y
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [hi, oma406661_unit_inner, he]
  · intro x y hxy a b ha hb hab
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    have hxy0 : inner ℂ x.val y.val = 0 := norm_eq_zero.mp ((hi x y).symm.trans hxy)
    have hyx0 : inner ℂ y.val x.val = 0 := by
      rw [← inner_conj_symm, hxy0, map_zero]
    let s : H := (a : ℂ) • x.val + (b : ℂ) • y.val
    have hs1 : ‖s‖ = 1 := by
      have hh : inner ℂ ((a : ℂ) • x.val) ((b : ℂ) • y.val) = 0 := by
        simp [hxy0]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hh
      change ‖s‖ * ‖s‖ = _ at h
      rw [norm_smul, norm_smul, x.property, y.property, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha.1, abs_of_nonneg hb.1] at h
      nlinarith [norm_nonneg s]
    let z : UnitVec H := ⟨s, hs1⟩
    refine ⟨p z, ?_, ?_⟩
    · rw [hi]
      change ‖inner ℂ x.val s‖ = a
      simp [s, x.property, hxy0, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ha.1]
    · rw [hi]
      change ‖inner ℂ y.val s‖ = b
      simp [s, y.property, hyx0, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hb.1]

lemma oma406661_lp_norm {I : Type u} (d : lp (fun _ : I => ℂ) 2) :
    ‖d‖ ^ 2 = ∑' i, ‖d i‖ ^ 2 := by
  simpa [Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) d)

lemma oma406661_lp_inner {I : Type u} (d e : lp (fun _ : I => ℂ) 2) :
    inner ℂ d e = ∑' i, star (d i) * e i := by
  rw [lp.inner_eq_tsum]
  congr 1
  funext i
  exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  classical
  intro X f
  constructor
  · rintro ⟨hsep, I, basis, c, hc, hmem, hprod, hcover⟩
    let H := lp (fun _ : I => ℂ) 2
    let vec (x : X) : UnitVec H := ⟨⟨c x, (hmem x).1⟩, by
      have h := oma406661_lp_norm (⟨c x, (hmem x).1⟩ : H)
      change ‖(⟨c x, (hmem x).1⟩ : H)‖ ^ 2 = ∑' i, ‖c x i‖ ^ 2 at h
      have h1 := h.trans (hmem x).2
      nlinarith [norm_nonneg (⟨c x, (hmem x).1⟩ : H)]⟩
    have hv (x y : X) : f x y = ‖inner ℂ (vec x).val (vec y).val‖ := by
      rw [oma406661_lp_inner]
      exact hprod x y
    have hpick (w : UnitVec H) : ∃ x, ‖inner ℂ (vec x).val w.val‖ = 1 := by
      have hn := (oma406661_lp_norm w.val).symm
      rw [w.property, one_pow] at hn
      obtain ⟨x, hx⟩ := hcover _ w.val.property hn
      exact ⟨x, by rw [oma406661_lp_inner]; exact hx⟩
    let p (w : UnitVec H) : X := Classical.choose (hpick w)
    have hp1 (w : UnitVec H) : ‖inner ℂ (vec (p w)).val w.val‖ = 1 :=
      Classical.choose_spec (hpick w)
    have hrep : Represents f p := by
      have hpair (x y : UnitVec H) : f (p x) (p y) = ‖inner ℂ x.val y.val‖ := by
        calc
          f (p x) (p y) = ‖inner ℂ (vec (p x)).val (vec (p y)).val‖ := hv _ _
          _ = ‖inner ℂ (vec (p x)).val y.val‖ :=
            (oma406661_phase _ _ _ (hp1 y)).symm
          _ = ‖inner ℂ y.val (vec (p x)).val‖ := norm_inner_symm _ _
          _ = ‖inner ℂ y.val x.val‖ := (oma406661_phase _ _ _ (hp1 x)).symm
          _ = ‖inner ℂ x.val y.val‖ := norm_inner_symm _ _
      refine ⟨?_, hpair, ?_⟩
      · intro x
        refine ⟨vec x, (hsep _ _).mp ?_⟩
        rw [hv]
        exact hp1 (vec x)
      · intro x y
        rw [← oma406661_unit_inner, ← hpair, hsep]
    exact ⟨H, inferInstance, inferInstance, inferInstance, p, hrep, oma406661_laws hrep⟩
  · rintro ⟨H, hN, hI, hC, p, hp, hl⟩
    letI := hN
    letI := hI
    letI := hC
    refine ⟨hl.2.2.1, ?_⟩
    obtain ⟨s, B, _⟩ := exists_hilbertBasis ℂ H
    obtain ⟨hs, hi, _⟩ := hp
    let vec (x : X) : UnitVec H := Classical.choose (hs x)
    have hv (x : X) : p (vec x) = x := Classical.choose_spec (hs x)
    let basis (i : s) : X := p ⟨B i, B.orthonormal.norm_eq_one i⟩
    let c (x : X) (i : s) : ℂ := B.repr (vec x).val i
    have hrepr (x : X) : ‖B.repr (vec x).val‖ = 1 := by
      rw [B.repr.norm_map, (vec x).property]
    refine ⟨s, basis, c, ?_, ?_, ?_, ?_⟩
    · intro x i
      rw [← hv x, hi]
      change ‖B.repr (vec (p (vec x))).val i‖ = ‖inner ℂ (B i) (vec x).val‖
      rw [hv, B.repr_apply_apply]
    · intro x
      refine ⟨lp.memℓp _, ?_⟩
      simpa only [hrepr, one_pow, c] using (oma406661_lp_norm (B.repr (vec x).val)).symm
    · intro x y
      calc
        f x y = ‖inner ℂ (vec x).val (vec y).val‖ := by simpa only [hv] using hi (vec x) (vec y)
        _ = ‖inner ℂ (B.repr (vec x).val) (B.repr (vec y).val)‖ := by
          rw [B.repr.inner_map_map]
        _ = _ := by rw [oma406661_lp_inner]
    · intro d hd hn
      let w : lp (fun _ : s => ℂ) 2 := ⟨d, hd⟩
      have hw : ‖w‖ = 1 := by
        have h := oma406661_lp_norm w
        change ‖w‖ ^ 2 = ∑' i, ‖d i‖ ^ 2 at h
        rw [hn] at h
        nlinarith [norm_nonneg w]
      let z : UnitVec H := ⟨B.repr.symm w, by rw [B.repr.symm.norm_map, hw]⟩
      refine ⟨p z, ?_⟩
      change ‖∑' i, star (B.repr (vec (p z)).val i) * w i‖ = 1
      rw [← oma406661_lp_inner]
      have heq : B.repr z.val = w := B.repr.apply_symm_apply w
      rw [← heq, B.repr.inner_map_map, ← hi, hv]
      exact (hl.2.2.1 _ _).mpr rfl
