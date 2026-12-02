import OMAStatements.S_mo_250944

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_250944.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ E
    constructor
    · rintro ⟨x, hx, hnorm⟩
      let L : Submodule ℝ X := Submodule.span ℝ {x}
      let F := E ⊔ L
      have hEF : E ≤ F := le_sup_left
      have hLF : L ≤ F := le_sup_right
      have hxL : x ∈ L := Submodule.mem_span_singleton_self x
      have hFE : F ≠ E := fun h => hx (h ▸ hLF hxL)
      let S := E.subtype.coprod L.subtype
      have hS : Function.Injective S := by
        change Function.Injective (E.subtype.coprod L.subtype)
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
          Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
        rw [Submodule.range_subtype, Submodule.range_subtype]
        exact Submodule.disjoint_span_singleton_of_notMem hx
      let A : E × L →ₗ[ℝ] F :=
        S.codRestrict F fun p => F.add_mem (hEF p.1.property) (hLF p.2.property)
      have hA : Function.Bijective A := by
        constructor
        · intro p q hpq
          exact hS (congrArg Subtype.val hpq)
        · intro z
          obtain ⟨y, w, hw⟩ := Submodule.mem_sup'.mp z.property
          exact ⟨(y, w), Subtype.ext hw⟩
      let e := LinearEquiv.ofBijective A hA
      let P : F →ₗ[ℝ] E := (LinearMap.fst ℝ E L).comp e.symm.toLinearMap
      refine ⟨F, hEF, hFE, P, ?_, ?_⟩
      · intro y
        have h : e.symm (Submodule.inclusion hEF y) = (y, 0) := by
          apply e.injective
          rw [e.apply_symm_apply]
          apply Subtype.ext
          change (y : X) = (y : X) + 0
          exact (add_zero _).symm
        change (e.symm (Submodule.inclusion hEF y)).1 = y
        rw [h]
      · intro z
        let p := e.symm z
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp p.2.property
        have hz : (p.1 : X) + (p.2 : X) = (z : X) :=
          congrArg Subtype.val (e.apply_symm_apply z)
        change ‖(p.1 : X)‖ ≤ ‖(z : X)‖
        rw [← hz, ← ha]
        exact hnorm p.1 p.1.property a
    · rintro ⟨F, hEF, hFE, P, hP, hnorm⟩
      obtain ⟨u, hu, huE⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hEF hFE.symm)
      let w : F := ⟨u, hu⟩
      let x : F := w - Submodule.inclusion hEF (P w)
      have hPx : P x = 0 := by simp [x, hP]
      have hx : (x : X) ∉ E := by
        intro hxE
        apply huE
        have h : (x : X) + (P w : X) = u := sub_add_cancel _ _
        rw [← h]
        exact E.add_mem hxE (P w).property
      refine ⟨x, hx, ?_⟩
      intro y hy a
      let v := Submodule.inclusion hEF ⟨y, hy⟩ + a • x
      have hv : P v = ⟨y, hy⟩ := by simp [v, hP, hPx]
      have h := hnorm v
      rw [hv] at h
      exact h
  · intro X _ _ E _ hE
    obtain ⟨u, _, hu⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hE)
    -- adapted from `kazhdan_power_bounds` in proofs/Green100.green_100.variants.operator_norm.R2.H2.lean
    obtain ⟨w, hw, x, hx, hux⟩ := E.exists_add_mem_mem_orthogonal u
    refine ⟨x, fun hxE => hu (hux ▸ E.add_mem hw hxE), ?_⟩
    intro y hy a
    have horth : inner ℝ y (a • x) = 0 := (Eᗮ).smul_mem a hx y hy
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (a • x) horth
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pow_two, pow_two, hpyth]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · rintro ⟨x, hx, hnorm⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    let y : Fin 3 → ℝ := fun j => (if j = i then 3 else 0) - 1
    have hsum : ∑ j, y j = 0 := by
      norm_num [y, Finset.sum_sub_distrib]
    have hlarge : 2 ≤ ‖y‖ := by
      have h := norm_le_pi_norm y i
      norm_num [y, Real.norm_eq_abs] at h
      exact h
    let δ : ℝ := (‖x‖ + 1)⁻¹
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let a : ℝ := if 0 < x i then -δ else δ
    have habs : |a| = δ := by
      by_cases h : 0 < x i <;> simp [a, h, abs_of_pos hδ]
    have hsmall (j : Fin 3) : |a * x j| < 1 := by
      rw [abs_mul, habs]
      have hj := norm_le_pi_norm x j
      rw [Real.norm_eq_abs] at hj
      dsimp [δ]
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]
      linarith
    have hneg : a * x i < 0 := by
      by_cases h : 0 < x i
      · simpa only [a, if_pos h] using mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) h
      · have hxi : x i < 0 := lt_of_le_of_ne (le_of_not_gt h) hi
        simpa only [a, if_neg h] using mul_neg_of_pos_of_neg hδ hxi
    have hdecrease : ‖y + a • x‖ < 2 := by
      apply (pi_norm_lt_iff (by norm_num)).mpr
      intro j
      change ‖y j + a * x j‖ < 2
      rw [Real.norm_eq_abs, abs_lt]
      have hj := abs_lt.mp (hsmall j)
      by_cases hji : j = i
      · subst j
        have hyi : y i = 2 := by norm_num [y]
        rw [hyi]
        constructor <;> linarith
      · have hyj : y j = -1 := by simp [y, hji]
        rw [hyj]
        constructor <;> linarith
    exact (not_lt_of_ge (hlarge.trans (hnorm y hsum a))) hdecrease
