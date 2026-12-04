import OMAStatements.S_mo_340268
open OMA.S_mo_340268

private lemma q_continuous (m : ℕ) : Continuous (q m) := by
  unfold q
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

private noncomputable def hemisphere (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) (x : B m) : C m :=
  ⟨(x.val, s * Real.sqrt (1 - q m x.val)), by
    change q m x.val + (s * Real.sqrt (1 - q m x.val)) ^ 2 = 1
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (sub_nonneg.mpr x.property)]
    ring⟩

private lemma hemisphere_continuous (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) :
    Continuous (hemisphere m s hs) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub ((q_continuous m).comp continuous_subtype_val))))

private lemma hemisphere_injective (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1) :
    Function.Injective (hemisphere m s hs) := by
  intro x y heq
  apply Subtype.ext
  exact congrArg (fun p : C m => p.val.1) heq

private lemma hemisphere_equator (m : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (x : B m) (hx : q m x.val = 1) :
    (hemisphere m s hs x).val = (x.val, 0) := by
  change (x.val, s * Real.sqrt (1 - q m x.val)) = (x.val, 0)
  rw [hx, sub_self, Real.sqrt_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  let f := hemisphere m 1 (by norm_num)
  let g := hemisphere m (-1) (by norm_num)
  refine ⟨f, g, hemisphere_continuous _ _ _, hemisphere_injective _ _ _,
    hemisphere_continuous _ _ _, hemisphere_injective _ _ _, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    exact (hemisphere_equator _ _ _ x hx).trans (hemisphere_equator _ _ _ x hx).symm
  · rintro ⟨H, hH, hinj, hstart, hend, hfix⟩
    have hz : q m (0 : Fin (m + 1) → ℝ) = 0 := by simp [q]
    let z : B m := ⟨0, by rw [hz]; norm_num⟩
    let h : ℝ → ℝ := fun t => -(H t z).val.2
    have hh : Continuous h := by
      exact (continuous_snd.comp (continuous_subtype_val.comp
        (hH.comp (continuous_id.prodMk continuous_const)))).neg
    have h0 : h 0 ≤ 0 := by
      change -(H 0 z).val.2 ≤ 0
      rw [hstart]
      change -(1 * Real.sqrt (1 - q m z.val)) ≤ 0
      rw [one_mul]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    have hr : H 1 z ∈ Set.range g := by
      rw [← hend]
      exact ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := hr
    have h1 : 0 ≤ h 1 := by
      change 0 ≤ -(H 1 z).val.2
      rw [← hy]
      change 0 ≤ -(-1 * Real.sqrt (1 - q m y.val))
      rw [neg_one_mul, neg_neg]
      exact Real.sqrt_nonneg _
    obtain ⟨t, ht, hzero⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hh.continuousOn
        (show 0 ∈ Set.Icc (h 0) (h 1) from ⟨h0, h1⟩)
    have hheight : (H t z).val.2 = 0 := neg_eq_zero.mp hzero
    have hq : q m (H t z).val.1 = 1 := by
      have hp := (H t z).property
      change q m (H t z).val.1 + (H t z).val.2 ^ 2 = 1 at hp
      simp [hheight] at hp
      exact hp
    let x : B m := ⟨(H t z).val.1, hq.le⟩
    have hx : q m x.val = 1 := hq
    have heq : H t z = H t x := by
      rw [hfix t ht x hx]
      apply Subtype.ext
      rw [show f x = hemisphere m 1 (by norm_num) x from rfl,
        hemisphere_equator m 1 _ x hx]
      exact Prod.ext rfl hheight
    have hzx : z = x := hinj t ht heq
    have : q m z.val = 1 := hzx ▸ hx
    change q m (0 : Fin (m + 1) → ℝ) = 1 at this
    rw [hz] at this
    norm_num at this
