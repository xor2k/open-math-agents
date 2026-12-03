import OMAStatements.S_mo_80373

open OMA.S_mo_80373
open Set

namespace OMA.Mo80373

lemma contDiff_nat_succ_iff_deriv {n : ℕ} {f : ℝ → ℝ} :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f ↔
      Differentiable ℝ f ∧ ContDiff ℝ (n : WithTop ℕ∞) (deriv f) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  simp

lemma contDiff_const_mul_iff {m : WithTop ℕ∞} {c : ℝ} {f : ℝ → ℝ} (hc : c ≠ 0) :
    ContDiff ℝ m (fun x => c * f x) ↔ ContDiff ℝ m f := by
  constructor
  · intro h
    have h' : ContDiff ℝ m (fun x => c⁻¹ * (c * f x)) := contDiff_const.mul h
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h'
  · intro h
    exact contDiff_const.mul h

lemma positivePower_right (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * x ^ n) (Ici 0) x := by
  have hp : HasDerivWithinAt (fun y : ℝ => y ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * x ^ n) (Ici 0) x :=
    hasDerivWithinAt_pow (n + 1) x
  refine hp.congr_of_mem (fun y hy => ?_) hx
  rw [max_eq_left (show 0 ≤ y from hy)]

lemma positivePower_left (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 1)) 0 (Iic 0) x := by
  have hz : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
  refine (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr_of_mem (fun y hy => ?_) hx
  rw [max_eq_right (show y ≤ 0 from hy), hz]

lemma positivePower_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (n + 2))
      (((n + 2 : ℕ) : ℝ) * (max x 0) ^ (n + 1)) x := by
  have hz : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hl := (positivePower_left (n + 1) hx.le).hasDerivAt (Iic_mem_nhds hx)
    simpa only [max_eq_right hx.le, hz, mul_zero] using hl
  · have hr : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 2))
        0 (Ici 0) 0 := by
      simpa only [hz, mul_zero] using (positivePower_right (n + 1) (x := 0) le_rfl)
    have hu := hr.union (positivePower_left (n + 1) (x := 0) le_rfl)
    have hcover : Ici (0 : ℝ) ∪ Iic 0 = univ := by
      ext y
      simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
      exact le_total 0 y
    rw [hcover, hasDerivWithinAt_univ] at hu
    simpa only [max_self, hz, mul_zero] using hu
  · have hr := (positivePower_right (n + 1) hx.le).hasDerivAt (Ici_mem_nhds hx)
    simpa only [max_eq_left hx.le] using hr

lemma positivePower_regular (n : ℕ) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun x : ℝ => (max x 0) ^ (n + 1)) ∧
      ¬ ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun x : ℝ => (max x 0) ^ (n + 1)) := by
  induction n with
  | zero =>
    constructor
    · rw [Nat.cast_zero]
      exact contDiff_zero.mpr ((continuous_id.max continuous_const).pow 1)
    · intro h
      have hd := ((contDiff_nat_succ_iff_deriv (n := 0)).mp h).1 (0 : ℝ)
      have hr : HasDerivWithinAt (fun x : ℝ => (max x 0) ^ (0 + 1 : ℕ))
          1 (Ici 0) 0 := by
        simpa using (positivePower_right 0 (x := 0) le_rfl)
      have hl := positivePower_left 0 (x := 0) le_rfl
      have hright := uniqueDiffWithinAt_Ici (0 : ℝ)
      have hleft := uniqueDiffWithinAt_Iic (0 : ℝ)
      have e₁ := (hr.derivWithin hright).symm.trans (hd.derivWithin hright)
      have e₀ := (hl.derivWithin hleft).symm.trans (hd.derivWithin hleft)
      exact one_ne_zero (e₁.trans e₀.symm)
  | succ n ih =>
    have hderiv : deriv (fun x : ℝ => (max x 0) ^ (n + 2)) =
        (fun x : ℝ => ((n + 2 : ℕ) : ℝ) * (max x 0) ^ (n + 1)) :=
      deriv_eq (positivePower_hasDerivAt n)
    have hc : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    constructor
    · apply (contDiff_nat_succ_iff_deriv (n := n)).mpr
      refine ⟨fun x => (positivePower_hasDerivAt n x).differentiableAt, ?_⟩
      rw [hderiv]
      exact (contDiff_const_mul_iff hc).mpr ih.1
    · intro h
      have hd := ((contDiff_nat_succ_iff_deriv (n := n + 1)).mp h).2
      rw [hderiv] at hd
      exact ih.2 ((contDiff_const_mul_iff hc).mp hd)

end OMA.Mo80373

open OMA.Mo80373

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_80373.main := by
  constructor
  · intro n k ε hε X φ hzero hODE hφ
    let E := Fin n → ℝ
    let U : Set (ℝ × E) := Ioo (-ε) ε ×ˢ univ
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hmem (x : E) : ((0 : ℝ), x) ∈ U := ⟨h0, mem_univ x⟩
    have hsucc : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry φ) U := by
      simpa only [Nat.cast_add, Nat.cast_one] using hφ
    obtain ⟨hdiff, _, hD⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hsucc
    have hslice : ContDiff ℝ (k : WithTop ℕ∞) (fun x : E => ((0 : ℝ), x)) :=
      (contDiff_prod_iff _).mpr ⟨contDiff_const, contDiff_id⟩
    have hsliceD : ContDiff ℝ (k : WithTop ℕ∞)
        (fun x : E => fderiv ℝ (Function.uncurry φ) (0, x)) :=
      hD.comp_contDiff hslice hmem
    have hv : ContDiff ℝ (k : WithTop ℕ∞) (fun _ : E => ((1 : ℝ), (0 : E))) :=
      contDiff_const
    have heq : X = (fun x : E => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0)) := by
      funext x
      have hpath : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
      have hat := ((hdiff _ (hmem x)).differentiableAt (hU.mem_nhds (hmem x))).hasFDerivAt
      have hchain := hat.comp_hasDerivAt (0 : ℝ) hpath
      have hx := hODE 0 h0 x
      rw [hzero x] at hx
      exact hx.unique hchain
    rw [heq]
    exact hsliceD.clm_apply hv
  · intro k
    let c : ℝ := ((k + 2 : ℕ) : ℝ)
    let h : ℝ → ℝ := fun x => x + (max x 0) ^ (k + 2)
    let D : ℝ → ℝ := fun x => 1 + c * (max x 0) ^ (k + 1)
    let X : ℝ → ℝ := fun x => (D x)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have hDne (x : ℝ) : D x ≠ 0 := by
      have hp : 0 ≤ (max x 0) ^ (k + 1) := pow_nonneg (le_max_right x 0) _
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le hp))
    have hh : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h :=
      contDiff_id.add (positivePower_regular (k + 1)).1
    have hmono : StrictMono h := by
      intro x y hxy
      change x + (max x 0) ^ (k + 2) < y + (max y 0) ^ (k + 2)
      exact add_lt_add_of_lt_of_le hxy
        (pow_le_pow_left₀ (le_max_right x 0) (max_le_max hxy.le le_rfl) _)
    have hsurj : Function.Surjective h := by
      intro y
      have hab : min y 0 ≤ max y 0 := (min_le_left y 0).trans (le_max_left y 0)
      have hlo : h (min y 0) ≤ y := by
        have hz : (0 : ℝ) ^ (k + 2) = 0 := zero_pow (Nat.succ_ne_zero (k + 1))
        simpa only [h, max_eq_right (min_le_right y 0), hz, add_zero] using
          (min_le_left y 0)
      have hhi : y ≤ h (max y 0) :=
        (le_max_left y 0).trans
          (le_add_of_nonneg_right (pow_nonneg (le_max_right (max y 0) 0) _))
      have hy : y ∈ h '' Icc (min y 0) (max y 0) :=
        intermediate_value_Icc hab hh.continuous.continuousOn ⟨hlo, hhi⟩
      obtain ⟨x, _, hxy⟩ := hy
      exact ⟨x, hxy⟩
    let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hmono hsurj
    let H : ℝ ≃ₜ ℝ := e.toHomeomorph
    have hH : (H : ℝ → ℝ) = h := calc
      (H : ℝ → ℝ) = (e : ℝ → ℝ) := OrderIso.coe_toHomeomorph e
      _ = h := StrictMono.coe_orderIsoOfSurjective h hmono hsurj
    have hHdiff : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (H : ℝ → ℝ) := by
      rw [hH]
      exact hh
    have hHderiv (x : ℝ) : HasDerivAt (H : ℝ → ℝ) (D x) x := by
      rw [hH]
      exact (hasDerivAt_id x).add (positivePower_hasDerivAt k x)
    have hInvDiff : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (H.symm : ℝ → ℝ) :=
      H.contDiff_symm_deriv hDne hHderiv hHdiff
    have hInvDeriv (y : ℝ) : HasDerivAt (H.symm : ℝ → ℝ) (X (H.symm y)) y :=
      HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt
        (hHderiv (H.symm y)) (hDne (H.symm y))
        (Filter.Eventually.of_forall fun z => H.apply_symm_apply z)
    have hk := positivePower_regular k
    have hDdiff : ContDiff ℝ (k : WithTop ℕ∞) D :=
      contDiff_const.add ((contDiff_const_mul_iff hc.ne').mpr hk.1)
    have hXdiff : ContDiff ℝ (k : WithTop ℕ∞) X := hDdiff.fun_inv hDne
    let φ : ℝ → ℝ → ℝ := fun t x => H.symm (H x + t)
    refine ⟨X, φ, ?_, ?_, ?_, ?_, hXdiff, ?_⟩
    · intro x
      change H.symm (H x + 0) = x
      rw [add_zero, H.symm_apply_apply]
    · intro s t x
      change H.symm (H (H.symm (H x + t)) + s) = H.symm (H x + (s + t))
      rw [H.apply_symm_apply]
      apply congrArg (fun y : ℝ => H.symm y)
      ring
    · intro t x
      have ht : HasDerivAt (fun s : ℝ => H x + s) 1 t :=
        (hasDerivAt_id t).const_add (H x)
      have hchain := (hInvDeriv (H x + t)).comp t ht
      simp only [Function.comp_def, mul_one] at hchain
      change HasDerivAt (fun s : ℝ => H.symm (H x + s)) (X (H.symm (H x + t))) t
      with_unfolding_all exact hchain
    · have hAdd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun p : ℝ × ℝ => H p.2 + p.1) :=
        (hHdiff.comp contDiff_snd).add contDiff_fst
      exact hInvDiff.comp hAdd
    · intro hX
      have hInvX : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => (X x)⁻¹) :=
        hX.fun_inv (fun x => inv_ne_zero (hDne x))
      have hDhigh : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) D := by
        simpa only [X, inv_inv] using hInvX
      have hscaled : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun x => D x - 1) :=
        hDhigh.sub contDiff_const
      have hsub : (fun x => D x - 1) = (fun x : ℝ => c * (max x 0) ^ (k + 1)) := by
        funext x
        dsimp [D]
        ring
      rw [hsub] at hscaled
      exact hk.2 ((contDiff_const_mul_iff hc.ne').mp hscaled)
