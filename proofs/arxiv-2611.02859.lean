import OMAStatements.S_arxiv_2611_02859
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hbound hS hnonneg heq
  have hS0 : S 0 = 0 := by simpa using heq 0 le_rfl
  -- Near zero the logarithmic bound also dominates the linear bound.
  obtain ⟨K, δ, hK, hδ, hδle, hsmall⟩ :
      ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ Real.exp (-1) ∧
        ∀ v, 0 < v → v ≤ δ → g v ≤ K * v * (-Real.log v) := by
    rcases hbound with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
    · refine ⟨max M 0, Real.exp (-1), le_max_right _ _, Real.exp_pos _, le_rfl, ?_⟩
      intro v hv hve
      have hlog : Real.log v ≤ -1 := by
        simpa only [Real.log_exp] using Real.log_le_log hv hve
      calc
        g v ≤ M * v := hM v hv.le
        _ ≤ max M 0 * v := mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le
        _ ≤ max M 0 * v * (-Real.log v) :=
          le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) hv.le) (by linarith)
    · refine ⟨max C 0, min v₀ (Real.exp (-1)), le_max_right _ _,
        lt_min hv₀ (Real.exp_pos _), min_le_right _ _, ?_⟩
      intro v hv hve
      have hlog : Real.log v ≤ -1 := by
        simpa only [Real.log_exp] using Real.log_le_log hv (hve.trans (min_le_right _ _))
      calc
        g v ≤ C * v * Real.log (1 / v) := hC v hv (hve.trans (min_le_left _ _))
        _ = C * v * (-Real.log v) := by rw [one_div, Real.log_inv]
        _ ≤ max C 0 * v * (-Real.log v) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le) (by linarith)
  -- Extend the integrand continuously across the left endpoint.
  let f : ℝ → ℝ := fun x => g (S (max x 0))
  have hm : MapsTo (fun x : ℝ => max x 0) univ (Ici 0) :=
    fun x _ => le_max_right x 0
  have hf : Continuous f := continuousOn_univ.mp <|
    (hg.comp hS (fun x hx => hnonneg x hx)).comp
      (continuous_id.max continuous_const).continuousOn hm
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt S (g (S x)) x := by
    have h := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
    rw [show f x = g (S x) from congrArg (g ∘ S) (max_eq_left hx.le)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change 0 < y at hy
    rw [heq y hy.le]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hy.le]
    intro r hr
    exact congrArg (g ∘ S) (max_eq_left hr.1).symm
  intro t ht
  by_contra ht0
  -- If S(t) is positive, take the last zero before t.
  let zeros := Icc 0 t ∩ S ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed zeros :=
    (hS.mono (fun _ hx => hx.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hcompact : IsCompact zeros :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨a, ha, hagreatest⟩ := hcompact.exists_isGreatest
    (show zeros.Nonempty from ⟨0, ⟨le_rfl, ht⟩, hS0⟩)
  have ha0 : 0 ≤ a := ha.1.1
  have hSa : S a = 0 := ha.2
  have hat : a < t := lt_of_le_of_ne ha.1.2 (fun h => ht0 (h ▸ hSa))
  have hpos (x : ℝ) (hx : x ∈ Ioc a t) : 0 < S x :=
    lt_of_le_of_ne (hnonneg x (ha0.trans hx.1.le)) (fun he =>
      hx.1.not_ge (hagreatest ⟨⟨ha0.trans hx.1.le, hx.2⟩, he.symm⟩))
  have hnear : S ⁻¹' Iio δ ∈ 𝓝[≥] a :=
    ((hS a ha0).mono (Ici_subset_Ici.mpr ha0)) (Iio_mem_nhds (hSa ▸ hδ))
  obtain ⟨c, hac, hc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hnear
  let b := min c t
  have hab : a < b := lt_min hac hat
  have hbt : b ≤ t := min_le_right _ _
  have hSb (x : ℝ) (hx : x ∈ Ioc a b) : 0 < S x ∧ S x < δ :=
    ⟨hpos x ⟨hx.1, hx.2.trans hbt⟩, hc ⟨hx.1.le, hx.2.trans (min_le_left _ _)⟩⟩
  -- The logarithm of S multiplied by the integrating factor is nonincreasing.
  let W : ℝ → ℝ := fun x => Real.exp (K * x) * Real.log (S x)
  have hW (x : ℝ) (hx : x ∈ Ioc a b) :
      HasDerivAt W (Real.exp (K * x) * (K * Real.log (S x) + g (S x) / S x)) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (K * y)) (Real.exp (K * x) * K) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul K).exp
    rw [mul_add, ← mul_assoc]
    exact he.mul ((hderiv x (ha0.trans_lt hx.1)).log (hSb x hx).1.ne')
  have hanti : AntitoneOn W (Ioc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc a b)
    · exact fun x hx => (hW x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hW x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hs := hSb x (interior_subset hx)
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hle : g (S x) / S x ≤ -(K * Real.log (S x)) := by
        apply (div_le_iff₀ hs.1).mpr
        calc
          g (S x) ≤ K * S x * (-Real.log (S x)) := hsmall _ hs.1 hs.2.le
          _ = -(K * Real.log (S x)) * S x := by ring
      linarith
  -- Antitonicity gives a positive lower bound for S all the way back to a.
  have hlower : Ioc a b ⊆ Icc a b ∩ S ⁻¹' Ici (Real.exp (W b)) := by
    intro x hx
    refine ⟨⟨hx.1.le, hx.2⟩, ?_⟩
    have hlog : Real.log (S x) ≤ -1 := by
      simpa only [Real.log_exp] using
        Real.log_le_log (hSb x hx).1 ((hSb x hx).2.le.trans hδle)
    have hexp : 1 ≤ Real.exp (K * x) := Real.one_le_exp_iff.mpr
      (mul_nonneg hK (ha0.trans hx.1.le))
    have hwle : W x ≤ Real.log (S x) := by
      dsimp [W]
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp (show Real.log (S x) ≤ 0 by linarith)
    have hlogle := (hanti hx ⟨hab, le_rfl⟩ hx.2).trans hwle
    change Real.exp (W b) ≤ S x
    simpa only [Real.exp_log (hSb x hx).1] using Real.exp_le_exp.mpr hlogle
  have hlimitClosed : IsClosed (Icc a b ∩ S ⁻¹' Ici (Real.exp (W b))) :=
    (hS.mono (fun _ hx => ha0.trans hx.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have halimit := closure_minimal hlower hlimitClosed (show a ∈ closure (Ioc a b) by
    rw [closure_Ioc hab.ne]
    exact ⟨le_rfl, hab.le⟩)
  have hz : Real.exp (W b) ≤ S a := halimit.2
  rw [hSa] at hz
  exact (Real.exp_pos _).not_ge hz
