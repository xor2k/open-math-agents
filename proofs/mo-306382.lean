import OMAStatements.S_mo_306382
open OMA.S_mo_306382
open Filter Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv hzero U hU h0 hchar hker
  constructor
  · let A := (fderiv ℝ v 0).toLinearMap
    change Module.End.genEigenspace A 0 2 = ⊤
    have hA : A ^ 2 = 0 := by
      have h := LinearMap.aeval_self_charpoly A
      change A.charpoly = Polynomial.X ^ 2 at hchar
      rw [hchar] at h
      simpa using h
    simp only [Module.End.genEigenspace, zero_smul, sub_zero]
    apply top_unique
    calc
      ⊤ = (A ^ 2).ker := by simp [hA]
      _ ≤ _ := by
        change (A ^ 2).ker ≤ ⨆ l : ℕ, ⨆ (_ : (l : ENat) ≤ 2), (A ^ l).ker
        exact le_iSup_of_le (2 : ℕ) (le_iSup_of_le (by norm_num) le_rfl)
  · refine ⟨U, hU, h0, Subset.rfl, ?_⟩
    intro x hx
    have hex : ∃ γ : ℝ → Plane, γ 0 = x ∧
        ∀ᶠ t in nhds 0, HasDerivAt γ (v (γ t)) t := by
      obtain ⟨K, s, hs, hLip⟩ := (hv.contDiffAt (x := x)).exists_lipschitzOnWith
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      let a : NNReal := ⟨ε / 2, by positivity⟩
      have ha : 0 < a := by
        change 0 < ε / 2
        positivity
      have hclosed : Metric.closedBall x (a : ℝ) ⊆ s := by
        intro y hy
        apply hball
        change dist y x ≤ ε / 2 at hy
        exact Metric.mem_ball.mpr (by linarith)
      have hxball : x ∈ Metric.closedBall x (a : ℝ) :=
        Metric.mem_closedBall_self a.coe_nonneg
      let L : NNReal := K * a + ‖v x‖₊ + 1
      have hL : 0 < L := by
        dsimp [L]
        positivity
      let δ : NNReal := a / L
      have hδ : 0 < (δ : ℝ) := by
        exact_mod_cast (div_pos ha hL : 0 < δ)
      let t₀ : Icc (-(δ : ℝ)) δ :=
        ⟨0, neg_nonpos.mpr hδ.le, hδ.le⟩
      have hp : IsPicardLindelof (fun (_ : ℝ) y => v y) t₀ x a 0 L K := by
        constructor
        · intro t ht
          exact hLip.mono hclosed
        · intro y hy
          exact continuousOn_const
        · intro t ht y hy
          have hd := hLip.dist_le_mul y (hclosed hy) x (hclosed hxball)
          rw [dist_eq_norm] at hd
          have hy' := Metric.mem_closedBall.mp hy
          have hdiff : ‖v y - v x‖ ≤ (K : ℝ) * a :=
            hd.trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)
          calc
            ‖v y‖ = ‖v y - v x + v x‖ := by rw [sub_add_cancel]
            _ ≤ ‖v y - v x‖ + ‖v x‖ := norm_add_le _ _
            _ ≤ (L : ℝ) := by
              change _ ≤ (K : ℝ) * (a : ℝ) + ‖v x‖ + 1
              linarith
        · change (L : ℝ) * max ((δ : ℝ) - 0) (0 - -(δ : ℝ)) ≤ (a : ℝ) - 0
          simp only [sub_zero, zero_sub, neg_neg, max_self]
          change (L : ℝ) * ((a : ℝ) / (L : ℝ)) ≤ (a : ℝ)
          have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
          rw [mul_div_cancel₀ _ hL'.ne']
      have hx' : x ∈ Metric.closedBall x (0 : ℝ) := by simp
      obtain ⟨γ, hγ, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hx'
      refine ⟨γ, hγ, ?_⟩
      have hI : Ioo (-(δ : ℝ)) δ ∈ nhds (0 : ℝ) := by
        exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
      filter_upwards [hI] with t ht
      exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨γ, hγ, hd⟩ := hex
    refine ⟨γ, hγ, ?_⟩
    have hc : ContinuousAt γ 0 := (hd.self_of_nhds).continuousAt
    have hm : ∀ᶠ t in nhds 0, γ t ∈ U :=
      hc (hU.mem_nhds (hγ.symm ▸ hx))
    exact hm.and hd
