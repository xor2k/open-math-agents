import OMAStatements.S_mo_313838

/-!
Source: https://mathoverflow.net/questions/313838
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_313838.main := by
  have hsub : OMA.S_mo_313838.comb ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    rcases hp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hp
    · exact ⟨h1, by rw [h2]; exact ⟨le_refl 0, by norm_num⟩⟩
    · exact ⟨by rw [h1]; exact ⟨le_refl 0, by norm_num⟩, h2⟩
    · rcases Set.mem_iUnion.mp hp with ⟨n, hn1, hn2⟩
      refine ⟨?_, hn2⟩
      rw [hn1]
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact ⟨by positivity, by rw [div_le_one hn_pos]; exact hn_ge1⟩
  have hclosed : IsClosed OMA.S_mo_313838.comb := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    by_cases hx_neg : p.1 < 0
    · refine ⟨{q | q.1 < 0}, ?_, isOpen_lt continuous_fst continuous_const, hx_neg⟩
      intro q hq hqc
      exact absurd (hsub hqc).1.1 (not_le_of_gt hq)
    by_cases hx_gt1 : 1 < p.1
    · refine ⟨{q | 1 < q.1}, ?_, isOpen_lt continuous_const continuous_fst, hx_gt1⟩
      intro q hq hqc
      exact absurd (hsub hqc).1.2 (not_le_of_gt hq)
    by_cases hy_neg : p.2 < 0
    · refine ⟨{q | q.2 < 0}, ?_, isOpen_lt continuous_snd continuous_const, hy_neg⟩
      intro q hq hqc
      exact absurd (hsub hqc).2.1 (not_le_of_gt hq)
    by_cases hy_gt1 : 1 < p.2
    · refine ⟨{q | 1 < q.2}, ?_, isOpen_lt continuous_const continuous_snd, hy_gt1⟩
      intro q hq hqc
      exact absurd (hsub hqc).2.2 (not_le_of_gt hq)
    push_neg at hx_neg hx_gt1 hy_neg hy_gt1
    have hx_pos : 0 < p.1 := by
      by_contra h
      have hx0 : p.1 = 0 := le_antisymm (not_lt.mp h) hx_neg
      exact hp (Or.inl (Or.inr ⟨hx0, ⟨hy_neg, hy_gt1⟩⟩))
    have hy_pos : 0 < p.2 := by
      by_contra h
      have hy0 : p.2 = 0 := le_antisymm (not_lt.mp h) hy_neg
      exact hp (Or.inl (Or.inl ⟨⟨hx_neg, hx_gt1⟩, hy0⟩))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / p.1)
    have hlow : (1 : ℝ) / (N + 1 : ℕ) < p.1 := by
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 < p.1 * (N : ℝ) := (div_lt_iff₀ hx_pos).mp hN |>.trans_eq (mul_comm _ _)
      push_cast
      nlinarith
    have hmiss : ∀ n : ℕ, n < N → p.1 ≠ (1 : ℝ) / (n + 1 : ℕ) := by
      intro n _ heq
      exact hp (Or.inr (Set.mem_iUnion.mpr ⟨n, heq, ⟨hy_neg, hy_gt1⟩⟩))
    let S : Set (ℝ × ℝ) :=
      {q | (1 : ℝ) / (N + 1 : ℕ) < q.1 ∧ 0 < q.2 ∧ ∀ n ∈ Finset.range N, q.1 ≠ (1 : ℝ) / (n + 1 : ℕ)}
    have hS_open : IsOpen S := by
      have h1 : IsOpen {q : ℝ × ℝ | (1 : ℝ) / (N + 1 : ℕ) < q.1} :=
        isOpen_lt continuous_const continuous_fst
      have h2 : IsOpen {q : ℝ × ℝ | 0 < q.2} :=
        isOpen_lt continuous_const continuous_snd
      have h3 : IsOpen {q : ℝ × ℝ | ∀ n ∈ Finset.range N, q.1 ≠ (1 : ℝ) / (n + 1 : ℕ)} := by
        have heq : {q : ℝ × ℝ | ∀ n ∈ Finset.range N, q.1 ≠ (1 : ℝ) / (n + 1 : ℕ)} =
            ⋂ n ∈ Finset.range N, {q : ℝ × ℝ | q.1 ≠ (1 : ℝ) / (n + 1 : ℕ)} := by
          ext q; simp
        rw [heq]
        exact isOpen_biInter_finset fun n _ => isOpen_ne.preimage continuous_fst
      exact h1.inter (h2.inter h3)
    refine ⟨S, ?_, hS_open, ⟨hlow, hy_pos, fun n hn => hmiss n (Finset.mem_range.mp hn)⟩⟩
    intro q ⟨hq1, hq2, hq3⟩ hqc
    rcases hqc with (⟨_, hy0⟩ | ⟨hx0, _⟩) | hqu
    · linarith
    · have : (0 : ℝ) < (1 : ℝ) / (N + 1 : ℕ) := by positivity
      linarith
    · rcases Set.mem_iUnion.mp hqu with ⟨n, hn1, _⟩
      by_cases hlt : n < N
      · exact hq3 n (Finset.mem_range.mpr hlt) hn1
      · have hle : (N + 1 : ℕ) ≤ (n + 1 : ℕ) := by omega
        have hleR : ((N + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        have hdiv : (1 : ℝ) / (n + 1 : ℕ) ≤ (1 : ℝ) / (N + 1 : ℕ) :=
          one_div_le_one_div_of_le (by positivity) hleR
        linarith
  have hcompact : IsCompact OMA.S_mo_313838.comb :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hpath : IsPathConnected OMA.S_mo_313838.comb := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ OMA.S_mo_313838.comb :=
      Or.inl (Or.inl ⟨⟨le_refl 0, by norm_num⟩, rfl⟩)
    have hjoined : ∀ p ∈ OMA.S_mo_313838.comb, JoinedIn OMA.S_mo_313838.comb (0, 0) p := by
      intro p hp
      rcases hp with (⟨hx, hy⟩ | ⟨hx, hy⟩) | hpu
      · have hseg : JoinedIn OMA.S_mo_313838.comb (0, 0) (p.1, 0) := by
          refine ⟨⟨⟨fun t => ((t : ℝ) * p.1, 0), by fun_prop⟩, by simp, by simp⟩, ?_⟩
          intro t
          refine Or.inl (Or.inl ⟨⟨?_, ?_⟩, rfl⟩)
          · exact mul_nonneg t.2.1 hx.1
          · exact le_trans (mul_le_of_le_one_left hx.1 t.2.2) hx.2
        have hp_eq : (p.1, (0 : ℝ)) = p := Prod.ext rfl hy.symm
        rw [← hp_eq]
        exact hseg
      · have hseg : JoinedIn OMA.S_mo_313838.comb (0, 0) (0, p.2) := by
          refine ⟨⟨⟨fun t => (0, (t : ℝ) * p.2), by fun_prop⟩, by simp, by simp⟩, ?_⟩
          intro t
          refine Or.inl (Or.inr ⟨rfl, ⟨?_, ?_⟩⟩)
          · exact mul_nonneg t.2.1 hy.1
          · exact le_trans (mul_le_of_le_one_left hy.1 t.2.2) hy.2
        have hp_eq : ((0 : ℝ), p.2) = p := Prod.ext hx.symm rfl
        rw [← hp_eq]
        exact hseg
      · rcases Set.mem_iUnion.mp hpu with ⟨n, hn1, hn2⟩
        have hbase_mem : ((1 : ℝ) / (n + 1 : ℕ), (0 : ℝ)) ∈ OMA.S_mo_313838.comb := by
          refine Or.inl (Or.inl ⟨⟨by positivity, ?_⟩, rfl⟩)
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.succ_pos n
        have hseg1 : JoinedIn OMA.S_mo_313838.comb (0, 0) ((1 : ℝ) / (n + 1 : ℕ), 0) := by
          refine ⟨⟨⟨fun t => ((t : ℝ) * ((1 : ℝ) / (n + 1 : ℕ)), 0), by fun_prop⟩, by simp, by simp⟩, ?_⟩
          intro t
          refine Or.inl (Or.inl ⟨⟨?_, ?_⟩, rfl⟩)
          · exact mul_nonneg t.2.1 (by positivity)
          · have h1 : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact_mod_cast Nat.succ_pos n
            exact le_trans (mul_le_of_le_one_left (by positivity) t.2.2) h1
        have hseg2 : JoinedIn OMA.S_mo_313838.comb ((1 : ℝ) / (n + 1 : ℕ), 0) ((1 : ℝ) / (n + 1 : ℕ), p.2) := by
          refine ⟨⟨⟨fun t => ((1 : ℝ) / (n + 1 : ℕ), (t : ℝ) * p.2), by fun_prop⟩, by simp, by simp⟩, ?_⟩
          intro t
          refine Or.inr (Set.mem_iUnion.mpr ⟨n, rfl, ⟨?_, ?_⟩⟩)
          · exact mul_nonneg t.2.1 hn2.1
          · exact le_trans (mul_le_of_le_one_left hn2.1 t.2.2) hn2.2
        have hp_eq : ((1 : ℝ) / (n + 1 : ℕ), p.2) = p := Prod.ext hn1.symm rfl
        rw [← hp_eq]
        exact hseg1.trans hseg2
    exact ⟨(0, 0), h0, hjoined⟩
  have hnot_lc : ¬ ∀ U ∈ nhds OMA.S_mo_313838.basePt,
      ∃ V ∈ nhds OMA.S_mo_313838.basePt, V ⊆ U ∧ IsConnected V := by
    intro hlc
    let U : Set OMA.S_mo_313838.comb := {q | (1 / 2 : ℝ) < q.1.2}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    have hU_mem : U ∈ nhds OMA.S_mo_313838.basePt :=
      hU_open.mem_nhds (by change (1 / 2 : ℝ) < 1; norm_num)
    rcases hlc U hU_mem with ⟨V, hV_nhds, hV_sub, hV_conn⟩
    rw [mem_nhds_iff] at hV_nhds
    rcases hV_nhds with ⟨W, hWV, hW_open, hW_mem⟩
    rw [isOpen_induced_iff] at hW_open
    rcases hW_open with ⟨W', hW'_open, hW'_eq⟩
    have hbp_in : ((0 : ℝ), (1 : ℝ)) ∈ W' := by
      have : OMA.S_mo_313838.basePt ∈ Subtype.val ⁻¹' W' := by rwa [hW'_eq]
      exact this
    rcases Metric.isOpen_iff.mp hW'_open ((0 : ℝ), (1 : ℝ)) hbp_in with ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hx_lt : (1 : ℝ) / (n + 1 : ℕ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < ε * (n : ℝ) := (div_lt_iff₀ hε).mp hn |>.trans_eq (mul_comm _ _)
      push_cast
      nlinarith
    let q : OMA.S_mo_313838.comb :=
      ⟨((1 : ℝ) / (n + 1 : ℕ), 1), Or.inr (Set.mem_iUnion.mpr ⟨n, rfl, ⟨by norm_num, le_refl 1⟩⟩)⟩
    have hq_ball : q.1 ∈ Metric.ball ((0 : ℝ), (1 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [q, dist_self, max_lt_iff]
      refine ⟨?_, hε⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (show (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) by positivity)]
      exact hx_lt
    have hq_in_V : q ∈ V := hWV (by rw [← hW'_eq]; exact hball hq_ball)
    -- Pick an irrational-free separating cut: c = (1 / (n+1) + 1 / (n+2)) / 2
    let c : ℝ := ((1 : ℝ) / (n + 1 : ℕ) + (1 : ℝ) / (n + 2 : ℕ)) / 2
    have hlow_c : (1 : ℝ) / (n + 2 : ℕ) < c := by
      have : (1 : ℝ) / (n + 2 : ℕ) < (1 : ℝ) / (n + 1 : ℕ) :=
        one_div_lt_one_div_of_lt hn_pos (by push_cast; linarith)
      dsimp only [c]; linarith
    have hupp_c : c < (1 : ℝ) / (n + 1 : ℕ) := by
      have : (1 : ℝ) / (n + 2 : ℕ) < (1 : ℝ) / (n + 1 : ℕ) :=
        one_div_lt_one_div_of_lt hn_pos (by push_cast; linarith)
      dsimp only [c]; linarith
    let A : Set OMA.S_mo_313838.comb := {r | r.1.1 < c}
    let B : Set OMA.S_mo_313838.comb := {r | c < r.1.1}
    have hA_open : IsOpen A := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
    have hB_open : IsOpen B := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
    have hcov : V ⊆ A ∪ B := by
      intro r hr
      have hrU : (1 / 2 : ℝ) < r.1.2 := hV_sub hr
      have hr_ne_c : r.1.1 ≠ c := by
        rcases r.2 with (⟨_, hy0⟩ | ⟨hx0, _⟩) | hru
        · linarith
        · have : (0 : ℝ) < c := lt_trans (by positivity) hlow_c
          linarith
        · rcases Set.mem_iUnion.mp hru with ⟨m, hm1, _⟩
          rw [hm1]
          intro heq
          by_cases hle : m ≤ n
          · have hleR : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
            have : (1 : ℝ) / (n + 1 : ℕ) ≤ (1 : ℝ) / (m + 1 : ℕ) :=
              one_div_le_one_div_of_le (by positivity) hleR
            linarith
          · have hge : n + 2 ≤ m + 1 := by omega
            have hgeR : ((n + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hge
            have : (1 : ℝ) / (m + 1 : ℕ) ≤ (1 : ℝ) / (n + 2 : ℕ) :=
              one_div_le_one_div_of_le (by positivity) hgeR
            linarith
      exact lt_or_gt_of_ne hr_ne_c
    have hVA : (V ∩ A).Nonempty := ⟨OMA.S_mo_313838.basePt, hWV hW_mem, by
      change (0 : ℝ) < c
      exact lt_trans (by positivity) hlow_c⟩
    have hVB : (V ∩ B).Nonempty := ⟨q, hq_in_V, hupp_c⟩
    have hdisj := hV_conn.isPreconnected A B hA_open hB_open hcov hVA hVB
    rcases hdisj with ⟨r, _, hrA, hrB⟩
    exact lt_asymm (show r.1.1 < c from hrA) (show c < r.1.1 from hrB)
  have hno_homeo : IsEmpty (OMA.S_mo_313838.comb ≃ₜ Set.Icc (0 : ℝ) 1) := by
    refine ⟨fun e => hnot_lc ?_⟩
    intro U hU
    let y : Set.Icc (0 : ℝ) 1 := e OMA.S_mo_313838.basePt
    have hU' : e.symm ⁻¹' U ∈ nhds y := by
      have hcont : ContinuousAt e.symm y := e.symm.continuous.continuousAt
      have heq : e.symm y = OMA.S_mo_313838.basePt := e.symm_apply_apply _
      rw [← heq] at hU
      exact hcont hU
    rcases Metric.mem_nhds_iff.mp hU' with ⟨δ, hδ, hball_sub⟩
    let W : Set (Set.Icc (0 : ℝ) 1) := {z | |z.1 - y.1| < δ}
    have hW_sub : W ⊆ e.symm ⁻¹' U := by
      intro z hz
      apply hball_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hz
    have hW_open : IsOpen W :=
      isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const)) continuous_const
    have hW_mem : W ∈ nhds y := hW_open.mem_nhds (by simpa [W] using hδ)
    have hW_conn : IsConnected W := by
      refine ⟨⟨y, by simpa [W] using hδ⟩, ?_⟩
      have hIcc_eq : Subtype.val '' W = Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (y.1 - δ) (y.1 + δ) := by
        ext t
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨z.2, ?_⟩
          have : |z.1 - y.1| < δ := hz
          rw [abs_lt] at this
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨ht1, ht2⟩
          refine ⟨⟨t, ht1⟩, ?_, rfl⟩
          change |t - y.1| < δ
          rw [abs_lt]
          exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
      have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (y.1 - δ) (y.1 + δ)) :=
        (convex_Icc (0 : ℝ) 1).inter (convex_Ioo (y.1 - δ) (y.1 + δ))
      have hpre : IsPreconnected (Subtype.val '' W) := by
        rw [hIcc_eq]
        exact hconv.isPreconnected
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
    refine ⟨e.symm '' W, ?_, ?_, hW_conn.image e.symm e.symm.continuous.continuousOn⟩
    · have := e.continuous.continuousAt.preimage_mem_nhds hW_mem
      convert this using 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hW_sub hz
  exact ⟨hcompact, hpath, hnot_lc, hno_homeo⟩
