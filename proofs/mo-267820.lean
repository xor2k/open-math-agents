import OMAStatements.S_mo_267820

namespace OMA.H267820
open OMA.S_mo_267820 Topology Set Filter

noncomputable def rep (p : Bool × ℝ) : Bool × ℝ := if p.1 = false ∧ 0 < p.2 then (true, p.2 ^ 2) else p

lemma rep_resp (a b : Bool × ℝ) (h : GlueRel a b) : rep a = rep b := by
  rcases h with rfl | ⟨ha, hb, he⟩
  · rfl
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    cases a1 <;> cases b1 <;> simp_all [rep]

lemma mk_rep (a : Bool × ℝ) : (Quot.mk GlueRel (rep a) : M) = Quot.mk GlueRel a := by
  by_cases h : a.1 = false ∧ 0 < a.2
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    subst h1
    simp only [rep, h2, and_self, if_true]
    apply Quot.sound
    right
    refine ⟨by positivity, h2, ?_⟩
    simp
  · unfold rep; rw [if_neg h]

lemma mk_eq_iff (a b : Bool × ℝ) :
    (Quot.mk GlueRel a : M) = Quot.mk GlueRel b ↔ rep a = rep b := by
  constructor
  · intro h
    have := congrArg (Quot.lift rep rep_resp) h
    simpa using this
  · intro h
    rw [← mk_rep a, ← mk_rep b, h]

lemma noMetric (s : ℝ) : ¬ HasMetric s := by
  rintro ⟨g₁, g₂, h1, h2, p1, p2, h⟩
  have hd : ∀ x : ℝ, deriv (fun t : ℝ => t ^ 2) x = 2 * x := fun x => by simp
  have hA : Tendsto g₁ (𝓝[>] (0:ℝ)) (𝓝 (g₁ 0)) := (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2)) (𝓝[>] (0:ℝ))
      (𝓝 ((2 * 0) ^ 2 * g₂ (0 ^ 2))) := by
    have hc : Continuous (fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2)) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hC : Tendsto g₁ (𝓝[>] (0:ℝ)) (𝓝 ((2 * 0) ^ 2 * g₂ (0 ^ 2))) := by
    refine hB.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h x hx, hd]
  have e := tendsto_nhds_unique hA hC
  have p := p1 0
  rw [e] at p
  simp at p

lemma key (x y : ℝ) : chartInv false x = chartInv true y ↔ 0 < x ∧ y = x ^ 2 := by
  unfold chartInv
  rw [mk_eq_iff]
  by_cases hx : 0 < x
  · simp [rep, hx, eq_comm]
  · simp [rep, hx]

lemma rf_inj {x y : ℝ} (h : (if 0 < x then (true, x ^ 2) else (false, x)) =
    if 0 < y then (true, y ^ 2) else (false, y)) : x = y := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp [hx, hy] at h
  · exact (pow_left_inj₀ hx.le hy.le two_ne_zero).1 h
  · exact h

lemma emb (b : Bool) : IsOpenEmbedding (chartInv b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  · intro x y hxy
    have := (mk_eq_iff _ _).1 hxy
    cases b
    · exact rf_inj (by simpa [rep] using this)
    · simpa [rep] using this
  · intro U hU
    change IsOpen (Quot.mk GlueRel ⁻¹' (chartInv b '' U))
    cases b
    · have : Quot.mk GlueRel ⁻¹' (chartInv false '' U)
          = ({false} ×ˢ U) ∪ ({true} ×ˢ (Ioi 0 ∩ Real.sqrt ⁻¹' U)) := by
        ext ⟨c, y⟩
        simp only [mem_preimage, mem_image, chartInv, mk_eq_iff, mem_union, mem_prod,
          mem_singleton_iff, mem_inter_iff, mem_Ioi]
        cases c <;> simp [rep]
        · constructor
          · rintro ⟨x, hx, h⟩
            exact (rf_inj h) ▸ hx
          · intro h
            exact ⟨y, h, rfl⟩
        · constructor
          · rintro ⟨x, hxU, h⟩
            by_cases hx : 0 < x
            · simp [hx] at h
              subst h
              exact ⟨by positivity, by rw [Real.sqrt_sq hx.le]; exact hxU⟩
            · simp [hx] at h
          · rintro ⟨h1, h2⟩
            exact ⟨√y, h2, by rw [if_pos (Real.sqrt_pos.2 h1), Real.sq_sqrt h1.le]⟩
      rw [this]
      exact ((isOpen_discrete _).prod hU).union
        ((isOpen_discrete _).prod (isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)))
    · have : Quot.mk GlueRel ⁻¹' (chartInv true '' U)
          = ({true} ×ˢ U) ∪ ({false} ×ˢ (Ioi 0 ∩ (fun x : ℝ => x ^ 2) ⁻¹' U)) := by
        ext ⟨c, y⟩
        simp only [mem_preimage, mem_image, chartInv, mk_eq_iff, mem_union, mem_prod,
          mem_singleton_iff, mem_inter_iff, mem_Ioi]
        cases c <;> simp [rep]
        by_cases hy : 0 < y <;> simp [hy]
      rw [this]
      exact ((isOpen_discrete _).prod hU).union
        ((isOpen_discrete _).prod (isOpen_Ioi.inter (hU.preimage (continuous_pow 2))))

end OMA.H267820

open OMA.S_mo_267820 Topology Set Filter OMA.H267820 in
theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  refine ⟨inferInstance, emb false, emb true, ?_, key, ?_, ?_, ?_, noMetric 1, noMetric (-1)⟩
  · ext q
    simp only [mem_union, mem_range, mem_univ, iff_true]
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨c, y⟩ := a
      cases c
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
  · exact (contDiff_id.pow 2).contDiffOn
  · intro x hx
    exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  · intro hT
    have h1 : Tendsto (chartInv false) (𝓝[>] (0:ℝ)) (𝓝 (chartInv false 0)) :=
      ((emb false).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => chartInv true (x ^ 2)) (𝓝[>] (0:ℝ))
        (𝓝 (chartInv true 0)) := by
      have := ((emb true).continuous.tendsto _).comp ((continuous_pow 2).tendsto (0:ℝ))
      have e : (0:ℝ) ^ 2 = 0 := by norm_num
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (chartInv false) (𝓝[>] (0:ℝ)) (𝓝 (chartInv true 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ((key x (x ^ 2)).2 ⟨hx, rfl⟩).symm
    have := (key 0 0).1 (tendsto_nhds_unique h1 h3)
    exact lt_irrefl _ this.1
