import OMAStatements.S_mo_458864
import Mathlib

open OMA.S_mo_458864

theorem OMA.solution : type_of% @OMA.S_mo_458864.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Equivalence relation axioms for jetEquiv r
    intro r
    refine ⟨fun H => ?_, fun {H1 H2} h => ?_, fun {H1 H2 H3} h1 h2 => ?_⟩
    · unfold jetEquiv; simp only [sub_self, zero_div]; exact tendsto_const_nhds
    · unfold jetEquiv at *
      have hneg := h.neg
      rw [neg_zero] at hneg
      exact hneg.congr fun t => by ring
    · unfold jetEquiv at *
      have hadd := h1.add h2
      rw [add_zero] at hadd
      exact hadd.congr fun t => by ring
  · -- (2) Uniqueness of degree-r Taylor polynomial representatives mod o(t^r)
    intro r a b
    constructor
    · intro hje
      have hdiff : ∀ k : ℕ, k ≤ r → a k - b k = 0 := by
        intro k hk
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          have hsub_eq : ∀ t : ℝ, 0 < t →
              ((∑ j ∈ Finset.range (r + 1), a j * t ^ j) -
               (∑ j ∈ Finset.range (r + 1), b j * t ^ j)) / t ^ k =
              (a k - b k) + ∑ j ∈ Finset.Ico (k + 1) (r + 1), (a j - b j) * t ^ (j - k) :=
            fun t ht => by
              rw [← Finset.sum_sub_distrib]
              have hsplit : ∑ j ∈ Finset.range (r + 1), (a j * t ^ j - b j * t ^ j) =
                  ∑ j ∈ Finset.Ico k (r + 1), (a j - b j) * t ^ j := by
                have h1 : ∑ j ∈ Finset.range (r + 1), (a j * t ^ j - b j * t ^ j) =
                    ∑ j ∈ Finset.range (r + 1), (a j - b j) * t ^ j :=
                  Finset.sum_congr rfl fun j _ => by ring
                rw [h1]
                symm
                exact Finset.sum_subset (fun j hj => by
                  rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2) fun j hj hnj => by
                  rw [Finset.mem_range] at hj
                  rw [Finset.mem_Ico] at hnj
                  have hlt : j < k := by omega
                  rw [ih j hlt (by omega), zero_mul]
              have hico : Finset.Ico k (r + 1) = insert k (Finset.Ico (k + 1) (r + 1)) := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnotmem : k ∉ Finset.Ico (k + 1) (r + 1) := by
                simp only [Finset.mem_Ico]; omega
              rw [hsplit, hico, Finset.sum_insert hnotmem, add_div, Finset.sum_div]
              congr 1
              · field_simp [pow_ne_zero k ht.ne']
              · exact Finset.sum_congr rfl fun j hj => by
                  rw [Finset.mem_Ico] at hj
                  have hpow : t ^ j = t ^ (j - k) * t ^ k := by rw [← pow_add]; congr 1; omega
                  rw [hpow]; field_simp [pow_ne_zero k ht.ne']
          have hlim_k : Filter.Tendsto
              (fun t : ℝ => ((∑ j ∈ Finset.range (r + 1), a j * t ^ j) -
                (∑ j ∈ Finset.range (r + 1), b j * t ^ j)) / t ^ k)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have htp : Filter.Tendsto (fun t : ℝ => t ^ (r - k)) (nhdsWithin 0 (Set.Ioi 0))
                (nhds ((0 : ℝ) ^ (r - k))) :=
              (continuous_pow (r - k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hm := hje.mul htp
            rw [zero_mul] at hm
            refine hm.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hp : t ^ r = t ^ k * t ^ (r - k) := by rw [← pow_add]; congr 1; omega
            have ht0 : 0 < t := ht
            rw [hp]; field_simp [pow_ne_zero k ht0.ne', pow_ne_zero (r - k) ht0.ne']
          have hlim_tail : Filter.Tendsto
              (fun t : ℝ => ∑ j ∈ Finset.Ico (k + 1) (r + 1), (a j - b j) * t ^ (j - k))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hsum := tendsto_finsetSum (Finset.Ico (k + 1) (r + 1)) fun j hj => by
              rw [Finset.mem_Ico] at hj
              have hne : j - k ≠ 0 := by omega
              have ht0 : Filter.Tendsto (fun t : ℝ => t ^ (j - k))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                simpa [zero_pow hne] using
                  ((continuous_pow (j - k)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
              simpa using ht0.const_mul (a j - b j)
            simpa using hsum
          have hlim_rhs : Filter.Tendsto
              (fun t : ℝ => (a k - b k) + ∑ j ∈ Finset.Ico (k + 1) (r + 1), (a j - b j) * t ^ (j - k))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (a k - b k)) := by
            simpa using hlim_tail.const_add (a k - b k)
          have hlim_rhs' : Filter.Tendsto
              (fun t : ℝ => (a k - b k) + ∑ j ∈ Finset.Ico (k + 1) (r + 1), (a j - b j) * t ^ (j - k))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            hlim_k.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hsub_eq t ht)
          exact tendsto_nhds_unique hlim_rhs hlim_rhs'
      intro k hk; linarith [hdiff k hk]
    · intro hab
      have heq : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), a k * t ^ k) =
          fun t : ℝ => ∑ k ∈ Finset.range (r + 1), b k * t ^ k :=
        funext fun t => Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_range] at hk; rw [hab k (by omega)]
      rw [heq]; unfold jetEquiv; simp only [sub_self, zero_div]; exact tendsto_const_nhds
  · -- (3) Reparametrization scaling t |-> c * t
    intro f η c a hc hlim
    have hct : Filter.Tendsto (fun t : ℝ => c * t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((continuous_id.const_mul c).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hc (show 0 < t from ht)
    have hm := (hlim.comp hct).const_mul (c ^ (-η))
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    dsimp only [Function.comp_def]
    rw [Real.mul_rpow hc.le ht0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]
  · -- (4) Order-of-singularity product and dominant-sum laws
    intro f g η1 η2 a b ha hb hf hg
    have hprod : Filter.Tendsto (fun t : ℝ => t ^ (η1 + η2) * (f t * g t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b)) := by
      have hm := hf.mul hg
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_add (show 0 < t from ht)]; ring
    refine ⟨hprod, mul_ne_zero ha hb, fun hlt => ?_⟩
    have hgap : Filter.Tendsto (fun t : ℝ => t ^ (η1 - η2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hpos : 0 < η1 - η2 := by linarith
      simpa [Real.zero_rpow hpos.ne'] using
        (Real.continuousAt_rpow_const 0 (η1 - η2) (Or.inr hpos.le)).tendsto.mono_left nhdsWithin_le_nhds
    have htail : Filter.Tendsto (fun t : ℝ => t ^ (η1 - η2) * (t ^ η2 * g t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hgap.mul hg
    have hsum := hf.add htail
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mul_add, ← mul_assoc, ← Real.rpow_add (show 0 < t from ht), sub_add_cancel]
