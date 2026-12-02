import OMAStatements.S_mo_430389
import Mathlib

open OMA.S_mo_430389

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  classical
  intro u f hu hlim
  let F : ℕ → Set (I × I) := fun c =>
    {p | ∀ j ≥ c, ∀ k ≥ c, dist (u j p.1) (u k p.1) ≤ p.2.val / 2}
  have hFclosed : ∀ c, IsClosed (F c) := by
    intro c
    have : F c = ⋂ j ∈ {j | c ≤ j}, ⋂ k ∈ {k | c ≤ k},
        {p : I × I | dist (u j p.1) (u k p.1) ≤ p.2.val / 2} := by
      ext p; simp [F]
    rw [this]
    refine isClosed_biInter fun j _ => isClosed_biInter fun k _ => ?_
    exact isClosed_le (((hu j).comp continuous_fst).dist ((hu k).comp continuous_fst))
      ((continuous_subtype_val.comp continuous_snd).div_const 2)
  have hFmono : ∀ c d, c ≤ d → F c ⊆ F d := by
    intro c d hcd p hp j hj k hk
    exact hp j (hcd.trans hj) k (hcd.trans hk)
  have hex : ∀ p : I × I, 0 < p.2.val → ∃ c, p ∈ F c := by
    intro p hp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim p.1) (p.2.val / 4) (by linarith)
    refine ⟨N, fun j hj k hk => ?_⟩
    have h1 := hN j hj
    have h2 := hN k hk
    calc dist (u j p.1) (u k p.1) ≤ dist (u j p.1) (f p.1) + dist (u k p.1) (f p.1) := by
          exact dist_triangle_right _ _ _
      _ ≤ p.2.val / 2 := by linarith
  let Ψ : I × I → ℕ := fun p => if h : 0 < p.2.val then Nat.find (hex p h) else 0
  have hΨ0 : ∀ p : I × I, ¬ 0 < p.2.val → Ψ p = 0 := fun p hp => dif_neg hp
  have hΨpos : ∀ (p : I × I) (hp : 0 < p.2.val), Ψ p = Nat.find (hex p hp) := fun p hp => dif_pos hp
  refine ⟨Ψ, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have : Ψ ⁻¹' Set.Iic c = F c ∪ {p | p.2.val = 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_setOf_eq]
      by_cases hp : 0 < p.2.val
      · have hne : ¬ p.2.val = 0 := ne_of_gt hp
        rw [hΨpos p hp]
        simp only [hne, or_false]
        constructor
        · intro h
          exact hFmono _ _ h (Nat.find_spec (hex p hp))
        · intro h
          exact Nat.find_min' (hex p hp) h
      · have h0 : p.2.val = 0 := le_antisymm (not_lt.mp hp) p.2.2.1
        rw [hΨ0 p hp]; simp [h0]
    rw [this]
    refine (hFclosed c).union ?_
    exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  · intro x ε hε m hm
    have hp : 0 < (x, ε).2.val := hε
    have hmem : (x, ε) ∈ F m := hFmono _ _ (by rw [← hΨpos (x, ε) hp]; exact hm) (Nat.find_spec (hex (x, ε) hp))
    have hle : dist (u m x) (f x) ≤ ε.val / 2 := by
      have ht : Filter.Tendsto (fun k => dist (u m x) (u k x)) Filter.atTop (nhds (dist (u m x) (f x))) :=
        tendsto_const_nhds.dist (hlim x)
      refine le_of_tendsto ht ?_
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      exact hmem m le_rfl k hk
    linarith
