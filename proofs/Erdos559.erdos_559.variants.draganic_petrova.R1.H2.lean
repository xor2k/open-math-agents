import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R1
import Mathlib

/-! A singleton in the upper-uniformity bound forces a quadratic number of edges. -/

open Finset SimpleGraph

theorem OMA.disproof : ¬ (OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R1.H2) := by
  classical
  intro h
  obtain ⟨c, N₀, hc, hhost⟩ := h (1 / 100) (by norm_num) (by norm_num) 27
    (by norm_num) (by norm_num)
  let N := max 1 (max N₀ ⌈max (1 / c) ((1 / (4 * c^2)) ^ (25 / 12 : ℝ))⌉₊)
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 (max N₀ _))
  have hNpos : (0 : ℝ) < N := by linarith
  have hthreshold : max (1 / c) ((1 / (4 * c^2)) ^ (25 / 12 : ℝ)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (le_trans (le_max_right N₀ _) (le_max_right 1 (max N₀ _))))
  have hcN : 1 ≤ c * (N : ℝ) :=
    (div_le_iff₀' hc).mp ((le_max_left _ _).trans hthreshold)
  have hbudget : (N : ℝ) ^ (38 / 25 : ℝ) ≤ 4 * (c * N)^2 := by
    have hbase : (1 / (4 * c^2)) ^ (25 / 12 : ℝ) ≤ (N : ℝ) :=
      (le_max_right _ _).trans hthreshold
    have hroot : 1 / (4 * c^2) ≤ (N : ℝ) ^ (12 / 25 : ℝ) := by
      have hpow := Real.rpow_le_rpow
        (by positivity : 0 ≤ (1 / (4 * c^2)) ^ (25 / 12 : ℝ))
        hbase (by norm_num : (0 : ℝ) ≤ 12 / 25)
      rwa [← Real.rpow_mul (by positivity), show (25 / 12 : ℝ) * (12 / 25) = 1 by norm_num,
        Real.rpow_one] at hpow
    have hprod := (div_le_iff₀ (by positivity : 0 < 4 * c^2)).mp hroot
    calc
      (N : ℝ) ^ (38 / 25 : ℝ) ≤
          (N : ℝ) ^ (38 / 25 : ℝ) * ((N : ℝ) ^ (12 / 25 : ℝ) * (4 * c^2)) :=
        le_mul_of_one_le_right (by positivity) hprod
      _ = 4 * (c * N)^2 := by
        rw [← mul_assoc, ← Real.rpow_add hNpos,
          show (38 / 25 : ℝ) + 12 / 25 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        ring
  obtain ⟨Γ, hΓedges, hcolor⟩ := hhost N hN0
  obtain ⟨F₀, V, V₂₁, nt, p, d, K₀, hF₀, hp, _, _, hscale, hK, hsize, hV₂₁,
    hparts, _, _, hdegree, hupper, _⟩ := hcolor Γ le_rfl
  have hsub : F₀ ≤ Γ := by
    rcases hF₀ with rfl | rfl
    · exact le_rfl
    · intro x y ha
      exact ((sdiff_adj Γ Γ x y).mp ha).1
  let neighbors (v : Fin N) := (V 0 0).filter (F₀.Adj v)
  have hneighbors (v : Fin N) (hv : v ∈ V₂₁) : (nt : ℝ) * d / 2 ≤ (neighbors v).card :=
    hdegree v 0 0 (Or.inl hv)
  have hVpos : (0 : ℝ) < V₂₁.card := by linarith
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by exact_mod_cast hVpos : 0 < V₂₁.card)
  let U := neighbors u
  have hU : (nt : ℝ) * d / 2 ≤ U.card := hneighbors u hu
  have hUpos : (0 : ℝ) < U.card := by linarith
  have hKle : K₀ / p ≤ (U.card : ℝ) := by
    rw [mul_div_assoc] at hK
    linarith
  -- Every pair in the product with the singleton is adjacent.
  have hfull :
      ((U ×ˢ {u}).filter (fun e => F₀.Adj e.1 e.2)) = U ×ˢ {u} := by
    apply Finset.filter_eq_self.mpr
    intro e he
    obtain ⟨heU, heu⟩ := Finset.mem_product.mp he
    rw [Finset.mem_singleton.mp heu]
    exact ((Finset.mem_filter.mp heU).2).symm
  have hUupper : (U.card : ℝ) ≤ 4 * U.card * p := by
    simpa only [hfull, Finset.card_product, Finset.card_singleton, Nat.mul_one,
      Nat.cast_one, mul_one] using hupper U {u} hKle (by simpa using hcN)
  have hpquarter : 1 / 4 ≤ p := by
    have hcancel : (1 : ℝ) ≤ 4 * p :=
      (mul_le_mul_iff_left₀ hUpos).mp (by linarith only [hUupper])
    linarith
  have hlocal : 2 * c * N < (nt : ℝ) * d / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpquarter (by positivity : 0 ≤ 8 * c * (N : ℝ))
    linarith only [hmul, hscale]
  -- Orient each crossing edge from V₂₁ to V(0,0) to count it once.
  let crossing := V₂₁.sigma neighbors
  have hcross : crossing.card ≤ Γ.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun e : Σ _ : Fin N, Fin N => s(e.1, e.2)) ?_ ?_
    · rintro ⟨x, y⟩ he
      have hy := (Finset.mem_sigma.mp (Finset.mem_coe.mp he)).2
      exact SimpleGraph.mem_edgeFinset.mpr (hsub (Finset.mem_filter.mp hy).2)
    · rintro ⟨x, y⟩ he ⟨z, w⟩ hf hef
      have hx := (Finset.mem_sigma.mp (Finset.mem_coe.mp he)).1
      have hw := (Finset.mem_sigma.mp (Finset.mem_coe.mp hf)).2
      rcases Sym2.eq_iff.mp hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (Finset.disjoint_left.mp (hparts 0 0).2 (Finset.mem_filter.mp hw).1 hx).elim
  have hcount : (V₂₁.card : ℝ) * ((nt : ℝ) * d / 2) ≤ (crossing.card : ℝ) := by
    change _ ≤ ((V₂₁.sigma neighbors).card : ℝ)
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      _ = ∑ _v ∈ V₂₁, (nt : ℝ) * d / 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hneighbors
  have hcrossReal : (crossing.card : ℝ) ≤ Γ.edgeSet.ncard := by
    rw [← Γ.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast hcross
  have hstrict : 4 * (c * N)^2 < (Γ.edgeSet.ncard : ℝ) := calc
    4 * (c * N)^2 = (2 * c * N) * (2 * c * N) := by ring
    _ ≤ (V₂₁.card : ℝ) * (2 * c * N) := mul_le_mul_of_nonneg_right hV₂₁ (by positivity)
    _ < (V₂₁.card : ℝ) * ((nt : ℝ) * d / 2) := mul_lt_mul_of_pos_left hlocal hVpos
    _ ≤ crossing.card := hcount
    _ ≤ Γ.edgeSet.ncard := hcrossReal
  have hexponent : (3 / 2 + 2 * (1 / 100) : ℝ) = 38 / 25 := by norm_num
  rw [hexponent] at hΓedges
  exact (hΓedges.trans hbudget).not_gt hstrict
