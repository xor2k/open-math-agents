import OMAStatements.S_arxiv_2006_08012
import Mathlib

namespace OMA.Helper2006
open OMA.S_arxiv_2006_08012

/-- Extreme point: the support columns of the constraint map are linearly independent. -/
lemma ext_indep {n k : ℕ} (μ : Fin k → Fin n → ℝ) (P : (Fin k → Fin n) → ℝ)
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) :
    ∀ d : (Fin k → Fin n) → ℝ, (∀ j, P j = 0 → d j = 0) →
      (∀ i l, marginal d i l = 0) → d = 0 := by
  intro d hd hm
  have hPm := hP.1
  have hlin : ∀ (c : ℝ), (∀ j, 0 ≤ P j + c * d j) → P + c • d ∈ transportPolytope μ := by
    intro c hc
    refine ⟨fun j => by simpa using hc j, fun i l => ?_⟩
    have : marginal (P + c • d) i l = marginal P i l + c * marginal d i l := by
      simp [marginal, Finset.sum_add_distrib, Finset.mul_sum]
    rw [this, hm, mul_zero, add_zero]; exact hPm.2 i l
  have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ j, ε * |d j| ≤ P j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : P j = 0
    · have := hd j hj; simp [this]; exact hPm.1 j
    · have hpos : 0 < P j := lt_of_le_of_ne (hPm.1 j) (Ne.symm hj)
      have : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε * |d j| < P j := by
        apply eventually_nhdsWithin_of_eventually_nhds
        have hc : Continuous fun ε : ℝ => ε * |d j| := by fun_prop
        exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hpos))
      exact this.mono fun _ h => h.le
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hεpos
  have h1 := hlin ε (fun j => by have := hε j; have := neg_abs_le (d j); nlinarith [abs_nonneg (d j), hPm.1 j])
  have h2 := hlin (-ε) (fun j => by have := hε j; have := le_abs_self (d j); nlinarith [abs_nonneg (d j), hPm.1 j])
  have hseg : P ∈ openSegment ℝ (P + ε • d) (P + (-ε) • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp; ring
  have := hP.2 h1 h2 hseg
  have h0 : ε • d = 0 := by simpa using this
  exact (smul_eq_zero.mp h0).resolve_left hε0.ne'

/-- marginals of an extension by zero -/
lemma marginal_ext {n k : ℕ} (S : Finset (Fin k → Fin n)) (c : S → ℝ) (i : Fin k) (l : Fin n) :
    marginal (fun j => if h : j ∈ S then c ⟨j, h⟩ else 0) i l =
      ∑ s : S, if s.1 i = l then c s else 0 := by
  unfold marginal
  rw [Finset.sum_filter]
  set G : (Fin k → Fin n) → ℝ := fun j => if j i = l then (if h : j ∈ S then c ⟨j, h⟩ else 0) else 0
    with hG
  have h1 : ∑ j : Fin k → Fin n, G j = ∑ j ∈ S, G j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [hG, hj]
  rw [h1, ← Finset.sum_coe_sort S G]
  apply Finset.sum_congr rfl
  intro s _
  simp [hG, s.2]

lemma rank_le0 {n k : ℕ} (S : Finset (Fin (k+1) → Fin n))
    (hS : ∀ d : (Fin (k+1) → Fin n) → ℝ, (∀ j, j ∉ S → d j = 0) → (∀ i l, marginal d i l = 0) → d = 0)
    (hn : 1 ≤ n) :
    S.card ≤ n * (k+1) - (k+1) + 1 := by
  let L : (S → ℝ) →ₗ[ℝ] (Fin (k+1) × Fin n → ℝ) :=
    { toFun := fun c p => ∑ s : S, if s.1 p.1 = p.2 then c s else 0
      map_add' := by intro a b; ext p; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
      map_smul' := by intro a b; ext p; simp [Finset.mul_sum] }
  let Φ : (Fin (k+1) × Fin n → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
    { toFun := fun v i => ∑ l, v (i, l) - ∑ l, v (0, l)
      map_add' := by intro a b; ext i; simp [Finset.sum_add_distrib]; ring
      map_smul' := by intro a b; ext i; simp [← Finset.mul_sum]; ring }
  have hL : ∀ c, L c ∈ LinearMap.ker Φ := by
    intro c
    rw [LinearMap.mem_ker]
    ext i
    have : ∀ i, ∑ l, L c (i, l) = ∑ s : S, c s := by
      intro i
      show ∑ l, ∑ s : S, (if s.1 i = l then c s else 0) = _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp
    show ∑ l, L c (i, l) - ∑ l, L c (0, l) = 0
    rw [this, this]; simp
  have hinj : Function.Injective (LinearMap.codRestrict (LinearMap.ker Φ) L hL) := by
    intro c c' hcc
    have h0 : L (c - c') = 0 := by
      have := congrArg Subtype.val hcc
      simp only [LinearMap.codRestrict_apply] at this
      rw [map_sub, this, sub_self]
    have := hS (fun j => if h : j ∈ S then (c - c') ⟨j, h⟩ else 0) (by intro j hj; simp [hj])
      (by intro i l; rw [marginal_ext]; exact congrFun h0 (i, l))
    have h2 : c - c' = 0 := by
      ext s
      have := congrFun this s.1
      simpa using this
    exact sub_eq_zero.mp h2
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : k ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    let g : Fin k → (Fin (k+1) → ℝ) := fun i => Pi.single i.succ (1:ℝ)
    have hli : LinearIndependent ℝ g :=
      by simpa [g, Function.comp_def] using
        (Pi.basisFun ℝ (Fin (k+1))).linearIndependent.comp Fin.succ (Fin.succ_injective _)
    have h4 := finrank_span_eq_card hli
    have hsub : Submodule.span ℝ (Set.range g) ≤ LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single (i.succ, ⟨0, hn⟩) (1:ℝ), ?_⟩
      ext j
      have : (0 : Fin (k+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      show ∑ l, (Pi.single (i.succ, (⟨0, hn⟩ : Fin n)) (1:ℝ) : Fin (k+1) × Fin n → ℝ) (j, l) -
        ∑ l, (Pi.single (i.succ, (⟨0, hn⟩ : Fin n)) (1:ℝ) : Fin (k+1) × Fin n → ℝ) (0, l) = g i j
      by_cases hj : j = i.succ
      · subst hj
        simp [g, Pi.single_apply, this, Prod.ext_iff, eq_comm]
      · simp [g, Pi.single_apply, this, Prod.ext_iff, hj]
    have := Submodule.finrank_mono hsub
    simp at h4
    omega
  have h5 := Nat.mul_comm n (k+1)
  have h6 : k + 1 ≤ n * (k+1) := Nat.le_mul_of_pos_left _ hn
  omega

lemma rank_le {n k : ℕ} (S : Finset (Fin k → Fin n))
    (hS : ∀ d : (Fin k → Fin n) → ℝ, (∀ j, j ∉ S → d j = 0) → (∀ i l, marginal d i l = 0) → d = 0) :
    S.card ≤ n * k - k + 1 := by
  cases k with
  | zero =>
    have : S.card ≤ (Finset.univ : Finset (Fin 0 → Fin n)).card := Finset.card_le_univ S
    simpa using this
  | succ k =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty (Fin (k+1) → Fin 0) := ⟨fun f => (f 0).elim0⟩
      have : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [this]
    · exact rank_le0 S hS hn


end OMA.Helper2006

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  refine OMA.Helper2006.rank_le _ ?_
  intro d hd hm
  exact OMA.Helper2006.ext_indep μ P hP d (fun j hj => hd j (by simpa using hj)) hm
