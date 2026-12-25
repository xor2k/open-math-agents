import OMAStatements.S_mo_432966
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_432966

theorem relIndex_iff {G : Type} [Group G] (H : Subgroup G) (g : G) :
    (Subgroup.zpowers g).relIndex H ≠ 0 ↔
      ∃ S : Set G, S.Finite ∧ ∀ h ∈ H, ∃ m : ℤ, ∃ s ∈ S, h = g ^ m * s := by
  constructor
  · intro hi
    have : ((Subgroup.zpowers g).subgroupOf H).FiniteIndex := ⟨hi⟩
    have hf : Finite (H ⧸ (Subgroup.zpowers g).subgroupOf H) := inferInstance
    refine ⟨Set.range (fun q : H ⧸ (Subgroup.zpowers g).subgroupOf H => ((q.out : H) : G)⁻¹),
      Set.finite_range _, ?_⟩
    intro h hh
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((Subgroup.zpowers g).subgroupOf H)
      (⟨h, hh⟩⁻¹ : H)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 k.2)
    refine ⟨j, _, ⟨QuotientGroup.mk (⟨h, hh⟩⁻¹ : H), rfl⟩, ?_⟩
    dsimp only
    rw [hk, hj]
    simp
  · rintro ⟨S, hS, h⟩
    have : Finite S := hS
    choose! m s hs he using h
    have hf : Finite (H ⧸ (Subgroup.zpowers g).subgroupOf H) := by
      refine Finite.of_injective
        (fun q => (⟨s ((q.out : H) : G)⁻¹, hs _ (H.inv_mem q.out.2)⟩ : S)) ?_
      intro p q hpq
      have hpq' : s ((p.out : H) : G)⁻¹ = s ((q.out : H) : G)⁻¹ := congrArg Subtype.val hpq
      have h1 := he _ (H.inv_mem p.out.2)
      have h2 := he _ (H.inv_mem q.out.2)
      rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq,
        Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff]
      refine ⟨m ((p.out : H) : G)⁻¹ - m ((q.out : H) : G)⁻¹, ?_⟩
      have h3 : ((q.out : H) : G) = (g ^ m ((q.out : H) : G)⁻¹ * s ((q.out : H) : G)⁻¹)⁻¹ := by
        rw [← h2, inv_inv]
      calc g ^ (m ((p.out : H) : G)⁻¹ - m ((q.out : H) : G)⁻¹)
          = (g ^ m ((p.out : H) : G)⁻¹ * s ((p.out : H) : G)⁻¹) *
            (g ^ m ((q.out : H) : G)⁻¹ * s ((q.out : H) : G)⁻¹)⁻¹ := by
              rw [hpq', zpow_sub]; group
        _ = _ := by rw [← h1, ← h3]; rfl
    exact Subgroup.index_ne_zero_of_finite

theorem forward {G X : Type} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (H : Subgroup G) (g : G) (x : X)
    (hp : OrbitProper g x) (hw : WPD g x) (ha : PreservesAxis H g x) (hg : g ∈ H) :
    ∃ S : Set G, S.Finite ∧ ∀ h ∈ H, ∃ m : ℤ, ∃ s ∈ S, h = g ^ m * s := by
  obtain ⟨D, hD⟩ := ha
  obtain ⟨N, hN⟩ := hw (2 * D)
  let A : ℤ → Set G := fun k =>
    {a | dist (a • x) x ≤ D ∧ dist (a • g ^ N • x) (g ^ k • x) ≤ D}
  have hA : ∀ k, (A k).Finite := by
    intro k
    rcases (A k).eq_empty_or_nonempty with h | ⟨a, ha1, ha2⟩
    · rw [h]; exact Set.finite_empty
    · refine (hN.image (fun b => a * b)).subset ?_
      rintro b ⟨hb1, hb2⟩
      refine ⟨a⁻¹ * b, ⟨?_, ?_⟩, by simp⟩
      · rw [← dist_smul a, smul_smul, mul_inv_cancel_left]
        linarith [dist_triangle_right (a • x) (b • x) x]
      · rw [← dist_smul a, smul_smul a (a⁻¹ * b), mul_inv_cancel_left]
        linarith [dist_triangle_right (a • g ^ N • x) (b • g ^ N • x) (g ^ k • x)]
  refine ⟨⋃ k ∈ {k : ℤ | dist x (g ^ k • x) ≤ dist x (g ^ N • x) + 2 * D}, A k,
    (hp _).biUnion (fun k _ => hA k), ?_⟩
  intro h hh
  obtain ⟨m, hm⟩ := hD h hh 0
  have hh' : g ^ (-m) * h ∈ H := H.mul_mem (H.zpow_mem hg _) hh
  obtain ⟨k, hk⟩ := hD _ hh' N
  rw [zpow_natCast] at hk
  have h1 : dist ((g ^ (-m) * h) • x) x ≤ D := by
    rw [← dist_smul (g ^ m), smul_smul, zpow_neg, mul_inv_cancel_left]
    simpa using hm
  refine ⟨m, g ^ (-m) * h, ?_, by simp⟩
  refine Set.mem_biUnion (x := k) ?_ ⟨h1, hk⟩
  have h2 := dist_smul (g ^ (-m) * h) x (g ^ N • x)
  have h3 := dist_triangle4 x ((g ^ (-m) * h) • x) ((g ^ (-m) * h) • g ^ N • x) (g ^ k • x)
  rw [dist_comm x ((g ^ (-m) * h) • x)] at h3
  show dist x (g ^ k • x) ≤ _
  linarith

theorem backward {G X : Type} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (H : Subgroup G) (g : G) (x : X) (hg : g ∈ H)
    (h : ∃ S : Set G, S.Finite ∧ ∀ h ∈ H, ∃ m : ℤ, ∃ s ∈ S, h = g ^ m * s) :
    PreservesAxis H g x := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨D, hD⟩ := (hS.image (fun s => dist (s • x) x)).bddAbove
  refine ⟨D, fun a ha n => ?_⟩
  obtain ⟨m, s, hs, he⟩ := h (a * g ^ n) (H.mul_mem ha (H.zpow_mem hg _))
  refine ⟨m, ?_⟩
  rw [smul_smul, he, mul_smul, dist_smul]
  exact hD ⟨s, hs, rfl⟩

theorem infinite_order {G X : Type} [Group G] [PseudoMetricSpace X] [MulAction G X]
    (g : G) (x : X) (hp : OrbitProper g x) (n : ℤ) (hn : n ≠ 0) : g ^ n ≠ 1 := by
  intro h
  refine Set.infinite_range_of_injective (mul_right_injective₀ hn) ((hp 0).subset ?_)
  rintro _ ⟨k, rfl⟩
  show dist x (g ^ (n * k) • x) ≤ 0
  rw [zpow_mul, h]
  simp

theorem stab (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (M.val.mulVec ![1, 0] = ![1, 0] ∨ M.val.mulVec ![1, 0] = -![1, 0]) ↔
        ∃ n : ℤ, M = ModularGroup.T ^ n ∨ M = -ModularGroup.T ^ n := by
  constructor
  · have hd := M.det_coe
    rw [Matrix.det_fin_two] at hd
    rintro (h | h)
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      refine ⟨M.val 0 1, Or.inl ?_⟩
      ext i j
      rw [ModularGroup.coe_T_zpow]
      simp [h0, h1] at hd
      fin_cases i <;> fin_cases j <;> simp [h0, h1, hd]
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      refine ⟨-M.val 0 1, Or.inr ?_⟩
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      simp [h0, h1] at hd
      have hd' : M.val 1 1 = -1 := by linarith
      fin_cases i <;> fin_cases j <;> simp [h0, h1, hd']
  · rintro ⟨n, rfl | rfl⟩
    · left
      rw [ModularGroup.coe_T_zpow]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · right
      rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_432966.main := by
  refine ⟨?_, OMA_Helpers.stab, ?_⟩
  · intro G X _ _ _ _ H g x hg hp hw
    refine ⟨OMA_Helpers.infinite_order g x hp, ?_⟩
    rw [OMA_Helpers.relIndex_iff H g]
    exact ⟨fun ha => OMA_Helpers.forward H g x hp hw ha hg, OMA_Helpers.backward H g x hg⟩
  · intro n hn h
    have h1 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => M.val 0 1) h
    rw [ModularGroup.coe_T_zpow] at h1
    simp at h1
    exact hn h1
