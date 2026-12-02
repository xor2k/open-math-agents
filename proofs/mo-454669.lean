import OMAStatements.S_mo_454669

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ condition p _ P H hHP
  let K : Subgroup G := Subgroup.normalizer (H : Set G) ⊓ (P : Subgroup G)
  have hHK : H ≤ K := le_inf H.le_normalizer hHP
  have hKN : K ≤ Subgroup.normalizer (H : Set G) := inf_le_left
  have hKP : K ≤ (P : Subgroup G) := inf_le_right
  have conj_eq {A : Subgroup G} {g : G} :
      g ∈ Subgroup.normalizer A ↔ MulAut.conj g • A = A :=
    Subgroup.mem_normalizer_iff_map_conj_eq
  obtain ⟨L, hL⟩ := condition H K hHK
  have intersection (g : G) : K ⊓ (MulAut.conj g • L) = H := by
    obtain ⟨k, hk, h⟩ := hL g
    exact h.trans (conj_eq.mp (hKN hk))
  have hKL : K ⊓ L = H := by
    simpa only [map_one, one_smul] using intersection 1
  have hn : Subgroup.normalizer (K : Set G) ≤ Subgroup.normalizer (H : Set G) := by
    intro g hg
    apply conj_eq.mpr
    calc
      MulAut.conj g • H = MulAut.conj g • (K ⊓ L) := by rw [hKL]
      _ = K ⊓ (MulAut.conj g • L) := by rw [Subgroup.smul_inf, conj_eq.mp hg]
      _ = H := intersection g
  have hself : Subgroup.normalizer (K.subgroupOf (P : Subgroup G)) =
      K.subgroupOf (P : Subgroup G) := by
    apply le_antisymm _ Subgroup.le_normalizer
    rw [← Subgroup.subgroupOf_normalizer_eq hKP]
    intro x hx
    exact ⟨hn hx, x.property⟩
  let : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  have htop : K.subgroupOf (P : Subgroup G) = ⊤ :=
    (normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) _ hself
  exact Subgroup.le_normalizer_iff.mp
    ((Subgroup.subgroupOf_eq_top.mp htop).trans hKN)
