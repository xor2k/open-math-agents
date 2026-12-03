import OMAStatements.S_arxiv_2202_08169
import Mathlib

private lemma powerWord_add_mul_card {G : Type} [Group G] [Fintype G] (g : List G) (n j : ℤ) :
    OMA.S_arxiv_2202_08169.powerWord g (n + (Fintype.card G : ℤ) * j) =
      OMA.S_arxiv_2202_08169.powerWord g n := by
  unfold OMA.S_arxiv_2202_08169.powerWord
  congr 1
  apply List.map_congr_left
  intro x _
  rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]

private lemma map_powerWord {G H : Type} [Group G] [Group H] (f : G →* H) (g : List G) (k : ℤ) :
    f (OMA.S_arxiv_2202_08169.powerWord g k) =
      OMA.S_arxiv_2202_08169.powerWord (g.map f) k := by
  unfold OMA.S_arxiv_2202_08169.powerWord
  rw [MonoidHom.map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [map_zpow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  refine ⟨?_, ?_⟩
  · intro hfin
    have : Fintype G := Fintype.ofFinite G
    refine ⟨Fintype.card G, Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
    intro n
    have h := powerWord_add_mul_card g n 1
    rw [mul_one] at h
    rw [h]
  · intro hrf n hn
    have hnot : ¬ OMA.S_arxiv_2202_08169.powerWord g n ∈ (⊥ : Subgroup G) := by
      simpa using hn
    rw [← Group.ResiduallyFinite.iInf_eq_bot (G := G), Subgroup.mem_iInf] at hnot
    push Not at hnot
    rcases hnot with ⟨H, hH⟩
    let f := QuotientGroup.mk' H.toSubgroup
    have : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
    refine ⟨Fintype.card (G ⧸ H.toSubgroup), Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
    intro j hj
    apply hH
    rw [← QuotientGroup.eq_one_iff]
    change f (OMA.S_arxiv_2202_08169.powerWord g n) = 1
    rw [map_powerWord, ← powerWord_add_mul_card (g.map f) n j, ← map_powerWord, hj, map_one]
