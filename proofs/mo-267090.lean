import OMAStatements.S_mo_267090

open OMA.S_mo_267090
open Subgroup

lemma OMA.mo267090_prime_subgroup {G : Type} [Group G] [Finite G]
    (hp : Nat.Prime (Nat.card G)) (B : Subgroup G) (hB : B ≠ ⊥) : B = ⊤ := by
  rcases (Nat.dvd_prime hp).mp (card_subgroup_dvd_card B) with h | h
  · exact (hB (eq_bot_of_card_eq B h)).elim
  · exact eq_top_of_card_eq B h

theorem OMA.solution : type_of% @OMA.S_mo_267090.main := by
  intro G _ _ p _ hp A hA hcentral hprime
  constructor
  · have hn : NormalizerCondition G :=
      @Group.normalizerCondition_of_isNilpotent G _ hp.isNilpotent
    exact SetLike.exists_of_lt (hn A (lt_top_iff_ne_top.mpr hA))
  · intro x hx a ha
    constructor
    · intro hax
      by_contra haz
      let N : Subgroup A := (center G).subgroupOf A
      let B : Subgroup A := (centralizer ({x} : Set G)).subgroupOf A
      let q := QuotientGroup.mk' N
      have hker : q.ker = N := QuotientGroup.ker_mk' N
      have hkerB : q.ker ≤ B := by
        rw [hker]
        intro b hb
        change (b : G) ∈ center G at hb
        change (b : G) ∈ centralizer ({x} : Set G)
        exact mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hb y
      have haB : (⟨a, ha⟩ : A) ∈ B := by
        change a ∈ centralizer ({x} : Set G)
        apply mem_centralizer_iff.mpr
        intro y hy
        obtain rfl : y = x := Set.mem_singleton_iff.mp hy
        exact hax.eq.symm
      have hmap : B.map q ≠ ⊥ := by
        intro h
        have hmem := (Subgroup.map_eq_bot_iff B).mp h haB
        rw [hker] at hmem
        exact haz hmem
      have htop : B.map q = ⊤ := OMA.mo267090_prime_subgroup hprime _ hmap
      have hB : B = ⊤ := by
        rw [← Subgroup.comap_map_eq_self hkerB, htop, Subgroup.comap_top]
      apply hx
      rw [← hcentral]
      apply mem_centralizer_iff.mpr
      intro b hb
      have hbB : (⟨b, hb⟩ : A) ∈ B := by
        rw [hB]
        exact mem_top _
      exact (mem_centralizer_iff.mp (show b ∈ centralizer ({x} : Set G) from hbB)
        x (Set.mem_singleton x)).symm
    · intro haz
      exact (mem_center_iff.mp haz x).symm
