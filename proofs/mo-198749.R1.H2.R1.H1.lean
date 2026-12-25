import OMAReductions.R_mo_198749_R1_H2_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1.H1 := by
  intro n p hp hhalf G htrans ⟨g, hg, hgc, hgp⟩
  haveI : MulAction.IsPretransitive G (Fin n) := htrans
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := fun {B} hB => ?_ }
  by_contra hnt
  rw [MulAction.IsTrivialBlock, not_or] at hnt
  obtain ⟨hnsub, hne_univ⟩ := hnt
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hgp]; exact hp.pos)
  obtain ⟨y, hy⟩ := (Set.not_subsingleton_iff.mp hnsub).nonempty
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y x
  let B' : Set (Fin n) := h • B
  have hB' : MulAction.IsBlock G B' := hB.translate h
  have hxB' : x ∈ B' := ⟨y, hy, hh⟩
  have hB'ne_univ : B' ≠ Set.univ := fun hu => hne_univ <|
    Set.eq_univ_of_forall fun z => by
      have hz' : h • z ∈ B' := hu.symm ▸ Set.mem_univ (h • z)
      obtain ⟨w, hw, hwz⟩ := hz'
      exact (MulAction.injective h hwz) ▸ hw
  have hB'2 : B'.ncard * 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    exact hB'ne_univ (hB'.eq_univ_of_card_lt (by rwa [Nat.card_fin]))
  have hB'ltp : B'.ncard < p := by omega
  let g' : G := ⟨g, hg⟩
  have hord : orderOf g = p := by rw [hgc.orderOf, hgp]
  have hnot_fix : g' • B' ≠ B' := by
    intro hfix
    have hsub : (g.support : Set (Fin n)) ⊆ B' := by
      intro z hz
      obtain ⟨k, rfl⟩ := hgc.exists_pow_eq (Equiv.Perm.mem_support.mp hx)
        (Equiv.Perm.mem_support.mp (Finset.mem_coe.mp hz))
      have hpow : (g' ^ k) • B' = B' :=
        MulAction.mem_stabilizer_iff.mp (pow_mem (MulAction.mem_stabilizer_iff.mpr hfix) k)
      rw [← hpow]
      exact ⟨x, hxB', by simp only [Subgroup.smul_def, Subgroup.coe_pow, Equiv.Perm.smul_def, g']⟩
    have hle : p ≤ B'.ncard := by
      rw [← hgp, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hpow_ne : ∀ k : ℕ, 0 < k → k < p → (g' ^ k) • B' ≠ B' := by
    intro k hk0 hkp hkfix
    have hcop : k.Coprime (orderOf g) := by
      rw [hord]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    have hm' : (g' ^ k) ^ m = g' :=
      Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_pow]; exact hm)
    have hstab : g' ∈ MulAction.stabilizer G B' := by
      rw [← hm']
      exact pow_mem (MulAction.mem_stabilizer_iff.mpr hkfix) m
    exact hnot_fix (MulAction.mem_stabilizer_iff.mp hstab)
  let f : Fin p → Set (Fin n) := fun i => (g' ^ i.val) • B'
  have hfinj : Function.Injective f := by
    intro i j hij
    have hlt_abs : ∀ a b : Fin p, a.val < b.val → f a = f b → False := by
      intro a b hab heq
      apply hpow_ne (b.val - a.val) (Nat.sub_pos_of_lt hab) (by omega)
      have hsplit : g' ^ b.val = g' ^ a.val * g' ^ (b.val - a.val) := by
        rw [← pow_add, Nat.add_sub_of_le hab.le]
      have h1 : (g' ^ a.val) • ((g' ^ (b.val - a.val)) • B') = (g' ^ a.val) • B' := by
        rw [smul_smul, ← hsplit]
        exact heq.symm
      simpa only [inv_smul_smul] using congrArg ((g' ^ a.val)⁻¹ • ·) h1
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hlt_abs i j hlt hij).elim
    · exact Fin.ext heq
    · exact (hlt_abs j i hgt hij.symm).elim
  have horb_ge : p ≤ (MulAction.orbit G B').ncard := by
    have hsub : Set.range f ⊆ MulAction.orbit G B' := by
      rintro _ ⟨i, rfl⟩
      exact ⟨g' ^ i.val, rfl⟩
    calc p = Nat.card (Fin p) := (Nat.card_fin p).symm
      _ = (Set.range f).ncard := (Set.ncard_range_of_injective hfinj).symm
      _ ≤ (MulAction.orbit G B').ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hB'sub : B'.Subsingleton :=
    hB'.subsingleton_of_card_lt (by rw [Nat.card_fin]; omega)
  exact hnsub ((MulAction.injective h).subsingleton_image_iff.mp (by rwa [Set.image_smul]))
