import OMAStatements.S_mo_321543

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro h
  constructor
  · have hlim := (h ℵ₀ le_rfl).mp isSuccLimit_aleph0
    have hfin (n : ℕ) : ℵ_ (n : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀ := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, aleph_zero]
        exact cantor _
      | succ n ih =>
        rw [Nat.cast_succ, ← succ_eq_add_one, aleph_succ]
        exact hlim.succ_lt ih
    apply lt_of_le_of_ne
    · apply (isNormal_aleph.le_iff_forall_le isSuccLimit_omega0).2
      intro o ho
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
      exact (hfin n).le
    · intro heq
      have hcof := lt_cof_ord_power (a := ℵ₀) le_rfl Cardinal.one_lt_two
      rw [← heq, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at hcof
      exact lt_irrefl _ hcof
  · have hs : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
      isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit
    have hb : ℵ₀ < ℶ_ (ω : Ordinal.{0}) := by
      rw [← beth_zero, beth_lt_beth]
      exact omega0_pos
    refine ⟨_, hs, ⟨hb.le, ?_⟩, ?_⟩
    · have hcof : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ :=
        (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0).trans
          cof_omega0
      exact hcof.trans_ne hb.ne
    · exact ((h _ hb.le).mp hs.isSuccLimit).succ_lt (cantor _)
