import OMAStatements.S_arxiv_2611_08796

open OMA.S_arxiv_2611_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq₀ hq₁ hq_neg₁
  let c := s⁻¹ * (q - q⁻¹)
  have hs₀ : s ≠ 0 := by
    intro h
    apply hq₀
    rw [← hs, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hc : c ≠ 0 := by
    apply mul_ne_zero (inv_ne_zero hs₀)
    apply sub_ne_zero.mpr
    intro h
    apply (sq_ne_one_iff.mpr ⟨hq₁, hq_neg₁⟩)
    calc
      q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := congrArg (q * ·) h
      _ = 1 := mul_inv_cancel₀ hq₀

  let adjacent : Set (Triangular n q s) :=
    {a | ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h}
  let S := Algebra.adjoin ℂ adjacent
  change S = ⊤
  have adjacent_mem (i j : Fin n) (h : i < j) (hadj : i.val + 1 = j.val) :
      entry q s i j h ∈ S :=
    Algebra.subset_adjoin ⟨i, j, h, hadj, rfl⟩
  have entry_mem (j : Fin n) (i : Fin n) (hij : i < j) : entry q s i j hij ∈ S := by
    generalize hd : j.val - i.val = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases hadj : i.val + 1 = j.val
      · exact adjacent_mem i j hij hadj
      have hlt : i.val < j.val := hij
      have hmid : i.val + 1 < j.val := by omega
      let k : Fin n := ⟨i.val + 1, hmid.trans j.isLt⟩
      have hik : i < k := Nat.lt_succ_self _
      have hkj : k < j := hmid
      have hshort : j.val - k.val < d := by
        change j.val - (i.val + 1) < d
        omega
      have hik_mem := adjacent_mem i k hik rfl
      have hkj_mem := ih (j.val - k.val) hshort k hkj rfl
      have hchain : entry q s i k hik * entry q s k j hkj =
          q⁻¹ • (entry q s k j hkj * entry q s i k hik) + c • entry q s i j hij := by
        simpa only [map_mul, map_add, map_smul] using
          RingQuot.mkAlgHom_rel ℂ (Relations.chain (q := q) (s := s) i k j hik hkj)
      have hscaled : c • entry q s i j hij ∈ S := by
        rw [eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hchain.symm)]
        exact S.sub_mem (S.mul_mem hik_mem hkj_mem)
          (S.smul_mem (S.mul_mem hkj_mem hik_mem) q⁻¹)
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using S.smul_mem hscaled c⁻¹

  let π := RingQuot.mkAlgHom ℂ (Relations n q s)
  have htop : Algebra.adjoin ℂ (Set.range (π ∘ FreeAlgebra.ι ℂ)) = ⊤ := by
    rw [Set.range_comp, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
    exact (AlgHom.range_eq_top π).mpr (RingQuot.mkAlgHom_surjective ℂ _)
  apply top_unique
  rw [← htop]
  apply Algebra.adjoin_le
  rintro _ ⟨a, rfl⟩
  exact entry_mem a.val.2 a.val.1 a.property
