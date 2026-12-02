import OMAStatements.S_mo_95329

theorem OMA.solution : type_of% @OMA.S_mo_95329.main := by
  intro n σ
  let H := Subgroup.closure ({σ} : Set (Equiv.Perm (Fin n)))
  have hσ : σ ∈ H := Subgroup.mem_closure_singleton_self σ
  let powers : Fin (orderOf σ) → H := fun i => ⟨σ ^ i.val, H.pow_mem hσ i.val⟩
  have injective : Function.Injective powers := by
    intro i j hij
    apply Fin.ext
    exact pow_injOn_Iio_orderOf i.isLt j.isLt (congrArg Subtype.val hij)
  have surjective : Function.Surjective powers := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_closure_singleton.mp x.property
    let r := k % (orderOf σ : ℤ)
    have hpos : (0 : ℤ) < (orderOf σ : ℤ) := by exact_mod_cast orderOf_pos σ
    have hr : 0 ≤ r := Int.emod_nonneg _ hpos.ne'
    have hr' : r < (orderOf σ : ℤ) := Int.emod_lt_of_pos _ hpos
    have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    have hlt : r.toNat < orderOf σ := by exact_mod_cast hcast ▸ hr'
    refine ⟨⟨r.toNat, hlt⟩, Subtype.ext ?_⟩
    change σ ^ r.toNat = x.val
    rw [← zpow_natCast, hcast, zpow_mod_orderOf, hk]
  simpa using Nat.card_congr (Equiv.ofBijective powers ⟨injective, surjective⟩).symm
