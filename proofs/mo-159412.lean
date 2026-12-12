import OMAStatements.S_mo_159412
import Mathlib.Topology.Baire.CompleteMetrizable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159412.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := Ideal.span {((2 : ℕ) : ℤ)}
  letI : I.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr Nat.prime_two.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  obtain ⟨e⟩ := h 2
  haveI : Countable (Localization.AtPrime I) :=
    (IsLocalization.mk'_surjective (S := Localization.AtPrime I) I.primeCompl).countable
  haveI : Countable (ℤ_[2])ˣ :=
    (Units.val_injective.comp e.symm.injective).countable
  let f : (ℤ_[2])ˣ → Set ℚ_[2] := fun u => {((u : ℤ_[2]) : ℚ_[2])}ᶜ
  have hd : Dense (⋂ u, f u) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun _ => dense_compl_singleton _)
  obtain ⟨x, hx, hdist⟩ := hd.exists_dist_lt 1 zero_lt_one
  have hn : ‖x‖ = 1 := by
    apply Eq.trans _ (norm_one (α := ℚ_[2]))
    apply Padic.norm_eq_of_norm_sub_lt_right
    simpa [dist_comm, dist_eq_norm] using hdist
  let z : ℤ_[2] := ⟨x, hn.le⟩
  have hz : IsUnit z := PadicInt.isUnit_iff.mpr hn
  exact Set.mem_iInter.mp hx hz.unit rfl
