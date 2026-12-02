import OMAStatements.S_mo_61342

namespace AugmentationCounterexample

open OMA.S_mo_61342 Equiv

private abbrev Sym (n : ℕ) := Perm (Fin n)

private def doubleSwap : Sym 4 := swap 0 1 * swap 2 3
private def doubleSwap' : Sym 4 := swap 0 2 * swap 1 3
private def doubleSwap'' : Sym 4 := swap 0 3 * swap 1 2

-- adapted from `char_eq_of_isConj` in proofs/mo-341846.lean
private theorem character_conj {G : Type*} [Group G] (V : FDRep ℂ G)
    {a b : G} (h : IsConj a b) : V.character a = V.character b := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp h
  exact (V.char_conj a x).symm

/-- A projection onto one of the nontrivial eigenspaces for the Klein four subgroup
has trace one fourth of the difference between the dimension and the double-transposition value. -/
private theorem character_difference (V : FDRep ℂ (Sym 4)) :
    ∃ d : ℕ, V.character 1 - V.character doubleSwap = 4 * (d : ℂ) := by
  have hab : doubleSwap * doubleSwap' = doubleSwap'' := by decide
  have hba : doubleSwap' * doubleSwap = doubleSwap'' := by decide
  have hac : doubleSwap * doubleSwap'' = doubleSwap' := by decide
  have hca : doubleSwap'' * doubleSwap = doubleSwap' := by decide
  have hbc : doubleSwap' * doubleSwap'' = doubleSwap := by decide
  have hcb : doubleSwap'' * doubleSwap' = doubleSwap := by decide
  have haa : doubleSwap * doubleSwap = 1 := by decide
  have hbb : doubleSwap' * doubleSwap' = 1 := by decide
  have hcc : doubleSwap'' * doubleSwap'' = 1 := by decide
  have conjB : doubleSwap = swap (1 : Fin 4) 2 * doubleSwap' * (swap 1 2)⁻¹ := by decide
  have conjC : doubleSwap = swap (1 : Fin 4) 3 * doubleSwap'' * (swap 1 3)⁻¹ := by decide
  have traceB : V.character doubleSwap = V.character doubleSwap' :=
    (character_conj V (isConj_iff.mpr ⟨swap 1 2, conjB.symm⟩)).symm
  have traceC : V.character doubleSwap = V.character doubleSwap'' :=
    (character_conj V (isConj_iff.mpr ⟨swap 1 3, conjC.symm⟩)).symm
  let P : Module.End ℂ V :=
    (4 : ℂ)⁻¹ • (1 + V.ρ doubleSwap - V.ρ doubleSwap' - V.ρ doubleSwap'')
  have hP : IsIdempotentElem P := by
    change P * P = P
    dsimp [P]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add,
      one_mul, mul_one, ← map_mul, hab, hba, hac, hca, hbc, hcb, haa, hbb, hcc, map_one]
    module
  refine ⟨Module.finrank ℂ (LinearMap.range P), ?_⟩
  have htrace := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP).trace
  change LinearMap.trace ℂ V P = _ at htrace
  have hformula : LinearMap.trace ℂ V P =
      (4 : ℂ)⁻¹ * (V.character 1 - V.character doubleSwap) := by
    dsimp [P]
    simp only [map_smul, map_sub, map_add, ← V.ρ.map_one, FDRep.character, smul_eq_mul]
    unfold FDRep.character at traceB traceC
    rw [← traceB, ← traceC]
    ring
  rw [hformula] at htrace
  linear_combination 4 * htrace

private theorem virtual_values (f : repRing (Sym 4)) :
    ∃ d q : ℤ, f.1 1 = (d : ℂ) ∧ f.1 doubleSwap = (d : ℂ) + 4 * (q : ℂ) := by
  rcases f with ⟨f, hf⟩
  change f ∈ Subring.closure (Set.range fun V : FDRep ℂ (Sym 4) => V.character) at hf
  change ∃ d q : ℤ, f 1 = (d : ℂ) ∧ f doubleSwap = (d : ℂ) + 4 * (q : ℂ)
  induction hf using Subring.closure_induction with
  | mem f hf =>
    obtain ⟨V, rfl⟩ := hf
    obtain ⟨q, hq⟩ := character_difference V
    refine ⟨Module.finrank ℂ V, -(q : ℤ), ?_, ?_⟩
    · simp
    · push_cast
      rw [← FDRep.char_one]
      linear_combination -hq
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | one => exact ⟨1, 0, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨d, q, hf₁, hf₂⟩ := hf
    obtain ⟨e, r, hg₁, hg₂⟩ := hg
    refine ⟨d + e, q + r, ?_, ?_⟩
    · simp [hf₁, hg₁]
    · simp only [Pi.add_apply, hf₂, hg₂, Int.cast_add]
      ring
  | neg f _ hf =>
    obtain ⟨d, q, hf₁, hf₂⟩ := hf
    refine ⟨-d, -q, ?_, ?_⟩
    · simp [hf₁]
    · simp only [Pi.neg_apply, hf₂, Int.cast_neg]
      ring
  | mul f g _ _ hf hg =>
    obtain ⟨d, q, hf₁, hf₂⟩ := hf
    obtain ⟨e, r, hg₁, hg₂⟩ := hg
    refine ⟨d * e, d * r + e * q + 4 * q * r, ?_, ?_⟩
    · simp [hf₁, hg₁]
    · simp only [Pi.mul_apply, hf₂, hg₂, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring

private theorem augmentation_value {f : repRing (Sym 4)} (hf : f ∈ augIdeal (Sym 4)) :
    ∃ q : ℤ, f.1 doubleSwap = 4 * (q : ℂ) := by
  obtain ⟨d, q, hd, hq⟩ := virtual_values f
  change f.1 1 = 0 at hf
  rw [← hd, hf, zero_add] at hq
  exact ⟨q, hq⟩

private theorem square_value {f : repRing (Sym 4)} (hf : f ∈ augIdeal (Sym 4) ^ 2) :
    ∃ q : ℤ, f.1 doubleSwap = 16 * (q : ℂ) := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro x hx y hy
    obtain ⟨q, hq⟩ := augmentation_value hx
    obtain ⟨r, hr⟩ := augmentation_value hy
    refine ⟨q * r, ?_⟩
    change x.1 doubleSwap * y.1 doubleSwap = _
    rw [hq, hr, Int.cast_mul]
    ring
  · intro x y ⟨q, hq⟩ ⟨r, hr⟩
    refine ⟨q + r, ?_⟩
    change x.1 doubleSwap + y.1 doubleSwap = _
    rw [hq, hr, Int.cast_add, mul_add]

private def transposition : Sym 2 := swap 0 1

private noncomputable def signRepresentation : FDRep ℂ (Sym 2) :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Perm.sign)))

private theorem sign_value (s : Sym 2) :
    signRepresentation.character s = (↑(↑(Perm.sign s) : ℤ) : ℂ) := by
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (↑(↑(Perm.sign s) : ℤ))) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]
  simp

private noncomputable def witness : repRing (Sym 2) :=
  ⟨signRepresentation.character, Subring.subset_closure ⟨signRepresentation, rfl⟩⟩ - 1

private theorem witness_at_one : witness.1 1 = 0 := by
  change signRepresentation.character 1 - 1 = 0
  rw [sign_value]
  simp

private theorem witness_at_transposition : witness.1 transposition = -2 := by
  change signRepresentation.character transposition - 1 = -2
  rw [sign_value, transposition, Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

private theorem induced_value : indExtTensor witness.1 witness.1 doubleSwap = 8 := by
  have twoPermutations : ∀ x : Sym 2, x = 1 ∨ x = transposition := by decide
  have emb : symProdEmb 2 2 (transposition, transposition) = doubleSwap := by decide
  have inner (x : Sym 4) :
      (∑ p : Sym 2 × Sym 2,
        if symProdEmb 2 2 p = x⁻¹ * doubleSwap * x then witness.1 p.1 * witness.1 p.2 else 0) =
      if doubleSwap = x⁻¹ * doubleSwap * x then (4 : ℂ) else 0 := by
    rw [Finset.sum_eq_single (transposition, transposition)]
    · rw [emb, witness_at_transposition]
      norm_num
    · rintro ⟨p, q⟩ _ hpq
      rcases twoPermutations p with rfl | rfl <;> rcases twoPermutations q with rfl | rfl
      · simp [witness_at_one]
      · simp [witness_at_one]
      · simp [witness_at_one]
      · exact (hpq rfl).elim
    · simp
  have cardCentralizer :
      (Finset.univ.filter (fun x : Sym 4 => doubleSwap = x⁻¹ * doubleSwap * x)).card = 8 := by
    decide
  have cardSubgroup : Fintype.card (Sym 2 × Sym 2) = 4 := by decide
  unfold indExtTensor
  simp_rw [inner, ← Finset.sum_filter]
  rw [Finset.sum_const, cardCentralizer, cardSubgroup]
  norm_num

end AugmentationCounterexample

open OMA.S_mo_61342 AugmentationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61342.main) := by
  intro h
  have hw : witness ∈ augIdeal (Sym 2) ^ 1 := by
    rw [pow_one]
    exact witness_at_one
  obtain ⟨z, hz, hzI⟩ := h 2 2 1 1 (by decide) (by decide) (by decide) (by decide)
    witness hw witness hw
  obtain ⟨q, hq⟩ := square_value hzI
  rw [hz, induced_value] at hq
  have hq' : (8 : ℤ) = 16 * q := by exact_mod_cast hq
  omega
