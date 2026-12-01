import OMAStatements.S_mo_250205

open MvPolynomial

private abbrev Jet := ℕ →₀ ℕ
private abbrev JetPoly := MvPolynomial Jet ℚ

private noncomputable def shiftLift (i : ℕ) : JetPoly →ₐ[ℚ] TrivSqZeroExt JetPoly JetPoly :=
  aeval fun α : Jet => TrivSqZeroExt.inl (X α) + TrivSqZeroExt.inr (X (α + Finsupp.single i 1))

private lemma shiftLift_fst (i : ℕ) (p : JetPoly) : (shiftLift i p).fst = p := by
  have h : (TrivSqZeroExt.fstHom ℚ JetPoly JetPoly).comp (shiftLift i) =
      AlgHom.id ℚ JetPoly := by
    apply MvPolynomial.algHom_ext
    intro α
    change (shiftLift i (X α)).fst = X α
    simp [shiftLift]
  exact AlgHom.congr_fun h p

private noncomputable def shiftDerivation (i : ℕ) : Derivation ℚ JetPoly JetPoly where
  toLinearMap := ((TrivSqZeroExt.sndHom JetPoly JetPoly).restrictScalars ℚ).comp
    (shiftLift i).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change (shiftLift i (p * q)).snd = p • (shiftLift i q).snd + q • (shiftLift i p).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, shiftLift_fst, shiftLift_fst,
      op_smul_eq_mul, smul_eq_mul q, mul_comm _ q]

private lemma shiftDerivation_X (i : ℕ) (α : Jet) :
    shiftDerivation i (X α) = X (α + Finsupp.single i 1) := by
  change (shiftLift i (X α)).snd = _
  simp [shiftLift]

private lemma shiftDerivation_commute (i j : ℕ) (p : JetPoly) :
    shiftDerivation i (shiftDerivation j p) = shiftDerivation j (shiftDerivation i p) := by
  have h : ⁅shiftDerivation i, shiftDerivation j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro α
    simp [Derivation.commutator_apply, shiftDerivation_X, add_right_comm]
  exact sub_eq_zero.mp (show ⁅shiftDerivation i, shiftDerivation j⁆ p = 0 by rw [h]; rfl)

private def killed (n : ℕ) (α : Jet) : Prop := ∃ k < n, α k ≠ 0

private lemma killed_shift {n : ℕ} {α : Jet} (h : killed n α) (i : ℕ) :
    killed n (α + Finsupp.single i 1) := by
  obtain ⟨k, hk, hα⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [Finsupp.add_apply]
  omega

private noncomputable def specializeJets (n : ℕ) : JetPoly →ₐ[ℚ] JetPoly := by
  classical
  exact aeval fun α : Jet => if killed n α then 0 else X α

private lemma specializeJets_X_of_killed {n : ℕ} {α : Jet} (h : killed n α) :
    specializeJets n (X α) = 0 := by
  simp [specializeJets, h]

private lemma specializeJets_X_of_survives {n : ℕ} {α : Jet} (h : ¬ killed n α) :
    specializeJets n (X α) = X α := by
  simp [specializeJets, h]

-- A shift of a surviving jet can land among the killed jets.
private noncomputable def specializedDerivation (n i : ℕ) : Derivation ℚ JetPoly JetPoly :=
  MvPolynomial.mkDerivation ℚ fun α => specializeJets n (X (α + Finsupp.single i 1))

private lemma specializeJets_intertwines (n i : ℕ) (p : JetPoly) :
    specializeJets n (shiftDerivation i p) = specializedDerivation n i (specializeJets n p) := by
  have hX (α : Jet) :
      specializeJets n (shiftDerivation i (X α)) =
        specializedDerivation n i (specializeJets n (X α)) := by
    by_cases h : killed n α
    · rw [shiftDerivation_X, specializeJets_X_of_killed h,
        specializeJets_X_of_killed (killed_shift h i), map_zero]
    · rw [specializeJets_X_of_survives h, shiftDerivation_X, specializedDerivation, mkDerivation_X]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p α hp => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX]

private lemma specializeJets_comp {n m : ℕ} (h : n ≤ m) :
    (specializeJets m).comp (specializeJets n) = specializeJets m := by
  apply MvPolynomial.algHom_ext
  intro α
  change specializeJets m (specializeJets n (X α)) = specializeJets m (X α)
  by_cases hn : killed n α
  · have hm : killed m α := by
      obtain ⟨k, hk, hα⟩ := hn
      exact ⟨k, hk.trans_le h, hα⟩
    rw [specializeJets_X_of_killed hn, map_zero, specializeJets_X_of_killed hm]
  · rw [specializeJets_X_of_survives hn]

private noncomputable def jetIdeal (n : ℕ) : Ideal JetPoly := RingHom.ker (specializeJets n)

private lemma jetIdeal_strictMono : StrictMono jetIdeal := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply lt_of_le_not_ge
  · intro p hp
    rw [jetIdeal, RingHom.mem_ker] at hp ⊢
    have h := AlgHom.congr_fun (specializeJets_comp (Nat.le_succ n)) p
    change specializeJets (n + 1) (specializeJets n p) = specializeJets (n + 1) p at h
    rw [← h, hp, map_zero]
  · intro h
    let α : Jet := Finsupp.single n 1
    have hnext : X α ∈ jetIdeal (n + 1) := by
      rw [jetIdeal, RingHom.mem_ker]
      exact specializeJets_X_of_killed ⟨n, Nat.lt_succ_self n, by simp [α]⟩
    have hn : ¬ killed n α := by
      rintro ⟨k, hk, hα⟩
      exact hα (Finsupp.single_eq_of_ne hk.ne)
    have hp := h hnext
    rw [jetIdeal, RingHom.mem_ker, specializeJets_X_of_survives hn] at hp
    exact X_ne_zero α hp

theorem OMA.solution : type_of% @OMA.S_mo_250205.main := by
  refine ⟨shiftDerivation, shiftDerivation_commute, shiftDerivation_X,
    jetIdeal, jetIdeal_strictMono, fun n => RingHom.ker_isPrime (specializeJets n), ?_⟩
  intro n i p hp
  rw [jetIdeal, RingHom.mem_ker] at hp ⊢
  rw [specializeJets_intertwines, hp, map_zero]
