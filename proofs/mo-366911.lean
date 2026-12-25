import OMAStatements.S_mo_366911

/-!
# Proof for mo-366911
-/

open OMA.S_mo_366911 TopologicalSpace

private lemma coprime_hom_trivial {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q]
    (hcop : Nat.Coprime p (Fintype.card Q))
    (φ : Q →* Multiplicative (ZMod p)) : φ = 1 := by
  ext q
  have h1 : φ q ^ Fintype.card Q = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : φ q ^ p = 1 := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (φ q)) = 1
    simp [CharP.cast_eq_zero]
  have hord_dvd_q : orderOf (φ q) ∣ Fintype.card Q := orderOf_dvd_of_pow_eq_one h1
  have hord_dvd_p : orderOf (φ q) ∣ p := orderOf_dvd_of_pow_eq_one h2
  have hord_eq_one : orderOf (φ q) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hord_dvd_p hord_dvd_q
  exact orderOf_eq_one_iff.mp hord_eq_one

private def prod_hom_equiv_zmod {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q]
    (hcop : Nat.Coprime p (Fintype.card Q)) :
    (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) ≃ ZMod p :=
  { toFun := fun φ => Multiplicative.toAdd (φ (Multiplicative.ofAdd 1, 1))
    invFun := fun a =>
      { toFun := fun x => Multiplicative.ofAdd (a * Multiplicative.toAdd x.1)
        map_one' := by simp
        map_mul' := fun x y => by
          change Multiplicative.ofAdd (a * (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1)) =
            Multiplicative.ofAdd (a * Multiplicative.toAdd x.1 + a * Multiplicative.toAdd y.1)
          rw [mul_add] }
    left_inv := fun φ => by
      ext ⟨x, q⟩
      have hq : φ (1, q) = 1 := by
        have htriv := coprime_hom_trivial hcop (φ.comp (MonoidHom.inr _ _))
        have := congrArg (fun f => f q) htriv
        simpa using this
      have hx : Multiplicative.toAdd (φ (x, 1)) =
          Multiplicative.toAdd (φ (Multiplicative.ofAdd 1, 1)) * Multiplicative.toAdd x := by
        set ψ : ZMod p →+ ZMod p :=
          { toFun := fun t => Multiplicative.toAdd (φ (Multiplicative.ofAdd t, 1))
            map_zero' := by
              change Multiplicative.toAdd (φ 1) = 0
              simp
            map_add' := fun a b => by
              have : (Multiplicative.ofAdd (a + b), (1 : Q)) =
                  (Multiplicative.ofAdd a, 1) * (Multiplicative.ofAdd b, 1) := by
                ext <;> simp
              rw [this, map_mul]
              rfl }
        have hcast : ((Multiplicative.toAdd x).val : ZMod p) = Multiplicative.toAdd x := by
          simp [ZMod.natCast_zmod_val]
        have hnat : ψ ((Multiplicative.toAdd x).val • (1 : ZMod p)) =
            (Multiplicative.toAdd x).val • ψ 1 := map_nsmul ψ _ _
        have hlin : ψ (Multiplicative.toAdd x) = Multiplicative.toAdd x * ψ 1 := by
          simpa [nsmul_eq_mul, hcast] using hnat
        simpa [ψ, mul_comm] using hlin
      have hsplit : (x, q) = (x, 1) * (1, q) := by ext <;> simp
      rw [hsplit]
      change Multiplicative.toAdd (Multiplicative.ofAdd
          (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1, 1)) * Multiplicative.toAdd (x * 1))) =
        Multiplicative.toAdd (φ ((x, 1) * (1, q)))
      rw [mul_one, map_mul φ, hq, mul_one]
      exact hx.symm
    right_inv := fun a => by simp }

theorem OMA.solution : type_of% @OMA.S_mo_366911.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Opens X is Boolean iff every open set is closed
    intro X _
    constructor
    · intro h U hU
      have hsup : (⟨U, hU⟩ : Opens X) ⊔ (⟨U, hU⟩ : Opens X)ᶜ = ⊤ := h ⟨U, hU⟩
      have heq : Uᶜ = (((⟨U, hU⟩ : Opens X)ᶜ : Opens X) : Set X) := by
        ext x
        constructor
        · intro hx
          have hmem : x ∈ ((⟨U, hU⟩ : Opens X) ⊔ (⟨U, hU⟩ : Opens X)ᶜ : Opens X) := by
            rw [hsup]; trivial
          rw [Opens.mem_sup] at hmem
          rcases hmem with hxu | hxi
          · exact False.elim (hx hxu)
          · exact hxi
        · intro hx
          have : (⟨U, hU⟩ : Opens X) ⊓ (⟨U, hU⟩ : Opens X)ᶜ = ⊥ := inf_compl_eq_bot
          intro hxu
          have hbot : x ∈ ((⟨U, hU⟩ : Opens X) ⊓ (⟨U, hU⟩ : Opens X)ᶜ : Opens X) := ⟨hxu, hx⟩
          rw [this] at hbot
          exact hbot
      rw [← isOpen_compl_iff, heq]
      exact (⟨U, hU⟩ : Opens X)ᶜ.isOpen
    · intro hcl U
      apply Opens.ext
      ext x
      change x ∈ (U ⊔ Uᶜ : Opens X) ↔ x ∈ (⊤ : Opens X)
      rw [Opens.mem_sup]
      simp only [Opens.mem_top, iff_true]
      by_cases hx : x ∈ (U : Set X)
      · exact Or.inl hx
      · refine Or.inr ?_
        have hopen : IsOpen (U : Set X)ᶜ := isOpen_compl_iff.mpr (hcl U U.isOpen)
        have hle : (⟨(U : Set X)ᶜ, hopen⟩ : Opens X) ≤ Uᶜ := by
          rw [le_compl_iff_disjoint_left, disjoint_iff_inf_le]
          intro y ⟨hy1, hy2⟩
          exact hy2 hy1
        exact hle hx
  · -- (2) Subobjects of terminal object in G-sets form a Boolean lattice ≃o Bool
    intro G _
    refine ⟨{
      toFun := fun S => @decide (PUnit.unit ∈ S.1) (Classical.propDecidable _)
      invFun := fun b => if b then ⟨Set.univ, fun _ _ _ => trivial⟩ else ⟨∅, fun _ _ h => h⟩
      left_inv := fun S => by
        apply Subtype.ext
        ext x
        cases x
        by_cases h : PUnit.unit ∈ S.1
        · simp [h]
        · simp [h]
      right_inv := fun b => by
        cases b <;> simp
      map_rel_iff' := fun {S T} => by
        change (@decide (PUnit.unit ∈ S.1) (Classical.propDecidable _) ≤
          @decide (PUnit.unit ∈ T.1) (Classical.propDecidable _)) ↔ S.1 ⊆ T.1
        by_cases hS : PUnit.unit ∈ S.1 <;> by_cases hT : PUnit.unit ∈ T.1
        · simp only [hS, hT, decide_true, le_refl, true_iff]
          intro x _
          cases x
          exact hT
        · simp only [hS, hT, decide_true, decide_false]
          constructor
          · intro h; exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) h)
          · intro hsub; exact False.elim (hT (hsub hS))
        · simp only [hS, hT, decide_false, decide_true, Bool.false_le, true_iff]
          intro x hx
          cases x
          exact False.elim (hS hx)
        · simp only [hS, hT, decide_false, le_refl, true_iff]
          intro x hx
          cases x
          exact False.elim (hS hx)
    }, ?_⟩
    intro S
    by_cases h : PUnit.unit ∈ S.1 <;> simp [h]
  · -- (3) Ordinary vs supersingular Artin-Schreier cover count
    intro p hp Q _ _ hcop
    have h1 : Nat.card (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr (prod_hom_equiv_zmod hcop), Nat.card_eq_fintype_card, ZMod.card]
    have h2 : Nat.card (Q →* Multiplicative (ZMod p)) = 1 := by
      have : Unique (Q →* Multiplicative (ZMod p)) :=
        { default := 1
          uniq := coprime_hom_trivial hcop }
      exact Nat.card_unique
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2]
    exact hp.out.ne_one
