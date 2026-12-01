import OMAStatements.S_mo_291405

/-!
# Signed tabloids for the hyperoctahedral permutation representation

We characterize the stabilizer of the reference signed tabloid coordinatewise as those
signed permutations that preserve rows and fix signs on signed rows, and prove that
the orbit of the reference labeling equals the set of all signed tabloids by constructing
the realizing signed permutation fiberwise. Combining this with the orbit-stabilizer
equivariance yields the equivariant bijection from the coset space.
-/

namespace OMA.mo_291405

open OMA.S_mo_291405

lemma comm_flip {n : ℕ} (g : SignedPerm n) (x : Atom n) :
    g.val (flip n x) = flip n (g.val x) := by
  have h := Subgroup.mem_centralizer_iff.mp g.2 (flip n) rfl
  exact congrArg (fun p : Equiv.Perm (Atom n) => p x) h.symm

lemma symm_comm_flip {n : ℕ} (g : SignedPerm n) (x : Atom n) :
    g.val.symm (flip n x) = flip n (g.val.symm x) := by
  apply g.val.injective
  rw [g.val.apply_symm_apply, comm_flip, g.val.apply_symm_apply]

lemma apply_true {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    g.val (i, true) = ((g.val (i, false)).1, !(g.val (i, false)).2) := by
  have h := comm_flip g (i, false)
  simpa [OMA.S_mo_291405.flip] using h

lemma symm_apply_true {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    g.val.symm (i, true) = ((g.val.symm (i, false)).1, !(g.val.symm (i, false)).2) := by
  have h := symm_comm_flip g (i, false)
  simpa [OMA.S_mo_291405.flip] using h

lemma fst_eq {n : ℕ} (g : SignedPerm n) (i : Fin n) (b : Bool) :
    (g.val (i, b)).1 = (g.val (i, false)).1 := by
  cases b
  · rfl
  · simp [apply_true]

lemma symm_fst_eq {n : ℕ} (g : SignedPerm n) (i : Fin n) (b : Bool) :
    (g.val.symm (i, b)).1 = (g.val.symm (i, false)).1 := by
  cases b
  · rfl
  · simp [symm_apply_true]

def permOfSigned {n : ℕ} (g : SignedPerm n) : Equiv.Perm (Fin n) where
  toFun i := (g.val (i, false)).1
  invFun i := (g.val.symm (i, false)).1
  left_inv i := by
    dsimp only
    have h := symm_fst_eq g (g.val (i, false)).1 (g.val (i, false)).2
    rw [← h, Prod.mk.eta, g.val.symm_apply_apply]
  right_inv i := by
    dsimp only
    have h := fst_eq g (g.val.symm (i, false)).1 (g.val.symm (i, false)).2
    rw [← h, Prod.mk.eta, g.val.apply_symm_apply]

def mkSignedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : SignedPerm n :=
  ⟨{ toFun := fun p => (σ p.1, xor p.2 (ε p.1))
     invFun := fun q => (σ.symm q.1, xor q.2 (ε (σ.symm q.1)))
     left_inv := fun ⟨i, b⟩ => by
       ext <;> simp
     right_inv := fun ⟨j, b⟩ => by
       ext <;> simp }, by
    rw [Subgroup.mem_centralizer_iff]
    rintro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    ext ⟨i, b⟩ <;> cases b <;> cases hε : ε i <;>
      simp [OMA.S_mo_291405.flip, hε]⟩

lemma mem_stabilizer_iff {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool)
    (g : SignedPerm n) :
    g ∈ MulAction.stabilizer (SignedPerm n) (reference row signed) ↔
      ∀ i : Fin n,
        row (g.val (i, false)).1 = row i ∧
        (signed (row i) = true → (g.val (i, false)).2 = false) := by
  rw [MulAction.mem_stabilizer_iff]
  have h_iff : g • reference row signed = reference row signed ↔
      ∀ y : Atom n, reference row signed y = reference row signed (g.val y) := by
    constructor
    · intro h y
      have hy := congrFun h (g.val y)
      change reference row signed (g.val.symm (g.val y)) = reference row signed (g.val y) at hy
      rwa [g.val.symm_apply_apply] at hy
    · intro h
      funext x
      change reference row signed (g.val.symm x) = reference row signed x
      have hx := h (g.val.symm x)
      rw [g.val.apply_symm_apply] at hx
      exact hx
  rw [h_iff]
  constructor
  · intro h i
    have hi := h (i, false)
    have hrow : row (g.val (i, false)).1 = row i := (congrArg Prod.fst hi).symm
    refine ⟨hrow, fun hs => ?_⟩
    have hbool := congrArg Prod.snd hi
    dsimp [reference] at hbool
    rw [hrow, hs] at hbool
    simpa using hbool.symm
  · intro h ⟨i, b⟩
    obtain ⟨hrow, hsign⟩ := h i
    cases b
    · dsimp [reference]
      rw [hrow]
      cases hs : signed (row i)
      · simp
      · simp [hsign hs]
    · dsimp [reference]
      rw [apply_true g i, hrow]
      cases hs : signed (row i)
      · simp
      · simp [hsign hs]

lemma mem_orbit_iff {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool)
    (t : Labels n k) :
    t ∈ MulAction.orbit (SignedPerm n) (reference row signed) ↔ IsTabloid row signed t := by
  constructor
  · rintro ⟨g, rfl⟩
    constructor
    · intro i
      have hfst : (g.val.symm (i, true)).1 = (g.val.symm (i, false)).1 := symm_fst_eq g i true
      change (reference row signed (g.val.symm (i, false))).1 =
          (reference row signed (g.val.symm (i, true))).1 ∧
        (if signed (reference row signed (g.val.symm (i, false))).1
          then (reference row signed (g.val.symm (i, true))).2 =
            !(reference row signed (g.val.symm (i, false))).2
          else (reference row signed (g.val.symm (i, false))).2 = false ∧
            (reference row signed (g.val.symm (i, true))).2 = false)
      dsimp [reference]
      rw [hfst]
      refine ⟨rfl, ?_⟩
      by_cases hs : signed (row (g.val.symm (i, false)).1) = true <;>
        simp [hs, symm_apply_true g i]
    · intro j
      refine Finset.card_bij (fun i _ => (permOfSigned g).symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact (permOfSigned g).symm.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨(permOfSigned g) i, ?_, ?_⟩
        · change (reference row signed (g.val.symm ((permOfSigned g i), false))).1 = j
          dsimp [reference]
          have h_eq : (g.val.symm ((permOfSigned g i), false)).1 = i :=
            (permOfSigned g).left_inv i
          rw [h_eq]
          exact hi
        · exact (permOfSigned g).left_inv i
  · intro ht
    have heq_fiber : ∀ j : Fin k,
        {i : Fin n // (t (i, false)).1 = j} ≃ {i : Fin n // row i = j} := by
      intro j
      have hcard := ht.2 j
      let e₁ : {i : Fin n // (t (i, false)).1 = j} ≃
          ↥(Finset.univ.filter (fun i : Fin n => (t (i, false)).1 = j)) :=
        ⟨fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun _ => rfl, fun _ => rfl⟩
      let e₂ : ↥(Finset.univ.filter (fun i : Fin n => row i = j)) ≃
          {i : Fin n // row i = j} :=
        ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun _ => rfl, fun _ => rfl⟩
      exact e₁.trans ((Finset.equivOfCardEq hcard).trans e₂)
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv (fun i : Fin n => (t (i, false)).1)).symm.trans
        ((Equiv.sigmaCongrRight heq_fiber).trans (Equiv.sigmaFiberEquiv row))
    have hσ : ∀ i : Fin n, row (σ i) = (t (i, false)).1 := by
      intro i
      dsimp [σ]
      exact (heq_fiber (t (i, false)).1 ⟨i, rfl⟩).2
    let g_inv : SignedPerm n := mkSignedPerm σ (fun i => (t (i, false)).2)
    let g : SignedPerm n := g_inv⁻¹
    refine ⟨g, ?_⟩
    have hg_symm : ∀ x : Atom n, g.val.symm x = g_inv.val x := by
      intro x
      change (g_inv⁻¹.val.symm) x = g_inv.val x
      rfl
    funext ⟨i, b⟩
    change reference row signed (g.val.symm (i, b)) = t (i, b)
    rw [hg_symm]
    apply Prod.ext
    · dsimp [g_inv, mkSignedPerm, reference]
      rw [hσ i]
      cases b
      · rfl
      · exact (ht.1 i).1
    · dsimp [g_inv, mkSignedPerm, reference]
      simp only [hσ i]
      have hti := (ht.1 i).2
      cases hs : signed (t (i, false)).1
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hti ⊢
        cases b
        · exact hti.1.symm
        · exact hti.2.symm
      · simp only [hs, ↓reduceIte] at hti ⊢
        cases b
        · simp
        · simp [hti]

end OMA.mo_291405

theorem OMA.solution : type_of% @OMA.S_mo_291405.main := by
  intro n k row signed H
  constructor
  · exact OMA.mo_291405.mem_stabilizer_iff row signed
  · let eOrbit := (MulAction.orbitEquivQuotientStabilizer (OMA.S_mo_291405.SignedPerm n)
      (OMA.S_mo_291405.reference row signed)).symm
    let eSub := Equiv.subtypeEquivRight (OMA.mo_291405.mem_orbit_iff row signed)
    let e : (OMA.S_mo_291405.SignedPerm n ⧸ H) ≃
        {t : OMA.S_mo_291405.Labels n k // OMA.S_mo_291405.IsTabloid row signed t} :=
      eOrbit.trans eSub
    refine ⟨e, fun g q => ?_⟩
    refine Quotient.inductionOn' q fun g' => ?_
    change (eSub (eOrbit (g • QuotientGroup.mk g'))).val = g • (eSub (eOrbit (QuotientGroup.mk g'))).val
    change (eOrbit (QuotientGroup.mk (g * g'))).val = g • (eOrbit (QuotientGroup.mk g')).val
    dsimp [eOrbit]
    exact mul_smul g g' _
