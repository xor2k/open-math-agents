import OMAStatements.S_mo_466728

private lemma xor_pair_cancel (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma xor_of_agreeing_adjacency (a b c d : Bool)
    (h : (a ^^ b) = true ↔ (c ^^ d) = true) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Two labelled Boolean functions are adjacent when their values at each other's labels differ. -/
private def valuationGraph (A : Type*) : SimpleGraph (A × (A → Bool)) where
  Adj x y := (x.2 y.1 ^^ y.2 x.1) = true
  symm := ⟨fun _ _ h => (Bool.xor_comm _ _).trans h⟩
  loopless := ⟨fun _ => by simp⟩

/-- Permuting labels and flipping both entries for each pair of labels preserves adjacency. -/
private def valuationIso {A : Type*} (σ : Equiv.Perm A) (flip : A → A → Bool)
    (hflip : ∀ a b, flip a b = flip b a) : valuationGraph A ≃g valuationGraph A where
  toEquiv := {
    toFun x := (σ x.1, fun b => x.2 (σ.symm b) ^^ flip x.1 (σ.symm b))
    invFun x := (σ.symm x.1, fun b => x.2 (σ b) ^^ flip (σ.symm x.1) b)
    left_inv x := by simp
    right_inv x := by simp }
  map_rel_iff' := by
    intro x y
    change ((x.2 (σ.symm (σ y.1)) ^^ flip x.1 (σ.symm (σ y.1))) ^^
      (y.2 (σ.symm (σ x.1)) ^^ flip y.1 (σ.symm (σ x.1)))) = true ↔
      (x.2 y.1 ^^ y.2 x.1) = true
    simp only [Equiv.symm_apply_apply, ← hflip x.1 y.1, xor_pair_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_466728.main := by
  classical
  intro V _ G F n φ
  let rank := Fintype.equivFin F
  -- Assign each edge to the entry at its lesser endpoint in the chosen order.
  let bit (a b : F) : Bool := decide (rank a < rank b ∧ G.Adj a b)
  have hbit (a b : F) : (bit a b ^^ bit b a) = true ↔ G.Adj a b := by
    rcases lt_trichotomy (rank a) (rank b) with hab | hab | hab
    · simp [bit, hab, not_lt_of_gt hab]
    · have heq : a = b := rank.injective hab
      subst b
      simp [bit]
    · simp [bit, hab, not_lt_of_gt hab, G.adj_comm (b : V) (a : V)]
  let embed : F ↪ F × (F → Bool) :=
    ⟨fun a => (a, bit a), fun _ _ h => congrArg Prod.fst h⟩
  let H := valuationGraph F
  have hext (i : Fin n) : ∃ η : H ≃g H,
      ∀ (a : F) (ha : φ i a ∈ F), η (embed a) = embed ⟨φ i a, ha⟩ := by
    let D : Set F := {a | φ i a ∈ F}
    let image (a : D) : F := ⟨φ i (a : F), a.property⟩
    have himage : Function.Injective image := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact (φ i).injective (congrArg Subtype.val h)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Subtype.val : D → F) image Subtype.val_injective himage
    have hσ_apply (a : F) (ha : a ∈ D) : σ a = ⟨φ i a, ha⟩ := hσ ⟨a, ha⟩
    let delta (a b : F) := bit a b ^^ bit (σ a) (σ b)
    have hdelta (a b : F) (ha : a ∈ D) (hb : b ∈ D) : delta a b = delta b a := by
      apply xor_of_agreeing_adjacency
      rw [hbit, hbit, hσ_apply a ha, hσ_apply b hb]
      exact (φ i).map_adj_iff.symm
    -- Either endpoint in the domain prescribes the flip at this pair of labels.
    let flip (a b : F) := if a ∈ D then delta a b else if b ∈ D then delta b a else false
    have hflip (a b : F) : flip a b = flip b a := by
      by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
      · simpa [flip, ha, hb] using hdelta a b ha hb
      all_goals simp [flip, ha, hb]
    refine ⟨valuationIso σ flip hflip, ?_⟩
    intro a ha
    change (σ a, fun b => bit a (σ.symm b) ^^ flip a (σ.symm b)) =
      (⟨φ i a, ha⟩, bit ⟨φ i a, ha⟩)
    rw [← hσ_apply a ha]
    congr 1
    funext b
    have haD : a ∈ D := ha
    simp [flip, haD, delta]
  choose η hη using hext
  let e := Fintype.equivFin (F × (F → Bool))
  let ρ := SimpleGraph.Iso.comap e.symm H
  refine ⟨_, inferInstance, _, embed.trans e.toEmbedding,
    fun i => (ρ.trans (η i)).trans ρ.symm, ?_, ?_⟩
  · intro a b
    change G.Adj a b ↔ H.Adj (e.symm (e (embed a))) (e.symm (e (embed b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (hbit a b).symm
  · intro i a ha
    change e (η i (e.symm (e (embed a)))) = e (embed ⟨φ i a, ha⟩)
    rw [Equiv.symm_apply_apply, hη i a ha]
