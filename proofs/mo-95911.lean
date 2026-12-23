import OMAStatements.S_mo_95911

open OMA.S_mo_95911 TopologicalSpace

namespace MilnorProof

variable {G K : Type} [Group G] [Group K]

private lemma equal {x y : MilnorBG G} (hw : x.weight = y.weight)
    (hr : ∀ i j, x.ratio i j = y.ratio i j) : x = y := by
  have h : x.ratio = y.ratio := funext fun i => funext (hr i)
  cases x
  cases y
  cases hw
  cases h
  rfl

variable [TopologicalSpace G] [TopologicalSpace K]

private lemma mapCont (f : G →* K) (hf : Continuous f) :
    Continuous (MilnorBG.map f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨i, U, hU, rfl⟩ | ⟨i, j, U, hU, rfl⟩)
  · exact isOpen_generateFrom_of_mem (Or.inl ⟨i, U, hU, rfl⟩)
  · exact isOpen_generateFrom_of_mem (Or.inr ⟨i, j, f ⁻¹' U, hU.preimage hf, rfl⟩)

private lemma weightCont (i : ℕ) : Continuous (fun x : MilnorBG G => x.weight i) := by
  apply continuous_def.mpr
  intro U hU
  exact isOpen_generateFrom_of_mem (Or.inl ⟨i, U, hU, rfl⟩)

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]
    (d : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (b : BondingMaps H)

private def forward (x : MilnorBG (groupLimit b)) : SpaceLimit b :=
  ⟨fun i => x.map (limitProj b i), fun i j h =>
    equal rfl fun m n => (x.ratio m n).property i j h⟩

include d in
private lemma weights (x : SpaceLimit b) (i j : I) :
    (x.val i).weight = (x.val j).weight := by
  obtain ⟨k, hi, hj⟩ := d i j
  rw [← x.property i k hi, ← x.property j k hj]
  rfl

include d in
private def back (a : I) (x : SpaceLimit b) : MilnorBG (groupLimit b) where
  weight := (x.val a).weight
  nonneg := (x.val a).nonneg
  finite_support := (x.val a).finite_support
  total := (x.val a).total
  ratio m n := ⟨fun i => (x.val i).ratio m n, fun i j h =>
    congrArg (fun z => z.ratio m n) (x.property i j h)⟩
  inactive m n h := by
    apply Subtype.ext
    funext i
    rw [weights d b x a i] at h
    exact (x.val i).inactive m n h
  cocycle m n k hm hn hk := by
    apply Subtype.ext
    funext i
    rw [weights d b x a i] at hm hn hk
    exact (x.val i).cocycle m n k hm hn hk

variable [∀ i, TopologicalSpace (H i)]

private lemma stageCont (i : I) : Continuous (fun x : SpaceLimit b => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private lemma backCont (a : I) : Continuous (back d b a) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨m, U, hU, rfl⟩ | ⟨m, n, U, hU, rfl⟩)
  · exact hU.preimage ((weightCont m).comp (stageCont b a))
  · let S : Set (SpaceLimit b) := {x | 0 < (x.val a).weight m ∧ 0 < (x.val a).weight n}
    have hs : IsOpen S :=
      (isOpen_lt continuous_const ((weightCont m).comp (stageCont b a))).inter
        (isOpen_lt continuous_const ((weightCont n).comp (stageCont b a)))
    have hr : ContinuousOn (fun x => (back d b a x).ratio m n) S := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply continuousOn_pi.mpr
      intro i
      apply (continuousOn_open_iff hs).mpr
      intro V hV
      have hv : IsOpen (MilnorBG.ratioSet m n V) :=
        isOpen_generateFrom_of_mem (Or.inr ⟨m, n, V, hV, rfl⟩)
      have he : S = {x : SpaceLimit b | 0 < (x.val i).weight m ∧ 0 < (x.val i).weight n} := by
        ext x
        simp only [S, Set.mem_setOf_eq, weights d b x a i]
      rw [he]
      exact hv.preimage (stageCont b i)
    exact (continuousOn_open_iff hs).mp hr U hU

end MilnorProof

open MilnorProof

theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ hI H _ _ _ _ d b _ _
  obtain ⟨a⟩ := hI
  refine ⟨{
    toFun := forward b
    invFun := back d b a
    left_inv := fun x => equal rfl fun m n => rfl
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := backCont d b a
  }, fun x i => rfl⟩
  · intro x
    apply Subtype.ext
    funext i
    exact equal (weights d b x a i) fun m n => rfl
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    exact mapCont (limitProj b i) ((continuous_apply i).comp continuous_subtype_val)
