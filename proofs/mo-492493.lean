import OMAStatements.S_mo_492493

namespace OMA.Mo492493

open OMA.S_mo_492493
open ZFSet

private def outsideOmega (x : ZFSet.{0}) : Set ZFSet.{0} :=
  {y | y ∈ x ∧ y ∉ naturalNumbers}

/-- Each set in the model has hereditarily finitely many elements outside `ω`. -/
private abbrev InModel (x : ZFSet.{0}) : Prop :=
  x.Hereditarily (fun y => (outsideOmega y).Finite)

private theorem omega_isOrdinal : naturalNumbers.IsOrdinal :=
  ZFSet.isOrdinal_toZFSet _

private theorem inModel_of_subset_omega (x : ZFSet.{0}) (hx : x ⊆ naturalNumbers) :
    InModel x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    refine hereditarily_iff.mpr ⟨Set.finite_empty.subset ?_, ?_⟩
    · intro y hy
      exact (hy.2 (hx hy.1)).elim
    · exact fun y hy => ih y hy (omega_isOrdinal.subset_of_mem (hx hy))

private theorem InModel.of_subset {x y : ZFSet.{0}} (hy : InModel y) (hxy : x ⊆ y) :
    InModel x :=
  hereditarily_iff.mpr
    ⟨hy.self.subset (fun _ hz => ⟨hxy hz.1, hz.2⟩), fun _ hz => hy.mem (hxy hz)⟩

private theorem InModel.unorderedPair {x y : ZFSet.{0}} (hx : InModel x) (hy : InModel y) :
    InModel ({x, y} : ZFSet) := by
  refine hereditarily_iff.mpr ⟨((Set.finite_singleton y).insert x).subset ?_, ?_⟩
  · intro z hz
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ZFSet.mem_pair.1 hz.1
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact hx
    · exact hy

private theorem InModel.union {x : ZFSet.{0}} (hx : InModel x) :
    InModel (ZFSet.sUnion x) := by
  refine hereditarily_iff.mpr ⟨?_, ?_⟩
  · have hfinite : (⋃ y ∈ outsideOmega x, outsideOmega y).Finite :=
      hx.self.biUnion fun _ hy => (hx.mem hy.1).self
    refine hfinite.subset ?_
    intro z hz
    obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz.1
    have hyOutside : y ∉ naturalNumbers := fun h =>
      hz.2 (omega_isOrdinal.mem_trans hzy h)
    exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨⟨hy, hyOutside⟩, ⟨hzy, hz.2⟩⟩⟩
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz
    exact (hx.mem hy).mem hzy

private theorem pair_empty_not_mem_omega (y : ZFSet.{0}) :
    ZFSet.pair ∅ y ∉ naturalNumbers := by
  intro hy
  have htrans := (omega_isOrdinal.mem hy).isTransitive
  have hsingleton : ({∅} : ZFSet) ∈ ZFSet.pair ∅ y :=
    ZFSet.mem_pair.2 (Or.inl rfl)
  have hempty := htrans.mem_trans (ZFSet.mem_singleton.2 rfl) hsingleton
  rcases ZFSet.mem_pair.1 hempty with h | h
  · exact ZFSet.not_nonempty_empty (h ▸ ZFSet.singleton_nonempty (∅ : ZFSet))
  · exact ZFSet.not_nonempty_empty (h ▸ ZFSet.insert_nonempty (∅ : ZFSet) {y})

private theorem nat_toZFSet_mem_omega (n : ℕ) :
    (n : Ordinal.{0}).toZFSet ∈ naturalNumbers :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n)

private theorem prod_not_inModel : ¬ InModel (ZFSet.prod naturalNumbers naturalNumbers) := by
  intro hprod
  let f (n : ℕ) : ZFSet.{0} := ZFSet.pair ∅ (n : Ordinal.{0}).toZFSet
  have hf : Function.Injective f := by
    intro m n h
    exact Nat.cast_inj.mp (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp h).2)
  have hzero : (∅ : ZFSet) ∈ naturalNumbers := by
    simpa only [Nat.cast_zero, Ordinal.toZFSet_zero] using nat_toZFSet_mem_omega 0
  apply Set.infinite_range_of_injective hf
  refine hprod.self.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨ZFSet.pair_mem_prod.2 ⟨hzero, nat_toZFSet_mem_omega n⟩, pair_empty_not_mem_omega _⟩

end OMA.Mo492493

open OMA.Mo492493 in
theorem OMA.solution : type_of% @OMA.S_mo_492493.main := by
  refine ⟨{x | InModel x}, ?_, ?_, ?_, ?_, ?_, ?_, prod_not_inModel⟩
  · exact fun _ hx _ hy => ZFSet.Hereditarily.mem hx hy
  · exact inModel_of_subset_omega _ (ZFSet.empty_subset _)
  · exact inModel_of_subset_omega _ fun _ h => h
  · exact fun _ hx _ hy => InModel.unorderedPair hx hy
  · exact fun _ hx => InModel.union hx
  · exact fun _ hx _ => InModel.of_subset hx ZFSet.sep_subset
