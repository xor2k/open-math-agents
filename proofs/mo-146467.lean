import OMAStatements.S_mo_146467
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
The additive group uses the modified coproduct topology of Positselski's
*Exact categories of topological vector spaces with linear topology*, Theorem 2.5
(https://arxiv.org/abs/2012.15431). Following Wengenroth's MathOverflow answer
(https://mathoverflow.net/a/430638), we give the module square-zero multiplication
and adjoin a unit, and realize the quotient as a nonclosed image in a product of
discrete rings.
-/

open Filter Set Topology
open scoped Pointwise Topology

namespace OMA.MO146467

noncomputable section

private abbrev Coefficients := (ℕ × ℕ) →₀ ℤ
private abbrev R := TrivSqZeroExt ℤ Coefficients
private abbrev Shape := ℕ × (ℕ → ℕ)

/-- Observe finitely many whole rows and a finite initial segment of every other row. -/
private def observed (b : Shape) : Set (ℕ × ℕ) :=
  {p | p.1 < b.1 ∨ p.2 < b.2 p.1}

private def basicIdeal (b : Shape) : Ideal R :=
  RingHom.ker (TrivSqZeroExt.map (Finsupp.lsubtypeDomain (R := ℤ) (observed b))).toRingHom

private theorem mem_basicIdeal {b : Shape} {x : R} :
    x ∈ basicIdeal b ↔ x.fst = 0 ∧ ∀ p ∈ observed b, x.snd p = 0 := by
  rw [basicIdeal, RingHom.mem_ker, TrivSqZeroExt.ext_iff]
  simp [Finsupp.ext_iff, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply]

private theorem sub_mem_basicIdeal {b : Shape} {x y : R} :
    x - y ∈ basicIdeal b ↔ x.fst = y.fst ∧ ∀ p ∈ observed b, x.snd p = y.snd p := by
  simp [mem_basicIdeal, sub_eq_zero]

private theorem basicIdeal_antitone : Antitone basicIdeal := by
  intro b c h x hx
  obtain ⟨h₀, hx⟩ := mem_basicIdeal.mp hx
  exact mem_basicIdeal.mpr ⟨h₀, fun p hp ↦
    hx p (hp.imp (fun hp ↦ hp.trans_le h.1) (fun hp ↦ hp.trans_le (h.2 p.1)))⟩

private theorem ringBasis : RingSubgroupsBasis (fun b ↦ (basicIdeal b).toAddSubgroup) := by
  apply RingSubgroupsBasis.of_comm
  · intro b c
    exact ⟨b ⊔ c, le_inf (basicIdeal_antitone le_sup_left) (basicIdeal_antitone le_sup_right)⟩
  · intro b
    exact ⟨b, Set.mul_subset_iff.mpr fun x _ _ hy ↦ (basicIdeal b).mul_mem_left x hy⟩
  · intro x b
    exact ⟨b, fun _ hy ↦ (basicIdeal b).mul_mem_left x hy⟩

local instance : TopologicalSpace R := ringBasis.topology
local instance : IsTopologicalRing R := ringBasis.toRingFilterBasis.isTopologicalRing

private theorem zeroBasis :
    (𝓝 (0 : R)).HasBasis (fun _ : Shape ↦ True) (fun b ↦ (basicIdeal b : Set R)) :=
  ringBasis.hasBasis_nhds_zero

private theorem linearR : IsLinearTopology R R := IsLinearTopology.mk_of_hasBasis R zeroBasis

private theorem hausdorffR : T2Space R := by
  refine (ringBasis.toRingFilterBasis.toAddGroupFilterBasis.t2Space_iff_sInter_subset rfl).mpr ?_
  intro x hx
  have h (b : Shape) : x ∈ basicIdeal b := mem_sInter.mp hx _ (ringBasis.mem_addGroupFilterBasis b)
  apply mem_singleton_iff.mpr
  apply TrivSqZeroExt.ext (mem_basicIdeal.mp (h (0, fun _ ↦ 0))).1
  ext p
  exact (mem_basicIdeal.mp (h (p.1 + 1, fun _ ↦ 0))).2 p (Or.inl (Nat.lt_succ_self _))

private theorem completeR : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := by
  classical
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  let _ : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  constructor
  intro F hF
  let _ := hF.1
  have basis : (uniformity R).HasBasis (fun _ : Shape ↦ True)
      (fun b ↦ {p : R × R | p.2 - p.1 ∈ basicIdeal b}) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact zeroBasis.comap _
  have stable (b : Shape) : ∃ w : R, ∀ᶠ x in F, x - w ∈ basicIdeal b := by
    obtain ⟨s, hs, h⟩ := (basis.cauchy_iff.mp hF).2 b trivial
    obtain ⟨w, hw⟩ := Filter.nonempty_of_mem hs
    exact ⟨w, Filter.mem_of_superset hs fun x hx ↦ h w hw x hx⟩
  choose witness hwitness using stable
  have hagree (b : Shape) : ∀ᶠ x in F,
      x.fst = (witness b).fst ∧ ∀ p ∈ observed b, x.snd p = (witness b).snd p :=
    (hwitness b).mono fun _ hx ↦ sub_mem_basicIdeal.mp hx
  let a := (witness (0, fun _ ↦ 0)).fst
  let v (p : ℕ × ℕ) := (witness (p.1 + 1, fun _ ↦ 0)).snd p
  have hscalar (b : Shape) : (witness b).fst = a := by
    obtain ⟨x, hx, hx'⟩ := ((hagree b).and (hagree (0, fun _ ↦ 0))).exists
    exact hx.1.symm.trans hx'.1
  have hcoeff (b : Shape) (p : ℕ × ℕ) (hp : p ∈ observed b) : (witness b).snd p = v p := by
    obtain ⟨x, hx, hx'⟩ := ((hagree b).and (hagree (p.1 + 1, fun _ ↦ 0))).exists
    exact (hx.2 p hp).symm.trans (hx'.2 p (Or.inl (Nat.lt_succ_self _)))
  -- Observing one nonzero entry per nonzero row forces there to be finitely many such rows.
  let rows : Set ℕ := {i | ∃ j, v (i, j) ≠ 0}
  let col (i : ℕ) := if hi : i ∈ rows then Classical.choose hi else 0
  let b₁ : Shape := (0, fun i ↦ col i + 1)
  have hrows : rows.Finite := by
    refine ((witness b₁).snd.support.finite_toSet.image Prod.fst).subset ?_
    intro i hi
    have hc : v (i, col i) ≠ 0 := by
      simp only [col, dif_pos hi]
      exact Classical.choose_spec hi
    refine ⟨(i, col i), Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [hcoeff b₁ (i, col i) (Or.inr (Nat.lt_succ_self _))]
    exact hc
  obtain ⟨n, hn⟩ := hrows.bddAbove
  let b₂ : Shape := (n + 1, fun _ ↦ 0)
  have hv (p : ℕ × ℕ) (hp : v p ≠ 0) : p ∈ (witness b₂).snd.support := by
    have hrow : p.1 ∈ rows := ⟨p.2, hp⟩
    apply Finsupp.mem_support_iff.mpr
    rwa [hcoeff b₂ p (Or.inl (Nat.lt_succ_of_le (hn hrow)))]
  let limit : R := ⟨a, Finsupp.onFinset (witness b₂).snd.support v hv⟩
  refine ⟨limit, (ringBasis.hasBasis_nhds limit).ge_iff.mpr fun b _ ↦ ?_⟩
  change ∀ᶠ x in F, x - limit ∈ basicIdeal b
  filter_upwards [hagree b] with x hx
  exact sub_mem_basicIdeal.mpr ⟨hx.1.trans (hscalar b), fun p hp ↦
    (hx.2 p hp).trans (hcoeff b p hp)⟩

private abbrev Column := TrivSqZeroExt ℤ ℤ
private abbrev Columns := ℕ → Column

local instance : TopologicalSpace Column := ⊥
local instance : DiscreteTopology Column := ⟨rfl⟩

private def colSum : Coefficients →ₗ[ℤ] ℕ →₀ ℤ := Finsupp.lmapDomain ℤ ℤ Prod.snd

private def columnAt (j : ℕ) : R →+* Column :=
  (TrivSqZeroExt.map ((Finsupp.lapply j).comp colSum)).toRingHom

private def columnMap : R →+* Columns := RingHom.pi columnAt

private theorem columnMap_fst (x : R) (j : ℕ) : (columnMap x j).fst = x.fst :=
  TrivSqZeroExt.fst_map _ _

private theorem columnMap_snd (x : R) (j : ℕ) : (columnMap x j).snd = colSum x.snd j :=
  TrivSqZeroExt.snd_map _ _

private theorem continuous_columnMap : Continuous columnMap := by
  classical
  apply continuous_pi
  intro j
  change Continuous (columnAt j)
  apply continuous_of_tendsto_nhds_zero (columnAt j)
  rw [nhds_discrete Column, tendsto_pure]
  refine Filter.mem_of_superset (zeroBasis.mem_of_mem (i := (0, fun _ ↦ j + 1)) trivial)
    fun x hx ↦ ?_
  have h := mem_basicIdeal.mp hx
  change columnMap x j = 0
  apply TrivSqZeroExt.ext ((columnMap_fst _ _).trans h.1)
  rw [columnMap_snd, TrivSqZeroExt.snd_zero, colSum, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply_eq_sum Prod.snd _ (a := (0, j))]
  apply Finset.sum_eq_zero
  intro p hp
  have hpj : p.2 = j := (Finset.mem_filter.mp hp).2
  exact h.2 p (Or.inr (by simpa only [hpj] using Nat.lt_succ_self j))

private abbrev I : Ideal R := RingHom.ker columnMap

private theorem closed_I : IsClosed (I : Set R) :=
  (isClosed_singleton (X := Columns) (x := 0)).preimage continuous_columnMap

private def rowEmbedding (i : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨Prod.mk i, fun _ _ h ↦ congrArg Prod.snd h⟩

private def insertRow (i : ℕ) (s : ℕ →₀ ℤ) : Coefficients :=
  s.embDomain (rowEmbedding i)

private theorem colSum_insertRow (i : ℕ) (s : ℕ →₀ ℤ) : colSum (insertRow i s) = s := by
  rw [insertRow, Finsupp.embDomain_eq_mapDomain, colSum, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

private theorem insertRow_mem (b : Shape) (s : ℕ →₀ ℤ) (hs : ∀ j < b.2 b.1, s j = 0) :
    TrivSqZeroExt.inr (insertRow b.1 s) ∈ basicIdeal b := by
  refine mem_basicIdeal.mpr ⟨rfl, ?_⟩
  rintro ⟨i, j⟩ hp
  change insertRow b.1 s (i, j) = 0
  by_cases hi : i = b.1
  · subst i
    change (s.embDomain (rowEmbedding b.1)) (rowEmbedding b.1 j) = 0
    rw [Finsupp.embDomain_apply_self]
    exact hs j (hp.resolve_left (lt_irrefl _))
  · apply Finsupp.embDomain_of_notMem_range
    rintro ⟨k, hk⟩
    exact hi (congrArg Prod.fst hk).symm

private abbrev e : R ⧸ I →+* Columns := columnMap.kerLift

private theorem isInducing_e : IsInducing e := by
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  have hq := (QuotientRing.isOpenQuotientMap_mk I)
  have hc : Continuous e := hq.isQuotientMap.continuous_iff.mpr continuous_columnMap
  apply le_antisymm
  · apply Filter.map_le_iff_le_comap.mp
    change Tendsto e (𝓝 (0 : R ⧸ I)) (𝓝 (0 : Columns))
    simpa only [map_zero] using hc.tendsto 0
  · intro U hU
    have hpre : (Ideal.Quotient.mk I) ⁻¹' U ∈ 𝓝 (0 : R) :=
      hq.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hU)
    obtain ⟨b, _, hb⟩ := zeroBasis.mem_iff.mp hpre
    let N := b.2 b.1
    have hz (j : ℕ) : ∀ᶠ z : Columns in 𝓝 0, z j = 0 := by
      have h := (continuous_apply j (A := fun _ : ℕ ↦ Column)).tendsto (0 : Columns)
      simpa only [nhds_discrete Column, tendsto_pure, Pi.zero_apply] using h
    refine Filter.mem_comap.mpr ⟨{z | ∀ j ∈ Finset.range (N + 1), z j = 0},
      (Filter.eventually_all_finset _).mpr (fun j _ ↦ hz j), ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx (j : ℕ) (hj : j ≤ N) : columnMap x j = 0 :=
      hy j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hscalar : x.fst = 0 := by
      simpa only [columnMap_fst, TrivSqZeroExt.fst_zero] using
        congrArg TrivSqZeroExt.fst (hx 0 (Nat.zero_le _))
    have hcols (j : ℕ) (hj : j < N) : colSum x.snd j = 0 := by
      simpa only [columnMap_snd, TrivSqZeroExt.snd_zero] using
        congrArg TrivSqZeroExt.snd (hx j hj.le)
    -- Place the column sums in the first row with only finitely many observed entries.
    let x' : R := TrivSqZeroExt.inr (insertRow b.1 (colSum x.snd))
    have heq : columnMap x' = columnMap x := by
      funext j
      apply TrivSqZeroExt.ext
      · simp only [columnMap_fst, x', TrivSqZeroExt.fst_inr, hscalar]
      · simp only [columnMap_snd, x', TrivSqZeroExt.snd_inr, colSum_insertRow]
    have heq' : Ideal.Quotient.mk I x' = Ideal.Quotient.mk I x :=
      columnMap.kerLift_injective heq
    rw [← heq']
    exact hb (insertRow_mem b _ hcols)

private def initialOnes (n : ℕ) : ℕ →₀ ℤ :=
  Finsupp.onFinset (Finset.range n) (fun j ↦ if j < n then 1 else 0) (by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra hn
    simp [hn] at hj)

private theorem range_e_not_closed : ¬ IsClosed (range e) := by
  let limit : Columns := fun _ ↦ TrivSqZeroExt.inr 1
  let approx (n : ℕ) : R := TrivSqZeroExt.inr (insertRow 0 (initialOnes n))
  have ht : Tendsto (fun n ↦ columnMap (approx n)) atTop (𝓝 limit) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [nhds_discrete Column, tendsto_pure]
    refine eventually_atTop.mpr ⟨j + 1, fun n hn ↦ ?_⟩
    apply TrivSqZeroExt.ext
    · simp [columnMap_fst, approx, limit]
    · simp [columnMap_snd, approx, limit, colSum_insertRow, initialOnes, Nat.lt_of_succ_le hn]
  have hlim : limit ∈ closure (range e) :=
    mem_closure_of_tendsto ht (.of_forall fun n ↦ ⟨Ideal.Quotient.mk I (approx n), rfl⟩)
  intro hclosed
  rw [hclosed.closure_eq] at hlim
  obtain ⟨y, hy⟩ := hlim
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨j, hj⟩ := (colSum x.snd).support.finite_toSet.exists_notMem
  have h₁ : colSum x.snd j = 1 := by
    have h := congrArg (fun z : Columns ↦ (z j).snd) hy
    simpa only [e, RingHom.kerLift_mk, columnMap_snd, limit, TrivSqZeroExt.snd_inr] using h
  exact zero_ne_one ((Finsupp.notMem_support_iff.mp hj).symm.trans h₁)

private theorem incompleteQuotient :
    ¬ @CompleteSpace (R ⧸ I) (IsTopologicalAddGroup.rightUniformSpace (R ⧸ I)) := by
  let _ : UniformSpace (R ⧸ I) := IsTopologicalAddGroup.rightUniformSpace (R ⧸ I)
  let _ : UniformSpace Columns := IsTopologicalAddGroup.rightUniformSpace Columns
  let _ : IsUniformAddGroup (R ⧸ I) := isUniformAddGroup_of_addCommGroup
  let _ : IsUniformAddGroup Columns := isUniformAddGroup_of_addCommGroup
  intro h
  have hU := AddMonoidHom.isUniformInducing_of_isInducing (f := e) isInducing_e
  exact range_e_not_closed hU.isComplete_range.isClosed

end

end OMA.MO146467

open OMA.MO146467 in
theorem OMA.solution : type_of% @OMA.S_mo_146467.main :=
  ⟨R, inferInstance, ringBasis.topology, ringBasis.toRingFilterBasis.isTopologicalRing,
    linearR, hausdorffR, I, completeR, closed_I, incompleteQuotient⟩
