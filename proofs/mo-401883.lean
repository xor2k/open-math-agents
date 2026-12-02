import OMAStatements.S_mo_401883

open Set Function Topology

namespace OMA

universe u

/-- A nonempty open set for an irreducible compact surjection contains all the fibers
over some nonempty open set. -/
private theorem fullFibers {E A : Type*} [TopologicalSpace E] [TopologicalSpace A]
    [CompactSpace E] [T2Space A] {p : E → A} (hp : Continuous p)
    (hmin : ∀ C : Set E, C ≠ univ → IsClosed C → p '' C ≠ univ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set A, IsOpen V ∧ V.Nonempty ∧ p ⁻¹' V ⊆ U := by
  refine ⟨(p '' Uᶜ)ᶜ, (hp.isClosedMap _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · exact nonempty_compl.mpr (hmin _ (compl_ne_univ.mpr hne) hU.isClosed_compl)
  · intro x hx
    by_contra nx
    exact hx (mem_image_of_mem p nx)

/-- A minimal closed subspace of a projective compact cover is itself projective. -/
private theorem existsCover (A : Type u) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (_ : ExtremallyDisconnected E) (p : E → A), Continuous p ∧ Surjective p ∧
        ∀ U : Set E, IsOpen U → U.Nonempty →
          ∃ V : Set A, IsOpen V ∧ V.Nonempty ∧ p ⁻¹' V ⊆ U := by
  let D := StoneCech (WithDiscreteTopology A)
  have hc : Continuous (WithTopology.ofTopology : WithDiscreteTopology A → A) :=
    continuous_of_discreteTopology
  let q : D → A := stoneCechExtend hc
  have hq : Continuous q := continuous_stoneCechExtend hc
  have hqs : Surjective q := fun a =>
    ⟨stoneCechUnit (WithTopology.toTopology ⊥ a), stoneCechExtend_stoneCechUnit hc _⟩
  obtain ⟨E, hEc, hEq, hmin⟩ := exists_compact_surjective_zorn_subset hq hqs
  let : CompactSpace E := hEc
  let p : E → A := E.domRestrict q
  have hp : Continuous p := hq.continuousOn.domRestrict
  have hps : Surjective p := by
    intro a
    obtain ⟨d, hd, hda⟩ := hEq.symm ▸ (mem_univ a)
    exact ⟨⟨d, hd⟩, hda⟩
  have hV := fun (U : Set E) => fullFibers hp hmin (U := U)
  have hprojective : CompactT2.Projective E := by
    intro Y Z _ _ _ _ _ _ f g hf hg hgs
    let B := {x : E × Y | f x.1 = g x.2}
    have hB : IsClosed B := isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
    let r : B → E := fun b => b.1.1
    have hr : Continuous r := continuous_fst.comp continuous_subtype_val
    have hrs : Surjective r := by
      intro e
      obtain ⟨y, hy⟩ := hgs (f e)
      exact ⟨⟨(e, y), hy.symm⟩, rfl⟩
    obtain ⟨l, hl, hpl⟩ := StoneCech.projective (X := WithDiscreteTopology A)
      hq (hp.comp hr) (hps.comp hrs)
    let k : E → E := r ∘ l ∘ Subtype.val
    have hk : Continuous k := hr.comp (hl.comp continuous_subtype_val)
    have hpk (e : E) : p (k e) = p e := congrFun hpl e.1
    have hk_id (e : E) : k e = e := by
      by_contra h
      obtain ⟨U, W, hU, hW, he, hke, hd⟩ := t2_separation (Ne.symm h)
      obtain ⟨V, _, ⟨a, ha⟩, hsub⟩ :=
        hV (U ∩ k ⁻¹' W) (hU.inter (hW.preimage hk)) ⟨e, he, hke⟩
      obtain ⟨x, rfl⟩ := hps a
      have hx : x ∈ U ∩ k ⁻¹' W := hsub ha
      have hkx : k x ∈ U ∩ k ⁻¹' W := hsub (show p (k x) ∈ V by rwa [hpk])
      exact Set.disjoint_left.mp hd hkx.1 hx.2
    refine ⟨fun e => (l e.1).1.2, continuous_snd.comp
      (continuous_subtype_val.comp (hl.comp continuous_subtype_val)), ?_⟩
    funext e
    have he : f (k e) = g (l e.1).1.2 := (l e.1).2
    rw [hk_id] at he
    exact he.symm
  exact ⟨E, inferInstance, hEc, inferInstance, hprojective.extremallyDisconnected,
    p, hp, hps, hV⟩

private structure Pattern (ι : Type u) where
  support : Set ι
  countable_support : support.Countable
  bits : ι → Bool

namespace Pattern

variable {ι : Type u}

private def Matches (p : Pattern ι) (x : ι → Bool) : Prop :=
  ∀ i ∈ p.support, x i = p.bits i

private theorem matches_bits (p : Pattern ι) : p.Matches p.bits :=
  fun _ _ => rfl

private noncomputable def code (x : ι → Bool) (p : Pattern ι) : Bool :=
  haveI := Classical.propDecidable
  decide (p.Matches x)

private theorem code_eq_true {x : ι → Bool} {p : Pattern ι} :
    code x p = true ↔ p.Matches x := by
  simp [code]

/-- The compactification determined by the characteristic functions of countable cylinders. -/
private abbrev Completion (ι : Type u) := closure (range (code (ι := ι)))

private noncomputable def point (x : ι → Bool) : Completion ι :=
  ⟨code x, subset_closure (mem_range_self x)⟩

private def cylinder (p : Pattern ι) : Set (Completion ι) :=
  {a | a.1 p = true}

private theorem mem_cylinder {p : Pattern ι} {x : ι → Bool} :
    point x ∈ p.cylinder ↔ p.Matches x := code_eq_true

private theorem cylinder_clopen (p : Pattern ι) : IsClopen p.cylinder := by
  have hc : Continuous (fun a : Completion ι => a.1 p) :=
    (continuous_apply p).comp continuous_subtype_val
  exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete {true}).preimage hc⟩

private theorem cylinder_nonempty (p : Pattern ι) : p.cylinder.Nonempty :=
  ⟨point p.bits, mem_cylinder.mpr p.matches_bits⟩

private theorem exists_point_mem {U : Set (Completion ι)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x, point x ∈ U := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_, hw, x, rfl⟩ := (mem_closure_iff.mp a.2) W hW ha
  exact ⟨x, hw⟩

private theorem cylinder_subset_closed {p : Pattern ι} {C : Set (Completion ι)} (hC : IsClosed C)
    (h : ∀ x, p.Matches x → point x ∈ C) : p.cylinder ⊆ C := by
  intro a ha
  by_contra na
  obtain ⟨x, hx, hnx⟩ := exists_point_mem
    (p.cylinder_clopen.2.inter hC.isOpen_compl) ⟨a, ha, na⟩
  exact hnx (h x (mem_cylinder.mp hx))

private theorem exists_cylinder {U : Set (Completion ι)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p : Pattern ι, p.cylinder ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := exists_point_mem hU hne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, V, hV, hIW⟩ := isOpen_pi_iff.mp hW (code x) hx
  let p : Pattern ι := ⟨⋃ i : (I : Set (Pattern ι)), i.1.support,
    countable_iUnion fun i => i.1.countable_support, x⟩
  let C : Set (Completion ι) := Subtype.val ⁻¹' ((I : Set (Pattern ι)).pi fun i => {code x i})
  have hC : IsClosed C :=
    (isClosed_set_pi fun _ _ => isClosed_singleton).preimage continuous_subtype_val
  refine ⟨p, (cylinder_subset_closed hC ?_).trans ?_⟩
  · intro y hy i hi
    have hagree (k : ι) (hk : k ∈ i.support) : y k = x k :=
      hy k (mem_iUnion.mpr ⟨⟨i, hi⟩, hk⟩)
    change code y i = code x i
    exact Bool.eq_iff_iff.mpr (by
      simp only [code_eq_true]
      exact forall₂_congr fun k hk => by rw [hagree k hk])
  · intro a ha
    apply hIW
    intro i hi
    have hai : a.1 i = code x i := ha i hi
    rw [hai]
    exact (hV i hi).2

private theorem not_open_singleton [Uncountable ι] (a : Completion ι) :
    ¬ IsOpen ({a} : Set (Completion ι)) := by
  classical
  intro ha
  obtain ⟨p, hp⟩ := exists_cylinder ha (singleton_nonempty a)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ p.support := by
    by_contra! hall
    exact not_countable_univ (eq_univ_of_forall hall ▸ p.countable_support)
  let y := Function.update p.bits i (!p.bits i)
  have hy : p.Matches y := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Function.update_of_ne hji _ _
  have h₁ : point p.bits = a := hp (mem_cylinder.mpr p.matches_bits)
  have h₂ : point y = a := hp (mem_cylinder.mpr hy)
  let t : Pattern ι := ⟨{i}, countable_singleton i, p.bits⟩
  have ht : point y ∈ t.cylinder := by
    rw [h₂, ← h₁]
    exact mem_cylinder.mpr t.matches_bits
  have hbit := mem_cylinder.mp ht i (mem_singleton i)
  change y i = p.bits i at hbit
  simp [y] at hbit

/-- A decreasing sequence of cylinders has a common refinement given by the union of
its compatible coordinate assignments. -/
private theorem exists_lower (p : ℕ → Pattern ι) (hp : Antitone fun n => (p n).cylinder) :
    ∃ q : Pattern ι, ∀ n, q.cylinder ⊆ (p n).cylinder := by
  classical
  let b (i : ι) := if h : ∃ n, i ∈ (p n).support then (p h.choose).bits i else false
  let q : Pattern ι := ⟨⋃ n, (p n).support, countable_iUnion fun n => (p n).countable_support, b⟩
  have hagree (m n : ℕ) (i : ι) (hm : i ∈ (p m).support) (hn : i ∈ (p n).support) :
      (p m).bits i = (p n).bits i := by
    have hx := mem_cylinder.mpr (p (max m n)).matches_bits
    exact (mem_cylinder.mp (hp (le_max_left m n) hx) i hm).symm.trans
      (mem_cylinder.mp (hp (le_max_right m n) hx) i hn)
  refine ⟨q, fun n => cylinder_subset_closed (p n).cylinder_clopen.1 ?_⟩
  intro x hx
  apply mem_cylinder.mpr
  intro i hi
  have he : ∃ m, i ∈ (p m).support := ⟨n, hi⟩
  have hxi : x i = b i := hx i (mem_iUnion.mpr ⟨n, hi⟩)
  rw [hxi]
  change (if h : ∃ m, i ∈ (p m).support then (p h.choose).bits i else false) = (p n).bits i
  rw [dif_pos he]
  exact hagree he.choose n i he.choose_spec hi

end Pattern

private theorem noInterior_fixedCoordinates {α : Type} (e : ℕ ↪ α) (b : ℕ → Bool) :
    ¬ (interior {z : α → Bool | ∀ n, z (e n) = b n}).Nonempty := by
  classical
  rintro ⟨z, hz⟩
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp isOpen_interior z hz
  obtain ⟨n, hn⟩ := (I.finite_toSet.preimage_embedding e).exists_notMem
  change e n ∉ (I : Set α) at hn
  let w := Function.update z (e n) (!z (e n))
  have hw := hsub (show w ∈ (I : Set α).pi V by
    intro i hi
    have hne : i ≠ e n := fun he => hn (he ▸ hi)
    rw [show w i = z i from Function.update_of_ne hne _ _]
    exact (hV i hi).2)
  have hbit := (interior_subset hw) n
  change w (e n) = b n at hbit
  rw [← (interior_subset hz) n] at hbit
  simp [w] at hbit

private theorem noQuasiOpen {ι E : Type u} [TopologicalSpace E] {p : E → Pattern.Completion ι}
    (hp : Continuous p) (hps : Surjective p)
    (hV : ∀ U : Set E, IsOpen U → U.Nonempty →
      ∃ V : Set (Pattern.Completion ι), IsOpen V ∧ V.Nonempty ∧ p ⁻¹' V ⊆ U)
    {α : Type} [Infinite α] {f : E → α → Bool} (hf : Continuous f) :
    ¬ S_mo_401883.QuasiOpen f := by
  classical
  let e := Infinite.natEmbedding α
  have step (n : ℕ) (s : Pattern ι) : ∃ t : Pattern ι, t.cylinder ⊆ s.cylinder ∧
      ∃ b : Bool, ∀ x, p x ∈ t.cylinder → f x (e n) = b := by
    obtain ⟨a, ha⟩ := s.cylinder_nonempty
    obtain ⟨x, rfl⟩ := hps a
    let U := p ⁻¹' s.cylinder ∩ {y | f y (e n) = f x (e n)}
    have hU : IsOpen U := (s.cylinder_clopen.2.preimage hp).inter
      ((isOpen_discrete {f x (e n)}).preimage ((continuous_apply (e n)).comp hf))
    obtain ⟨V, ho, hne, hVU⟩ := hV U hU ⟨x, ha, rfl⟩
    obtain ⟨t, ht⟩ := Pattern.exists_cylinder ho hne
    refine ⟨t, ?_, f x (e n), fun y hy => (hVU (ht hy)).2⟩
    intro a ha
    obtain ⟨y, rfl⟩ := hps a
    exact (hVU (ht ha)).1
  choose next hnext using step
  let s : ℕ → Pattern ι := Nat.rec ⟨∅, countable_empty, fun _ => false⟩ next
  have hnext' (n : ℕ) : (s (n + 1)).cylinder ⊆ (s n).cylinder ∧
      ∃ b : Bool, ∀ x, p x ∈ (s (n + 1)).cylinder → f x (e n) = b :=
    hnext n (s n)
  have hanti : Antitone fun n => (s n).cylinder :=
    antitone_nat_of_succ_le fun n => (hnext' n).1
  obtain ⟨t, ht⟩ := Pattern.exists_lower s hanti
  choose b hb using fun n => (hnext' n).2
  let U := p ⁻¹' t.cylinder
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := t.cylinder_nonempty
    obtain ⟨x, rfl⟩ := hps a
    exact ⟨x, ha⟩
  have hsub : f '' U ⊆ {z : α → Bool | ∀ n, z (e n) = b n} := by
    rintro _ ⟨x, hx, rfl⟩ n
    exact hb n x (ht (n + 1) hx)
  intro hqo
  exact noInterior_fixedCoordinates e b
    ((hqo U (t.cylinder_clopen.2.preimage hp) hU).mono (interior_mono hsub))

private abbrev FirstUncountable := (Cardinal.aleph.{0} 1).ord.ToType

-- adapted from `YakovlevCH.I_uncountable` in proofs/WeaklyFirstCountable.CH.existsWeaklyFirstCountableCompactNotFirstCountable.lean
private theorem firstUncountable_uncountable : Uncountable FirstUncountable := by
  rw [uncountable_iff_not_countable]
  intro h
  have hle : Cardinal.mk FirstUncountable ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hcard : Cardinal.mk FirstUncountable = Cardinal.aleph 1 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  rw [hcard] at hle
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact (not_lt_of_ge hle) hlt

private theorem disproofAt : ¬ (type_of% @OMA.S_mo_401883.main.{u}) := by
  intro h
  let := firstUncountable_uncountable
  let A := Pattern.Completion (ULift.{u} FirstUncountable)
  let : CompactSpace A := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨E, topE, compactE, hausdorffE, extremallyE, p, hp, hps, hV⟩ := existsCover A
  let := topE
  let := compactE
  let := hausdorffE
  let := extremallyE
  have hE (x : E) : ¬ IsOpen ({x} : Set E) := by
    intro hx
    obtain ⟨V, hVo, ⟨a, ha⟩, hsub⟩ := hV {x} hx (singleton_nonempty x)
    have hVa : V = {a} := by
      apply Subset.antisymm ?_ (singleton_subset_iff.mpr ha)
      intro b hb
      obtain ⟨y, rfl⟩ := hps a
      obtain ⟨z, rfl⟩ := hps b
      have hy : y = x := hsub ha
      have hz : z = x := hsub hb
      exact congrArg p (hz.trans hy.symm)
    exact Pattern.not_open_singleton a (hVa ▸ hVo)
  obtain ⟨α, hα, f, hf, hqo⟩ := h E hE
  let := hα
  exact noQuasiOpen hp hps hV hf hqo

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401883.main) := OMA.disproofAt
