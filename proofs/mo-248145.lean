import OMAStatements.S_mo_248145

namespace OMA.S_mo_248145.Helpers

open scoped commutatorElement

private theorem elemBase (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G]
    (h : B G) : ElemClosure B G :=
  fun _ hB _ _ _ _ _ => hB G h

private theorem elemSQ (B : ∀ (G : Type) [Group G], Prop) : IsSQClosed (ElemClosure B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h C hb hi hs hq he hd
    exact hi G H e (h C hb hi hs hq he hd)
  · intro G _ S h C hb hi hs hq he hd
    exact hs G S (h C hb hi hs hq he hd)
  · intro G _ S _ h C hb hi hs hq he hd
    exact hq G S (h C hb hi hs hq he hd)

private theorem elemIdem (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] :
    ElemClosure (ElemClosure B) G ↔ ElemClosure B G := by
  constructor
  · intro h C hb hi hs hq he hd
    exact h C (fun H _ hH => hH C hb hi hs hq he hd) hi hs hq he hd
  · exact elemBase (ElemClosure B) G

private theorem elemMono (B D : ∀ (G : Type) [Group G], Prop)
    (hBD : ∀ (G : Type) [Group G], B G → D G) (G : Type) [Group G]
    (h : ElemClosure B G) : ElemClosure D G :=
  fun C hc hi hs hq he hd => h C (fun H _ hH => hc H (hBD H hH)) hi hs hq he hd

private theorem baseSQ : IsSQClosed BaseFA := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e hG
    rcases hG with hfin | hcomm
    · exact Or.inl (Finite.of_equiv G e.toEquiv)
    · exact Or.inr fun a b => by
        simpa using congrArg e (hcomm (e.symm a) (e.symm b))
  · intro G _ S hG
    rcases hG with hfin | hcomm
    · exact Or.inl Subtype.finite
    · exact Or.inr fun a b => Subtype.ext (hcomm a.1 b.1)
  · intro G _ N _ hG
    rcases hG with hfin | hcomm
    · exact Or.inl (Finite.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective)
    · refine Or.inr fun a b => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
      rw [← map_mul, ← map_mul, hcomm]

private theorem nilpotentSQ : IsSQClosed (fun G _ => Group.IsNilpotent G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact (Group.isNilpotent_congr e).mp h
  · intro G _ S h
    infer_instance
  · intro G _ N _ h
    exact Group.nilpotent_of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective

private theorem solvableSQ : IsSQClosed (fun G _ => Group.IsSolvable G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective
  · intro G _ S h
    infer_instance
  · intro G _ N _ h
    exact Group.isSolvable_of_surjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

private theorem finiteSubgroupOfLE {G : Type} [Group G] {K L : Subgroup G}
    (h : K ≤ L) [Finite L] : Finite K :=
  Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

private theorem finiteMap {G H : Type} [Group G] [Group H]
    (f : G →* H) (K : Subgroup G) [Finite K] : Finite (K.map f) := by
  refine Finite.of_surjective (fun x : K => (⟨f x, Subgroup.mem_map_of_mem f x.2⟩ : K.map f)) ?_
  intro y
  obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

private theorem localFiniteSurj {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hG : IsLocallyFinite G) : IsLocallyFinite H := by
  classical
  intro s
  let g : H → G := fun y => Classical.choose (hf y)
  have hg (y : H) : f (g y) = y := Classical.choose_spec (hf y)
  have himg : f '' (↑(s.image g) : Set G) = (s : Set H) := by
    rw [Finset.coe_image, Set.image_image]
    simp [hg]
  have := hG (s.image g)
  rw [← himg, ← MonoidHom.map_closure]
  exact finiteMap f _

private theorem localFiniteSQ : IsSQClosed IsLocallyFinite := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact localFiniteSurj e.toMonoidHom e.surjective h
  · intro G _ S h s
    classical
    have := h (s.image S.subtype)
    have hmap : (Subgroup.closure (s : Set S)).map S.subtype =
        Subgroup.closure (↑(s.image S.subtype) : Set G) := by
      rw [MonoidHom.map_closure, Finset.coe_image]
    refine Finite.of_injective
      (fun x : Subgroup.closure (s : Set S) =>
        (⟨S.subtype x.1, hmap ▸ Subgroup.mem_map_of_mem S.subtype x.2⟩ :
          Subgroup.closure (↑(s.image S.subtype) : Set G))) ?_
    intro x y he
    exact Subtype.ext (S.subtype_injective
      (congrArg (fun z : Subgroup.closure (↑(s.image S.subtype) : Set G) => z.1) he))
  · intro G _ N _ h
    exact localFiniteSurj (QuotientGroup.mk' N) QuotientGroup.mk_surjective h

private theorem localFiniteProd {G H : Type} [Group G] [Group H]
    (hG : IsLocallyFinite G) (hH : IsLocallyFinite H) : IsLocallyFinite (G × H) := by
  classical
  intro s
  let K := Subgroup.closure (↑(s.image Prod.fst) : Set G)
  let L := Subgroup.closure (↑(s.image Prod.snd) : Set H)
  have : Finite K := hG _
  have : Finite L := hH _
  have : Finite (K.prod L) := Finite.of_equiv (K × L) (K.prodEquiv L).symm.toEquiv
  apply finiteSubgroupOfLE (L := K.prod L)
  rw [Subgroup.closure_le]
  intro x hx
  exact ⟨Subgroup.subset_closure (Finset.mem_image_of_mem Prod.fst hx),
    Subgroup.subset_closure (Finset.mem_image_of_mem Prod.snd hx)⟩

private theorem localFiniteUnits : IsLocallyFinite (ℕ → ℤˣ) := by
  classical
  intro s
  have : Finite ℤˣ := by
    refine Finite.of_surjective (fun b : Bool => if b then (-1 : ℤˣ) else 1) ?_
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let f : ((s → ℤˣ) → ℤˣ) →* (ℕ → ℤˣ) :=
    { toFun := fun g n => g (fun x => x.1 n)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have : Finite f.range := by
    refine Finite.of_surjective (fun x => (⟨f x, ⟨x, rfl⟩⟩ : f.range)) ?_
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  apply finiteSubgroupOfLE (L := f.range)
  rw [Subgroup.closure_le]
  intro x hx
  exact ⟨fun g => g ⟨x, hx⟩, rfl⟩

private theorem notBaseProd {G H : Type} [Group G] [Group H] [Infinite G]
    {a b : H} (hne : a * b ≠ b * a) : ¬ BaseFA (G × H) := by
  rintro (hfin | hcomm)
  · have : Finite G := Finite.of_injective (fun g : G => (g, (1 : H)))
      (fun _ _ h => congrArg Prod.fst h)
    exact not_finite G
  · exact hne (congrArg Prod.snd (hcomm (1, a) (1, b)))

private theorem permThreeSolvable : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  let f : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
  have hcomm : ∀ a b : Equiv.Perm (Fin 3), f a = 1 → f b = 1 → a * b = b * a := by
    decide
  have : Group.IsSolvable f.ker :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (hcomm a.1 b.1 a.2 b.2)
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

private theorem permThreeNoncomm :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

private theorem permThreeNotNilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries
    (⊤ : Subgroup (Equiv.Perm (Fin 3)))).mp
    (Group.isNilpotent_top.mpr h)
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hne : c ≠ 1 := by decide
  have hcomm : ⁅a, c⁆ = c := by decide
  have hm (k : ℕ) : c ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact hcomm ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) ih
  exact hne (Subgroup.mem_bot.mp (hn ▸ hm n))

private theorem solvableElem (G : Type) [Group G] (hG : Group.IsSolvable G) :
    ElemClosure BaseFA G := by
  intro C hb hi hs hq he hd
  have aux (n : ℕ) : ∀ (H : Type) [Group H], derivedSeries H n = ⊥ → C H := by
    induction n with
    | zero =>
      intro H _ hn
      rw [derivedSeries_zero] at hn
      have : Subsingleton H := ⟨fun a b =>
        (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top a)).trans
          (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top b)).symm⟩
      exact hb H (Or.inl inferInstance)
    | succ n ih =>
      intro H _ hn
      let K := commutator H
      have hmap (k : ℕ) : (derivedSeries K k).map K.subtype = derivedSeries H (k + 1) := by
        induction k with
        | zero =>
          rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
          exact (derivedSeries_one H).symm
        | succ k ihk =>
          rw [derivedSeries_succ, Subgroup.map_commutator, ihk, derivedSeries_succ H (k + 1)]
      have hk : derivedSeries K n = ⊥ :=
        (Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective).mp ((hmap n).trans hn)
      have hQ : C (Abelianization H) := hb _ (Or.inr mul_comm)
      exact he H K (ih K hk) hQ
  obtain ⟨n, hn⟩ := hG
  exact aux n G hn

private theorem localFiniteElem (G : Type) [Group G] (hG : IsLocallyFinite G) :
    ElemClosure BaseFA G := by
  classical
  intro C hb hi hs hq he hd
  let F : Finset G → Subgroup G := fun s => Subgroup.closure (s : Set G)
  have hdir : Directed (· ≤ ·) F := by
    intro s t
    exact ⟨s ∪ t, Subgroup.closure_mono (by simp), Subgroup.closure_mono (by simp)⟩
  refine hd G (Finset G) F hdir ?_ (fun s => hb _ (Or.inl (hG s)))
  rw [eq_top_iff]
  intro g _
  exact (Subgroup.mem_iSup_of_directed hdir).mpr
    ⟨{g}, Subgroup.subset_closure (by simp)⟩

private theorem elemAdjoin (P : ∀ (G : Type) [Group G], Prop)
    (hp : ∀ (G : Type) [Group G], P G → ElemClosure BaseFA G) (G : Type) [Group G] :
    ElemClosure (fun H _ => BaseFA H ∨ P H) G ↔ ElemClosure BaseFA G := by
  constructor
  · intro h C hb hi hs hq he hd
    exact h C (fun H _ hh => hh.elim (hb H) (fun hP => hp H hP C hb hi hs hq he hd))
      hi hs hq he hd
  · exact elemMono BaseFA _ (fun _ _ => Or.inl) G

end OMA.S_mo_248145.Helpers

open OMA.S_mo_248145 OMA.S_mo_248145.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_248145.main := by
  refine ⟨?_, elemMono, ⟨baseSQ, nilpotentSQ, solvableSQ, localFiniteSQ⟩, ?_, ?_, ?_⟩
  · intro B
    exact ⟨elemBase B, elemIdem B, elemSQ B⟩
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, notBaseProd permThreeNoncomm⟩,
      ⟨?_, ?_⟩, ⟨fun _ => Subtype.finite, Equiv.Perm.not_isSolvable_fin_5⟩⟩
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hp : IsPGroup 2 (DihedralGroup 4) :=
        IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
      have : Group.IsNilpotent (DihedralGroup 4) := hp.isNilpotent
      infer_instance
    · exact notBaseProd (a := DihedralGroup.r 1) (b := DihedralGroup.sr 0) (by decide)
    · have := permThreeSolvable
      exact Group.isSolvable_of_ker_le_range
        (MonoidHom.inl (Multiplicative ℤ) (Equiv.Perm (Fin 3)))
        (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3))) (by
          rintro ⟨a, b⟩ hb
          change b = 1 at hb
          exact ⟨a, by subst b; rfl⟩)
    · intro h
      exact permThreeNotNilpotent
        (Group.nilpotent_of_surjective (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3)))
          Prod.snd_surjective)
    · exact localFiniteProd localFiniteUnits (fun _ => Subtype.finite)
    · have : Infinite (ℕ → ℤˣ) := by
        refine Infinite.of_injective (fun k n : ℕ => if n = k then (-1 : ℤˣ) else 1) ?_
        intro a b h
        by_contra hab
        have hval := congrFun h a
        simp [hab] at hval
      exact notBaseProd permThreeNoncomm
  · intro G _
    exact ⟨solvableElem G, localFiniteElem G⟩
  · intro G _
    exact ⟨elemAdjoin (fun H _ => Group.IsNilpotent H)
        (fun H _ h => solvableElem H inferInstance) G,
      elemAdjoin (fun H _ => Group.IsSolvable H) solvableElem G,
      elemAdjoin IsLocallyFinite localFiniteElem G⟩
