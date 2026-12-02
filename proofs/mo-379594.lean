import OMAStatements.S_mo_379594

open OMA.S_mo_379594

private abbrev Baire := ℕ → ℕ

private structure Cylinder where
  center : Baire
  level : ℕ
  cut : ℕ

private def Cylinder.agrees (p : Cylinder) (x : Baire) : Prop :=
  ∀ i < p.level, x i = p.center i

private def Cylinder.tail (p : Cylinder) (x : Baire) : Prop :=
  p.agrees x ∧ p.cut ≤ x p.level

private def Cylinder.basic (p : Cylinder) : Set Baire := {x | ¬ p.tail x}

private def Cylinder.point (p : Cylinder) (k : ℕ) : Baire :=
  Function.update p.center p.level k

private lemma Cylinder.agrees_point (p : Cylinder) (k : ℕ) : p.agrees (p.point k) :=
  fun _ hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _

private lemma Cylinder.point_level (p : Cylinder) (k : ℕ) : p.point k p.level = k :=
  Function.update_self ..

private def family : Set (Set Baire) :=
  {s | ∀ x ∈ s, ∃ p : Cylinder, x ∈ p.basic ∧ p.basic ⊆ s}

private lemma basic_mem (p : Cylinder) : p.basic ∈ family :=
  fun _ hx => ⟨p, hx, fun _ hy => hy⟩

private lemma union_mem (S : Set (Set Baire)) (hS : S ⊆ family) : ⋃₀ S ∈ family := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 hx
  obtain ⟨p, hp, hsub⟩ := hS hs x hxs
  exact ⟨p, hp, fun y hy => Set.mem_sUnion.2 ⟨s, hs, hsub hy⟩⟩

private noncomputable def outside (s : Set Baire) : Baire := by
  classical
  exact if h : ∃ x, x ∉ s then h.choose else fun _ => 0

private lemma outside_not_mem {s : Set Baire} (h : ∃ x, x ∉ s) : outside s ∉ s := by
  classical
  simpa only [outside, dif_pos h] using h.choose_spec

private noncomputable def cutoff (n : ℕ) (V : Set (Set Baire)) : ℕ := by
  classical
  exact if h : V.Finite then h.toFinset.sup (fun s => outside s n) else 0

private lemma le_cutoff {n : ℕ} {V : Set (Set Baire)} (hV : V.Finite)
    {s : Set Baire} (hs : s ∈ V) : outside s n ≤ cutoff n V := by
  classical
  rw [cutoff, dif_pos hV]
  exact Finset.le_sup (f := fun s => outside s n) (hV.mem_toFinset.2 hs)

private noncomputable def history (l : List (Set (Set Baire))) : Baire :=
  fun i => cutoff i (l[i]?.getD ∅)

private noncomputable def strategy (l : List (Set (Set Baire))) : Set (Set Baire) :=
  Set.range fun k => (Cylinder.mk (history l) l.length k).basic

private lemma strategy_cover (l : List (Set (Set Baire))) : IsCover family (strategy l) := by
  constructor
  · rintro _ ⟨k, rfl⟩
    exact basic_mem _
  · apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_sUnion.2 ⟨_, ⟨x l.length + 1, rfl⟩, ?_⟩
    exact fun hx => Nat.not_succ_le_self _ hx.2

private lemma one_wins : OneWins family := by
  classical
  refine ⟨strategy, strategy_cover, ?_⟩
  intro V hV hcover
  let x : Baire := fun n => cutoff n (V n)
  have hx : x ∈ ⋃₀ (⋃ n, V n) := hcover.symm ▸ Set.mem_univ x
  obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 hx
  obtain ⟨n, hsn⟩ := Set.mem_iUnion.1 hs
  obtain ⟨k, hk⟩ := (hV n).1 hsn
  let l := (List.range n).map V
  change (Cylinder.mk (history l) l.length k).basic = s at hk
  let p : Cylinder := ⟨history l, l.length, k⟩
  change p.basic = s at hk
  have hlevel : p.level = n := by simp [p, l]
  have hproper : ∃ y, y ∉ s := by
    refine ⟨p.point p.cut, ?_⟩
    rw [← hk]
    intro hy
    apply hy
    exact ⟨p.agrees_point p.cut, (p.point_level p.cut).ge⟩
  have hout : p.tail (outside s) := by
    have hsub : p.basic ⊆ s := hk.le
    exact not_not.mp fun hm => outside_not_mem hproper (hsub hm)
  have hbound : outside s n ≤ x n := le_cutoff (hV n).2 hsn
  rw [← hk] at hxs
  apply hxs
  refine ⟨?_, ?_⟩
  · intro i hi
    have hin : i < n := hlevel ▸ hi
    simp [p, history, l, List.getElem?_map, List.getElem?_range hin, x]
  · have hcut := hout.2
    rw [hlevel] at hcut ⊢
    exact hcut.trans hbound

-- Pairwise compatible tails at unbounded levels determine a point in every tail.
private lemma exists_max_level (R : Set Cylinder)
    (hcover : ∀ x : Baire, ∃ p ∈ R, x ∈ p.basic)
    (hpair : ∀ p ∈ R, ∀ q ∈ R, ∃ x, p.tail x ∧ q.tail x) :
    ∃ p ∈ R, ∀ q ∈ R, q.level ≤ p.level := by
  classical
  have hbdd : ∃ m : ℕ, ∀ p ∈ R, p.level ≤ m := by
    by_contra! h
    choose g hg hlevel using h
    let x : Baire := fun i => (g i).center i
    obtain ⟨p, hp, hxp⟩ := hcover x
    apply hxp
    constructor
    · intro i hi
      obtain ⟨y, hyp, hyg⟩ := hpair p hp (g i) (hg i)
      exact (hyg.1 i (hlevel i)).symm.trans (hyp.1 i hi)
    · obtain ⟨y, hyp, hyg⟩ := hpair p hp (g p.level) (hg p.level)
      exact hyp.2.trans_eq (hyg.1 p.level (hlevel p.level))
  obtain ⟨m, hm⟩ := hbdd
  have hfinite : (Cylinder.level '' R).Finite :=
    (Set.finite_Iic m).subset (by rintro _ ⟨p, hp, rfl⟩; exact hm p hp)
  obtain ⟨r, hr, _⟩ := hcover (fun _ => 0)
  obtain ⟨l, ⟨p, hp, rfl⟩, hmax⟩ :=
    Set.exists_max_image (Cylinder.level '' R) id hfinite
      ⟨r.level, Set.mem_image_of_mem _ hr⟩
  exact ⟨p, hp, fun q hq => hmax q.level (Set.mem_image_of_mem _ hq)⟩

private lemma select_two {U : ℕ → Set (Set Baire)} {i j : ℕ} {a b : Set Baire}
    (ha : a ∈ U i) (hb : b ∈ U j) (hab : ∀ x, x ∈ a ∨ x ∈ b) :
    ∃ V : ℕ → Set (Set Baire), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
      ⋃₀ (⋃ n, V n) = Set.univ := by
  let V (n : ℕ) : Set (Set Baire) := {s | n = i ∧ s = a} ∪ {s | n = j ∧ s = b}
  refine ⟨V, fun n => ⟨?_, ?_⟩, Set.eq_univ_of_forall fun x => ?_⟩
  · intro s hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha
    · exact hb
  · apply ((Set.finite_singleton a).union (Set.finite_singleton b)).subset
    intro s hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hab x with hxa | hxb
    · exact Set.mem_sUnion.2 ⟨a, Set.mem_iUnion.2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hxa⟩
    · exact Set.mem_sUnion.2 ⟨b, Set.mem_iUnion.2 ⟨j, Or.inr ⟨rfl, rfl⟩⟩, hxb⟩

private lemma sfin : SFin family := by
  classical
  intro U hU
  have hlift (n : ℕ) (x : Baire) :
      ∃ p : Cylinder, x ∈ p.basic ∧ ∃ s ∈ U n, p.basic ⊆ s := by
    have hx : x ∈ ⋃₀ U n := (hU n).2.symm ▸ Set.mem_univ x
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 hx
    obtain ⟨p, hp, hsub⟩ := (hU n).1 hs x hxs
    exact ⟨p, hp, s, hs, hsub⟩
  let R : Set Cylinder := {p | ∃ n, ∃ s ∈ U n, p.basic ⊆ s}
  by_cases hpair : ∀ p ∈ R, ∀ q ∈ R, ∃ x, p.tail x ∧ q.tail x
  · have hcover (x : Baire) : ∃ p ∈ R, x ∈ p.basic := by
      obtain ⟨p, hp, hs⟩ := hlift 0 x
      exact ⟨p, ⟨0, hs⟩, hp⟩
    obtain ⟨p, hp, hmax⟩ := exists_max_level R hcover hpair
    -- At the maximal level every cover must contain generators with arbitrarily large cut.
    have hcut (n : ℕ) : ∃ s ∈ U n, ∃ q : Cylinder,
        q.level = p.level ∧ n < q.cut ∧ q.basic ⊆ s := by
      obtain ⟨q, hq, s, hs, hsub⟩ := hlift n (p.point n)
      have hqR : q ∈ R := ⟨n, s, hs, hsub⟩
      obtain ⟨y, hpy, hqy⟩ := hpair p hp q hqR
      have hle := hmax q hqR
      have hagree : q.agrees (p.point n) := by
        intro i hi
        have hip := hi.trans_le hle
        exact (p.agrees_point n i hip).trans ((hpy.1 i hip).symm.trans (hqy.1 i hi))
      have heq : q.level = p.level := by
        apply le_antisymm hle
        by_contra! hlt
        apply hq
        have hv : y q.level = p.point n q.level :=
          (hpy.1 _ hlt).trans (p.agrees_point n _ hlt).symm
        exact ⟨hagree, hqy.2.trans_eq hv⟩
      refine ⟨s, hs, q, heq, ?_, hsub⟩
      have hlt : p.point n q.level < q.cut :=
        Nat.lt_of_not_ge fun h => hq ⟨hagree, h⟩
      rwa [heq, p.point_level] at hlt
    choose s hs q hlevel hcut hsub using hcut
    refine ⟨fun n => {s n}, fun n => ⟨Set.singleton_subset_iff.2 (hs n),
      Set.finite_singleton _⟩, Set.eq_univ_of_forall fun x => ?_⟩
    let n := x p.level
    refine Set.mem_sUnion.2 ⟨s n, Set.mem_iUnion.2 ⟨n, rfl⟩, hsub n ?_⟩
    intro hx
    have hxcut := hx.2
    rw [hlevel n] at hxcut
    exact (hcut n).not_ge hxcut
  · push Not at hpair
    obtain ⟨p, hp, q, hq, hne⟩ := hpair
    obtain ⟨i, a, ha, hpa⟩ := hp
    obtain ⟨j, b, hb, hqb⟩ := hq
    refine select_two ha hb fun x => ?_
    by_cases h : x ∈ p.basic
    · exact Or.inl (hpa h)
    · exact Or.inr (hqb fun hx => hne x (not_not.mp h) hx)

theorem OMA.solution : type_of% @OMA.S_mo_379594.main := by
  exact ⟨Baire, family, union_mem, one_wins, sfin⟩
