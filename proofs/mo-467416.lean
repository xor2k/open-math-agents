import OMAStatements.S_mo_467416

open OMA.S_mo_467416 ZFSet

universe u

theorem mem_dom' {x a : ZFSet.{u}} : a ∈ dom x ↔ ∃ b, ZFSet.pair a b ∈ x := by
  unfold dom
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨b, hb⟩
    refine ⟨ZFSet.mem_sUnion.2 ⟨{a}, ZFSet.mem_sUnion.2 ⟨_, hb, ?_⟩, ZFSet.mem_singleton.2 rfl⟩, b, hb⟩
    simp [ZFSet.pair]

theorem OD_dom {x : ZFSet.{u}} (h : OD x) : OD (dom x) := OD.dom h fun _ => mem_dom'

theorem OD_empty : OD (∅ : ZFSet.{u}) := by
  rw [← ZFSet.vonNeumann_zero]
  exact OD.level 0

theorem OD_sing {x : ZFSet.{u}} (h : OD x) : OD {x} := by
  rw [← ZFSet.pair_eq_singleton]
  exact OD.pair h h

theorem OD_insert {x y : ZFSet.{u}} (hx : OD x) (hy : OD y) : OD (insert x y) := by
  rw [ZFSet.insert_eq, ← ZFSet.sUnion_pair]
  exact OD.union (OD.pair (OD_sing hx) hy)

theorem fin_level (n : ℕ) : {a : ZFSet.{u} | a ∈ vonNeumann (n : Ordinal.{u})}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : {a : ZFSet.{u} | a ∈ vonNeumann ((n + 1 : ℕ) : Ordinal.{u})} ⊆
        (fun a : ZFSet.{u} => {b | b ∈ a}) ⁻¹' (𝒫 {a : ZFSet.{u} | a ∈ vonNeumann (n : Ordinal.{u})}) := by
      intro a ha
      have ha : a ∈ vonNeumann ((n + 1 : ℕ) : Ordinal.{u}) := ha
      rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset] at ha
      exact fun b hb => ha hb
    refine Set.Finite.subset (Set.Finite.preimage ?_ ih.finite_subsets) h1
    intro a _ b _ hab
    ext z
    exact Set.ext_iff.1 hab z

theorem OD_fin (S : Set ZFSet.{u}) (hS : S.Finite) :
    (∀ x ∈ S, OD x) → ∀ a : ZFSet.{u}, (∀ z, z ∈ a ↔ z ∈ S) → OD a := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _ a ha
    have : a = ∅ := by ext z; simp [ha]
    rw [this]
    exact OD_empty
  | @insert x S hx hS ih =>
    intro h a ha
    have h1 := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy)) (a.sep (· ∈ S)) (fun z => by
      rw [ZFSet.mem_sep, ha]
      exact ⟨fun h => h.2, fun h => ⟨Set.mem_insert_of_mem _ h, h⟩⟩)
    have h2 : a = insert x (a.sep (· ∈ S)) := by
      ext z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_sep, ha, Set.mem_insert_iff]
      tauto
    rw [h2]
    exact OD_insert (h x (Set.mem_insert _ _)) h1

theorem OD_hf (a : ZFSet.{u}) : a ∈ vonNeumann Ordinal.omega0.{u} → OD a := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro ha
    have h1 := ha
    rw [ZFSet.mem_vonNeumann, Ordinal.lt_omega0] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : a ⊆ vonNeumann (n : Ordinal.{u}) := ZFSet.subset_vonNeumann.2 hn.le
    refine OD_fin {z | z ∈ a} ((fin_level n).subset fun z hz => h2 hz) (fun z hz => ih z hz ?_) a
      fun z => Iff.rfl
    exact ZFSet.isTransitive_vonNeumann _ _ ha hz

theorem OD_mem {a X : ZFSet.{u}} (ha : OD a) (hX : OD X) : OD (X.sep fun y => a ∈ y) := by
  have h1 : OD ((ZFSet.prod {a} X).sep fun w => ∃ u v, w = ZFSet.pair u v ∧ u ∈ v) := by
    refine OD.eps (OD_sing ha) hX fun w => ?_
    rw [ZFSet.mem_sep, ZFSet.mem_prod]
    constructor
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, u', v', h, h'⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h
      exact ⟨u, hu, v, hv, rfl, h'⟩
    · rintro ⟨u, hu, v, hv, rfl, h⟩
      exact ⟨⟨u, hu, v, hv, rfl⟩, u, v, rfl, h⟩
  have h2 : OD ((ZFSet.prod X {a}).sep fun w => ∃ u v, w = ZFSet.pair u v ∧ v ∈ u) := by
    refine OD.swap h1 fun w => ?_
    rw [ZFSet.mem_sep, ZFSet.mem_prod]
    constructor
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, u', v', h, h'⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h
      exact ⟨u, v, rfl, ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨hv, hu⟩, v, u, rfl, h'⟩⟩
    · rintro ⟨u, v, rfl, h⟩
      obtain ⟨h3, v', u', h4, h5⟩ := ZFSet.mem_sep.1 h
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h4
      obtain ⟨h6, h7⟩ := ZFSet.pair_mem_prod.1 h3
      exact ⟨⟨u, h7, v, h6, rfl⟩, u, v, rfl, h5⟩
  refine OD.dom h2 fun w => ?_
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨a, ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨h3, ZFSet.mem_singleton.2 rfl⟩, w, a, rfl, h4⟩⟩
  · rintro ⟨v, h⟩
    obtain ⟨h3, u', v', h4, h5⟩ := ZFSet.mem_sep.1 h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h4
    obtain ⟨h6, h7⟩ := ZFSet.pair_mem_prod.1 h3
    rw [ZFSet.mem_singleton] at h7
    exact ⟨h6, h7 ▸ h5⟩

theorem generic {X x : ZFSet.{u}} (hX : OD X) (hx : x ∈ X) : IsGeneric X (G X x) := by
  have hdiff : ∀ A, OD A → x ∉ A → X \ A ∈ G X x := fun A hA hxA =>
    ⟨⟨OD.diff hX hA, fun z hz => (ZFSet.mem_sdiff.1 hz).1, x, ZFSet.mem_sdiff.2 ⟨hx, hxA⟩⟩,
      ZFSet.mem_sdiff.2 ⟨hx, hxA⟩⟩
  refine ⟨fun A hA => hA.1, ⟨⟨hX, fun _ h => h, x, hx⟩, hx⟩, fun A hA B hB hAB => ⟨hB, hAB hA.2⟩,
    fun A hA B hB => ?_, fun A hA => ?_, fun D hD => ?_⟩
  · have h1 : x ∈ A ∩ B := ZFSet.mem_inter.2 ⟨hA.2, hB.2⟩
    exact ⟨⟨OD.inter hA.1.1 hB.1.1, fun z hz => hA.1.2.1 (ZFSet.mem_inter.1 hz).1, x, h1⟩, h1⟩
  · by_cases h : x ∈ A
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr (hdiff A hA.1 h)
  · by_cases h : x ∈ (⋃₀ D : ZFSet)
    · obtain ⟨A, hA, hxA⟩ := ZFSet.mem_sUnion.1 h
      exact ⟨A, hA, hD.2.1 A hA, hxA⟩
    · obtain ⟨B, hB, hBA⟩ := hD.2.2 _ (hdiff _ (OD.union hD.1) h).1
      obtain ⟨z, hz⟩ := (hD.2.1 B hB).2.2
      exact absurd (ZFSet.mem_sUnion.2 ⟨B, hB, hz⟩) (ZFSet.mem_sdiff.1 (hBA hz)).2

theorem dom_cond {X Y P : ZFSet.{u}} (hP : Cond (ZFSet.prod X Y) P) : Cond X (dom P) := by
  refine ⟨OD_dom hP.1, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := mem_dom'.1 ha
    exact (ZFSet.pair_mem_prod.1 (hP.2.1 hb)).1
  · obtain ⟨z, hz⟩ := hP.2.2
    obtain ⟨a, -, b, -, rfl⟩ := ZFSet.mem_prod.1 (hP.2.1 hz)
    exact ⟨a, mem_dom'.2 ⟨b, hz⟩⟩

theorem lift_cond {X Y P q : ZFSet.{u}} (hY : OD Y) (hP : Cond (ZFSet.prod X Y) P) (hq : Cond X q)
    (h : q ⊆ dom P) : ∃ R, Cond (ZFSet.prod X Y) R ∧ R ⊆ P ∧ dom R = q := by
  have h1 : ∀ a b, ZFSet.pair a b ∈ P ∩ ZFSet.prod q Y ↔ ZFSet.pair a b ∈ P ∧ a ∈ q := by
    intro a b
    rw [ZFSet.mem_inter, ZFSet.pair_mem_prod]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (ZFSet.pair_mem_prod.1 (hP.2.1 h.1)).2⟩⟩
  refine ⟨P ∩ ZFSet.prod q Y, ⟨OD.inter hP.1 (OD.prod hq.1 hY),
    fun z hz => hP.2.1 (ZFSet.mem_inter.1 hz).1, ?_⟩, fun z hz => (ZFSet.mem_inter.1 hz).1, ?_⟩
  · obtain ⟨a, ha⟩ := hq.2.2
    obtain ⟨b, hb⟩ := mem_dom'.1 (h ha)
    exact ⟨_, (h1 a b).2 ⟨hb, ha⟩⟩
  · ext a
    rw [mem_dom']
    constructor
    · rintro ⟨b, hb⟩
      exact ((h1 a b).1 hb).2
    · intro ha
      obtain ⟨b, hb⟩ := mem_dom'.1 (h ha)
      exact ⟨b, (h1 a b).2 ⟨hb, ha⟩⟩

theorem proj_G {X Y x y : ZFSet.{u}} (hY : OD Y) (hy : y ∈ Y) :
    dom '' G (ZFSet.prod X Y) (ZFSet.pair x y) = G X x := by
  ext A
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨dom_cond hP.1, mem_dom'.2 ⟨y, hP.2⟩⟩
  · rintro ⟨hA, hxA⟩
    have hm : ZFSet.pair x y ∈ ZFSet.prod A Y := ZFSet.pair_mem_prod.2 ⟨hxA, hy⟩
    refine ⟨ZFSet.prod A Y, ⟨⟨OD.prod hA.1 hY, fun z hz => ?_, _, hm⟩, hm⟩, ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hz
      exact ZFSet.pair_mem_prod.2 ⟨hA.2.1 ha, hb⟩
    · ext a
      rw [mem_dom']
      exact ⟨fun ⟨b, hb⟩ => (ZFSet.pair_mem_prod.1 hb).1, fun ha => ⟨y, ZFSet.pair_mem_prod.2 ⟨ha, hy⟩⟩⟩

theorem OD_Rl : OD (Rl.{u}) := by
  unfold Rl
  rw [← ZFSet.vonNeumann_add_one]
  exact OD.level _

theorem OD_RlPow : ∀ n, OD (RlPow.{u} n)
  | 0 => OD_sing OD_empty
  | n + 1 => OD.prod (OD_RlPow n) OD_Rl

theorem tup_mem (s : ℕ → ZFSet.{u}) (hs : ∀ n, s n ∈ Rl) : ∀ n, tup s n ∈ RlPow n
  | 0 => ZFSet.mem_singleton.2 rfl
  | n + 1 => ZFSet.pair_mem_prod.2 ⟨tup_mem s hs n, hs n⟩

theorem OMA.solution : type_of% @OMA.S_mo_467416.main := by
  refine ⟨fun X hX => ⟨fun x hx => generic hX hx, fun A hA => ?_⟩, fun X hX hXR x hx a => ?_,
    fun X Y hX hY => ⟨fun P hP => ⟨dom_cond hP, fun q hq h => lift_cond hY hP hq h⟩,
      fun x hx y hy => proj_G hY hy⟩, OD_RlPow, fun s hs n => ⟨generic (OD_RlPow n) (tup_mem s hs n),
      proj_G OD_Rl (hs n)⟩, fun n P t hP ht => ?_⟩
  · obtain ⟨x, hx⟩ := hA.2.2
    exact ⟨x, hA.2.1 hx, hA, hx⟩
  · constructor
    · intro ha
      have ha' : a ∈ vonNeumann Ordinal.omega0 := ZFSet.mem_powerset.1 (hXR hx) ha
      have hm : x ∈ X.sep fun y => a ∈ y := ZFSet.mem_sep.2 ⟨hx, ha⟩
      exact ⟨ha', _, ⟨⟨OD_mem (OD_hf a ha') hX, ZFSet.sep_subset, x, hm⟩, hm⟩,
        fun y hy => (ZFSet.mem_sep.1 hy).2⟩
    · rintro ⟨-, A, hA, h⟩
      exact h x hA.2
  · obtain ⟨y, hy⟩ := mem_dom'.1 ht
    exact ⟨y, (ZFSet.pair_mem_prod.1 (hP.2.1 hy)).2, hP, hy⟩
