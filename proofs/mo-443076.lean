import OMAStatements.S_mo_443076
import Mathlib
open OMA.S_mo_443076
open Set TopologicalSpace

namespace OMA.Mo443076

def productOpen {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (W : Set (X × Bool)) : Prop :=
  letI : TopologicalSpace Bool := τ
  IsOpen W

lemma graph_eq {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool) :
    graphTopology X τ = generateFrom (graphOpen '' {W : Set (X × Bool) | productOpen τ W}) :=
  rfl

lemma graph_isOpen {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    {W : Set (X × Bool)} (hW : productOpen τ W) :
    @IsOpen _ (graphTopology X τ) (graphOpen W) := by
  rw [graph_eq]
  exact isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩

lemma product_section {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    {W : Set (X × Bool)} (hW : productOpen τ W) (x : X) :
    @IsOpen Bool τ ((fun b => (x, b)) ⁻¹' W) := by
  letI : TopologicalSpace Bool := τ
  exact hW.preimage (continuous_const.prodMk continuous_id)

lemma product_slice {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    {W : Set (X × Bool)} (hW : productOpen τ W) (b : Bool) :
    IsOpen ((fun x => (x, b)) ⁻¹' W) := by
  letI : TopologicalSpace Bool := τ
  exact hW.preimage (continuous_id.prodMk continuous_const)

lemma rect_open {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) :
    productOpen ⊥ (U ×ˢ ({true} : Set Bool) ∪ V ×ˢ ({false} : Set Bool)) := by
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  exact (hU.prod (isOpen_discrete _)).union (hV.prod (isOpen_discrete _))

lemma graph_rect {X : Type*} (U V : Set X) :
    graphOpen (U ×ˢ ({true} : Set Bool) ∪ V ×ˢ ({false} : Set Bool)) =
      {A | A ⊆ U ∧ Aᶜ ⊆ V} := by
  ext A
  simp [graphOpen, Set.subset_def]

lemma open_of_le {Y : Type*} {t s : TopologicalSpace Y} (h : t ≤ s)
    {G : Set Y} (hG : @IsOpen _ s G) : @IsOpen _ t G :=
  TopologicalSpace.le_def.mp h G hG

lemma generated_imp {Y : Type*} {g : Set (Set Y)} {a b : Y}
    (hgen : ∀ G ∈ g, a ∈ G → b ∈ G) {G : Set Y}
    (hG : @IsOpen _ (generateFrom g) G) : a ∈ G → b ∈ G := by
  change GenerateOpen g G at hG
  induction hG with
  | basic G hG => exact hgen G hG
  | univ => exact fun _ => mem_univ b
  | inter U V _ _ hU hV => exact fun h => ⟨hU h.1, hV h.2⟩
  | sUnion C _ ih =>
    intro h
    obtain ⟨U, hU, ha⟩ := mem_sUnion.mp h
    exact mem_sUnion.mpr ⟨U, hU, ih U hU ha⟩

def hit {X : Type*} (U : Set X) : Set (Set X) :=
  {A | (A ∩ U).Nonempty}

lemma vietoris_eq {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.vietoris X =
      generateFrom (powerset '' {U : Set X | IsOpen U} ∪ hit '' {U : Set X | IsOpen U}) :=
  rfl

lemma upper_open {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    @IsOpen _ (TopologicalSpace.vietoris X) (powerset U) := by
  rw [vietoris_eq]
  exact isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

lemma hit_open {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    @IsOpen _ (TopologicalSpace.vietoris X) (hit U) := by
  rw [vietoris_eq]
  exact isOpen_generateFrom_of_mem (Or.inr ⟨U, hU, rfl⟩)

lemma graph_bot_finer {X : Type*} [TopologicalSpace X] :
    graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X := by
  classical
  constructor
  · intro h
    constructor
    intro x
    by_contra hn
    have hg : @IsOpen _ (graphTopology X ⊥) (hit (univ : Set X)) :=
      open_of_le h (hit_open isOpen_univ)
    rw [graph_eq] at hg
    have hp : ({x} : Set X) ∈ hit (univ : Set X) → (∅ : Set X) ∈ hit (univ : Set X) := by
      apply generated_imp _ hg
      rintro G ⟨W, hW, rfl⟩ hA
      have hs := product_slice hW false
      have hx : (x, false) ∈ W := by
        by_contra hx
        have he : (fun y : X => (y, false)) ⁻¹' W = ({x} : Set X)ᶜ := by
          ext y
          constructor
          · intro hy hyx
            have hy' : y = x := mem_singleton_iff.mp hyx
            subst y
            exact hx hy
          · exact hA.2 y
        exact hn (isOpen_compl_iff.mp (he ▸ hs))
      refine ⟨by simp, ?_⟩
      intro y _
      by_cases hy : y ∈ ({x} : Set X)
      · rwa [mem_singleton_iff.mp hy]
      · exact hA.2 y hy
    simpa [hit] using hp ⟨x, by simp⟩
  · intro h
    letI : T1Space X := h
    rw [vietoris_eq, le_generateFrom_iff_subset_isOpen]
    rintro G (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · change @IsOpen _ (graphTopology X ⊥) (powerset U)
      have hr := graph_isOpen (rect_open hU isOpen_univ)
      rw [graph_rect] at hr
      convert hr using 1
      ext A
      simp [Set.mem_powerset_iff]
    · change @IsOpen _ (graphTopology X ⊥) (hit U)
      have he : hit U =
          ⋃ x : U, graphOpen ((univ : Set X) ×ˢ ({true} : Set Bool) ∪
            ({x.val} : Set X)ᶜ ×ˢ ({false} : Set Bool)) := by
        ext A
        simp only [hit, mem_setOf_eq, mem_iUnion, graph_rect]
        constructor
        · rintro ⟨x, hx, hu⟩
          refine ⟨⟨x, hu⟩, subset_univ _, ?_⟩
          intro y hy hyx
          have hy' : y = x := mem_singleton_iff.mp hyx
          subst y
          exact hy hx
        · rintro ⟨x, _, hx⟩
          refine ⟨x.val, ?_, x.property⟩
          by_contra hn
          exact hx hn (mem_singleton x.val)
      rw [he]
      letI : TopologicalSpace (Set X) := graphTopology X ⊥
      exact isOpen_iUnion (fun x =>
        graph_isOpen (rect_open isOpen_univ isClosed_singleton.isOpen_compl))

lemma finite_witness {X : Type*} [TopologicalSpace X] {G : Set (Set X)}
    (hG : @IsOpen _ (TopologicalSpace.vietoris X) G) :
    (univ : Set X) ∈ G → ∃ A : Set X, A.Finite ∧ ∀ B : Set X, A ⊆ B → B ∈ G := by
  rw [vietoris_eq] at hG
  change GenerateOpen _ G at hG
  induction hG with
  | basic G hG =>
    intro h
    rcases hG with (⟨U, _, rfl⟩ | ⟨U, _, rfl⟩)
    · exact ⟨∅, finite_empty, fun B _ => (subset_univ B).trans h⟩
    · obtain ⟨x, _, hx⟩ := h
      exact ⟨{x}, finite_singleton x, fun B hB => ⟨x, hB (mem_singleton x), hx⟩⟩
  | univ => exact fun _ => ⟨∅, finite_empty, fun B _ => mem_univ B⟩
  | inter U V _ _ hU hV =>
    rintro ⟨hu, hv⟩
    obtain ⟨A, hA, ha⟩ := hU hu
    obtain ⟨B, hB, hb⟩ := hV hv
    exact ⟨A ∪ B, hA.union hB, fun C hC =>
      ⟨ha C (subset_union_left.trans hC), hb C (subset_union_right.trans hC)⟩⟩
  | sUnion C _ ih =>
    intro h
    obtain ⟨U, hU, hu⟩ := mem_sUnion.mp h
    obtain ⟨A, hA, ha⟩ := ih U hU hu
    exact ⟨A, hA, fun B hB => mem_sUnion.mpr ⟨U, hU, ha B hB⟩⟩

lemma discrete_finite_of_open_univ {X : Type*} [TopologicalSpace X]
    (hG : @IsOpen _ (TopologicalSpace.vietoris X) ({(univ : Set X)} : Set (Set X))) :
    Finite X ∧ DiscreteTopology X := by
  classical
  constructor
  · obtain ⟨A, hA, ha⟩ := finite_witness hG (mem_singleton _)
    have he : A = univ := mem_singleton_iff.mp (ha A Subset.rfl)
    exact finite_univ_iff.mp (he ▸ hA)
  · apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    by_contra hn
    rw [vietoris_eq] at hG
    have hc : (univ : Set X) ∈ ({(univ : Set X)} : Set (Set X)) →
        ({x} : Set X)ᶜ ∈ ({(univ : Set X)} : Set (Set X)) := by
      apply generated_imp _ hG
      rintro G (⟨U, _, rfl⟩ | ⟨U, hU, rfl⟩) h
      · exact (subset_univ _).trans h
      · by_contra hh
        obtain ⟨y, _, hy⟩ := h
        have hsub : U ⊆ ({x} : Set X) := by
          intro z hz
          by_contra hzx
          exact hh ⟨z, hzx, hz⟩
        have hyx : y = x := mem_singleton_iff.mp (hsub hy)
        have he : U = ({x} : Set X) :=
          Subset.antisymm hsub (singleton_subset_iff.mpr (hyx ▸ hy))
        exact hn (he ▸ hU)
    have he := mem_singleton_iff.mp (hc (mem_singleton _))
    have hx : x ∈ ({x} : Set X)ᶜ := he ▸ mem_univ x
    exact hx (mem_singleton x)

lemma vietoris_le_of_finite_discrete {X : Type*} [TopologicalSpace X]
    (hf : Finite X) (hd : DiscreteTopology X) (τ : TopologicalSpace (Set X)) :
    TopologicalSpace.vietoris X ≤ τ := by
  letI : Finite X := hf
  letI : DiscreteTopology X := hd
  have hn : ∀ A : Set X, @IsOpen _ (TopologicalSpace.vietoris X) ({A} : Set (Set X)) := by
    intro A
    have hu := upper_open (isOpen_discrete A)
    have hl : @IsOpen _ (TopologicalSpace.vietoris X) (⋂ x : A, hit ({x.val} : Set X)) := by
      letI : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
      exact isOpen_iInter_of_finite (fun x => hit_open (isOpen_discrete {x.val}))
    have he : ({A} : Set (Set X)) = powerset A ∩ (⋂ x : A, hit ({x.val} : Set X)) := by
      ext B
      simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter]
      constructor
      · rintro rfl
        exact ⟨Subset.rfl, fun x => ⟨x.val, x.property, mem_singleton _⟩⟩
      · rintro ⟨hB, hA⟩
        apply Subset.antisymm hB
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hA ⟨x, hx⟩
        have hy' : y = x := mem_singleton_iff.mp hyx
        exact hy' ▸ hy
    rw [he]
    exact @IsOpen.inter _ (TopologicalSpace.vietoris X) _ _ hu hl
  have hdV : @DiscreteTopology _ (TopologicalSpace.vietoris X) :=
    (@discreteTopology_iff_isOpen_singleton _ (TopologicalSpace.vietoris X)).mpr hn
  rw [@DiscreteTopology.eq_bot _ (TopologicalSpace.vietoris X) hdV]
  exact bot_le

lemma all_graph_point_open {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    (hτ : @IsOpen Bool τ ({true} : Set Bool)) :
    @IsOpen _ (graphTopology X τ) ({(univ : Set X)} : Set (Set X)) := by
  have hp : productOpen τ ((univ : Set X) ×ˢ ({true} : Set Bool)) := by
    letI : TopologicalSpace Bool := τ
    exact isOpen_univ.prod hτ
  have he : graphOpen ((univ : Set X) ×ˢ ({true} : Set Bool)) =
      ({(univ : Set X)} : Set (Set X)) := by
    ext A
    simp [graphOpen, Set.eq_univ_iff_forall]
  exact he ▸ graph_isOpen hp

lemma vietoris_le_graph_iff {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    (hτ : @IsOpen Bool τ ({true} : Set Bool)) :
    TopologicalSpace.vietoris X ≤ graphTopology X τ ↔ Finite X ∧ DiscreteTopology X := by
  constructor
  · intro h
    exact discrete_finite_of_open_univ (open_of_le h (all_graph_point_open hτ))
  · rintro ⟨hf, hd⟩
    exact vietoris_le_of_finite_discrete hf hd _

lemma le_of_subsingleton {Y : Type*} [Subsingleton Y] (t s : TopologicalSpace Y) : t ≤ s := by
  apply TopologicalSpace.le_def.mpr
  intro G _
  by_cases h : G.Nonempty
  · obtain ⟨a, ha⟩ := h
    have he : G = univ := eq_univ_of_forall (fun b => (Subsingleton.elim a b) ▸ ha)
    exact he ▸ @isOpen_univ _ t
  · have he := not_nonempty_iff_eq_empty.mp h
    rw [he]
    exact @isOpen_empty _ t

lemma graph_finer_iff_empty {X : Type*} [TopologicalSpace X] {τ : TopologicalSpace Bool}
    (hτ : ∀ B : Set Bool, @IsOpen Bool τ B → false ∈ B → true ∈ B) :
    graphTopology X τ ≤ TopologicalSpace.vietoris X ↔ IsEmpty X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    have hg := open_of_le h (upper_open (X := X) isOpen_empty)
    rw [graph_eq] at hg
    have hp : (∅ : Set X) ∈ powerset (∅ : Set X) →
        (univ : Set X) ∈ powerset (∅ : Set X) := by
      apply generated_imp _ hg
      rintro G ⟨W, hW, rfl⟩ hA
      refine ⟨?_, by simp⟩
      intro y _
      exact hτ _ (product_section hW y) (hA.2 y (notMem_empty y))
    exact hp Subset.rfl (mem_univ x)
  · intro h
    letI : IsEmpty X := h
    exact le_of_subsingleton _ _

lemma graph_top_coarser {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.vietoris X ≤ graphTopology X ⊤ := by
  rw [graph_eq, le_generateFrom_iff_subset_isOpen]
  rintro G ⟨W, hW, rfl⟩
  change @IsOpen _ (TopologicalSpace.vietoris X) (graphOpen W)
  by_cases h : (graphOpen W).Nonempty
  · obtain ⟨A, hA⟩ := h
    have hall (x : X) (b : Bool) : (x, b) ∈ W := by
      have hB := (isOpen_top_iff _).mp (product_section hW x)
      rcases hB with he | he
      · exfalso
        by_cases hx : x ∈ A
        · have hb : true ∈ (fun b => (x, b)) ⁻¹' W := hA.1 x hx
          rw [he] at hb
          exact hb
        · have hb : false ∈ (fun b => (x, b)) ⁻¹' W := hA.2 x hx
          rw [he] at hb
          exact hb
      · show b ∈ (fun b => (x, b)) ⁻¹' W
        rw [he]
        exact mem_univ _
    have he : graphOpen W = univ :=
      eq_univ_of_forall (fun A => ⟨fun x _ => hall x true, fun x _ => hall x false⟩)
    rw [he]
    exact @isOpen_univ _ (TopologicalSpace.vietoris X)
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact @isOpen_empty _ (TopologicalSpace.vietoris X)

end OMA.Mo443076

open OMA.Mo443076

theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X t
  refine ⟨graph_bot_finer, vietoris_le_graph_iff ?_, graph_finer_iff_empty ?_,
    vietoris_le_graph_iff ?_, graph_finer_iff_empty ?_, graph_top_coarser⟩
  · letI : TopologicalSpace Bool := ⊥
    letI : DiscreteTopology Bool := ⟨rfl⟩
    exact isOpen_discrete _
  · exact fun _ h => h
  · change false ∈ ({true} : Set Bool) → true ∈ ({true} : Set Bool)
    exact fun _ => mem_singleton true
  · intro B h hf
    rcases (isOpen_top_iff B).mp h with rfl | rfl
    · exact False.elim hf
    · exact mem_univ _
