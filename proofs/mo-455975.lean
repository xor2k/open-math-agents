import OMAStatements.S_mo_455975
import Mathlib

/-! Example: the ordinals of countable cofinality below the successor of the continuum, with
the order topology. Points are G_delta via a countable cofinal set; an uncountable closed
discrete D fails at the least sigma with infinitely many points of D below it. -/

namespace OMA.P_mo_455975

open Set Cardinal Topology

/-- the ordinals below the successor of the continuum, as a type in Type -/
noncomputable abbrev W : Type := (Order.succ Cardinal.continuum.{0}).ord.ToType

noncomputable instance : TopologicalSpace W := Preorder.topology W
instance : OrderTopology W := ⟨rfl⟩
instance : NoMaxOrder W := Cardinal.noMaxOrder (le_trans aleph0_le_continuum (Order.le_succ _))

/-- x has countable cofinality (successors and the bottom included) -/
def good (x : W) : Prop := ∃ S : Set W, S.Countable ∧ S ⊆ Iio x ∧ ∀ y < x, ∃ s ∈ S, y ≤ s

/-- the space: points of countable cofinality, with the subspace topology -/
abbrev X : Type := {x : W // good x}

lemma good_succ (x : W) : good (Order.succ x) :=
  ⟨{x}, countable_singleton x, by simp,
    fun y hy => ⟨x, rfl, Order.le_of_lt_succ hy⟩⟩

lemma card_X : continuum < #X := by
  have h1 : #W = Order.succ continuum := mk_ord_toType _
  have h2 : #W ≤ #X := mk_le_of_injective (f := fun x => (⟨Order.succ x, good_succ x⟩ : X))
    (fun a b h => Order.succ_injective (congrArg Subtype.val h))
  calc continuum < Order.succ continuum := Order.lt_succ _
    _ = #W := h1.symm
    _ ≤ #X := h2

lemma isGδ_W (x : W) (hx : good x) : IsGδ ({x} : Set W) := by
  obtain ⟨S, hS, hSx, hcof⟩ := hx
  have : ({x} : Set W) = Iio (Order.succ x) ∩ ⋂ s ∈ S, Ioi s := by
    ext z
    simp only [mem_singleton_iff, mem_inter_iff, mem_iInter, mem_Iio, mem_Ioi, Order.lt_succ_iff]
    constructor
    · rintro rfl; exact ⟨le_rfl, fun s hs => hSx hs⟩
    · rintro ⟨h1, h2⟩
      rcases h1.lt_or_eq with h | h
      · obtain ⟨s, hs, hle⟩ := hcof z h
        exact absurd (h2 s hs) (not_lt.2 hle)
      · exact h
  rw [this]
  exact isOpen_Iio.isGδ.inter (IsGδ.biInter_of_isOpen hS fun s _ => isOpen_Ioi)

lemma pointsGδ : OMA.S_mo_455975.PointsGδ X := by
  intro x
  have : ({x} : Set X) = Subtype.val ⁻¹' {x.val} := by
    ext y; simp [Subtype.ext_iff]
  rw [this]
  exact (isGδ_W x.1 x.2).preimage continuous_subtype_val

lemma ncard_lt (E : Set W) (a b : W) (ha : a ∈ E) (hab : a < b) (hfin : (Iio b ∩ E).Finite) :
    (Iio a ∩ E).ncard < (Iio b ∩ E).ncard := by
  refine Set.ncard_lt_ncard ?_ hfin
  refine LE.le.ssubset_of_not_superset
    (inter_subset_inter_left _ (Iio_subset_Iio hab.le)) fun h => ?_
  exact lt_irrefl a (h ⟨hab, ha⟩).1

lemma countable_of (E T : Set W) (hTE : T ⊆ E) (hfin : ∀ d ∈ T, (Iio d ∩ E).Finite) :
    T.Countable := by
  have hinj : Function.Injective (fun d : T => (Iio d.1 ∩ E).ncard) := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have := ncard_lt E a.1 b.1 (hTE a.2) h (hfin b.1 b.2)
      simp only at hab; omega
    · have := ncard_lt E b.1 a.1 (hTE b.2) h (hfin a.1 a.2)
      simp only at hab; omega
  exact Set.countable_coe_iff.1 hinj.countable

lemma ext_key (E : Set W) (hE : ¬ E.Countable) :
    ∃ σ : W, good σ ∧ (∃ l, l < σ) ∧ ∀ y < σ, ∃ e ∈ E, y < e ∧ e < σ := by
  have hex : ∃ w, (Iio w ∩ E).Infinite := by
    by_contra h
    push Not at h
    exact hE (countable_of E E subset_rfl fun d _ => h d)
  obtain ⟨σ, hσ, hmin⟩ := WellFounded.has_min wellFounded_lt _ hex
  have hσ' : (Iio σ ∩ E).Infinite := hσ
  have hfin : ∀ y < σ, (Iio y ∩ E).Finite := fun y hy =>
    Set.not_infinite.1 fun h => hmin y h hy
  have hacc : ∀ y < σ, ∃ e ∈ E, y < e ∧ e < σ := by
    intro y hy
    have hf2 : (Iic y ∩ E).Finite := by
      refine ((hfin y hy).insert y).subset fun z hz => ?_
      rcases (show z ≤ y from hz.1).lt_or_eq with h | h
      · exact Or.inr ⟨h, hz.2⟩
      · exact Or.inl h
    obtain ⟨e, ⟨he1, he2⟩, he3⟩ := (hσ'.sdiff hf2).nonempty
    refine ⟨e, he2, ?_, he1⟩
    by_contra hle
    exact he3 ⟨not_lt.1 hle, he2⟩
  obtain ⟨l, hl⟩ := hσ'.nonempty
  refine ⟨σ, ⟨Iio σ ∩ E, countable_of E _ inter_subset_right fun d hd => hfin d hd.1,
    inter_subset_left, fun y hy => ?_⟩, ⟨l, hl.1⟩, hacc⟩
  obtain ⟨e, he, h1, h2⟩ := hacc y hy
  exact ⟨e, ⟨h2, he⟩, h1.le⟩

lemma countableExtent : OMA.S_mo_455975.CountableExtent X := by
  intro D hD hdisc
  by_contra hDc
  have hE : ¬ (Subtype.val '' D : Set W).Countable := fun h =>
    hDc (by
      have h' := h.preimage (Subtype.val_injective (p := good))
      rwa [Set.preimage_image_eq _ (Subtype.val_injective (p := good))] at h')
  obtain ⟨σ, hgood, ⟨l, hl⟩, hacc⟩ := ext_key _ hE
  set σX : X := ⟨σ, hgood⟩
  have key : ∀ U : Set X, IsOpen U → σX ∈ U → ∃ d ∈ D, d ≠ σX ∧ d ∈ U := by
    intro U hU hσU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨l', hl', hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hl).1 (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hσU))
    obtain ⟨e, ⟨d, hdD, rfl⟩, h1, h2⟩ := hacc l' hl'
    refine ⟨d, hdD, fun h => lt_irrefl σ (by rw [h] at h2; exact h2), hsub ⟨h1, h2.le⟩⟩
  have hcl : σX ∈ closure D := by
    rw [mem_closure_iff]
    intro o ho hσo
    obtain ⟨d, hdD, -, hdo⟩ := key o ho hσo
    exact ⟨d, hdo, hdD⟩
  rw [hD.closure_eq] at hcl
  have hopen : IsOpen ({⟨σX, hcl⟩} : Set D) := isOpen_discrete _
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
  have hσU : σX ∈ U := by
    have : (⟨σX, hcl⟩ : D) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; rfl
    exact this
  obtain ⟨d, hdD, hne, hdU⟩ := key U hU hσU
  have : (⟨d, hdD⟩ : D) ∈ Subtype.val ⁻¹' U := hdU
  rw [hUeq] at this
  exact hne (congrArg Subtype.val this)

theorem final :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ OMA.S_mo_455975.CountableExtent X ∧ OMA.S_mo_455975.PointsGδ X ∧
        Cardinal.continuum < Cardinal.mk X :=
  ⟨X, inferInstance, inferInstance, countableExtent, pointsGδ, card_X⟩

end OMA.P_mo_455975

theorem OMA.solution : type_of% @OMA.S_mo_455975.main := OMA.P_mo_455975.final
