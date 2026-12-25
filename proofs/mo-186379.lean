import OMAStatements.S_mo_186379
import Mathlib

open CategoryTheory AlgebraicGeometry OMA.S_mo_186379

universe u'

namespace Aux186379

variable {P : Scheme.{u'}} {G : Type} [Group G] (ρ : G →* Aut P)

theorem hom_mul (g h : G) : (ρ (g * h)).hom = (ρ h).hom ≫ (ρ g).hom := by
  rw [map_mul]
  rfl

theorem hom_one : (ρ 1).hom = 𝟙 P := by
  rw [map_one]
  rfl

theorem act_mul (g h : G) (x : P) : (ρ (g * h)).hom x = (ρ g).hom ((ρ h).hom x) := by
  rw [hom_mul, Scheme.Hom.comp_apply]

theorem act_one (x : P) : (ρ 1).hom x = x := by
  rw [hom_one]
  rfl

theorem act_inv (g : G) (x : P) : (ρ g⁻¹).hom ((ρ g).hom x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem fixes_act {g : G} {x : P} (h : FixesPointOver ρ g x) : (ρ g).hom x = x := by
  obtain ⟨T, t, ⟨y, rfl⟩, ht⟩ := h
  rw [← Scheme.Hom.comp_apply, ht]

theorem fixes_conj {k g : G} {x : P} (h : FixesPointOver ρ g ((ρ k).hom x)) : FixesPointOver ρ (k⁻¹ * g * k) x := by
  obtain ⟨T, t, ⟨y, hy⟩, ht⟩ := h
  refine ⟨T, t ≫ (ρ k⁻¹).hom, ⟨y, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, hy, act_inv]
  · rw [Category.assoc, ← hom_mul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, hom_mul, ← Category.assoc, ht]

theorem fix_closed [P.IsSeparated] (g : G) : IsClosed {x | FixesPointOver ρ g x} := by
  have h : {x | FixesPointOver ρ g x} = Set.range (Limits.equalizer.ι (ρ g).hom (𝟙 P)) := by
    ext x
    constructor
    · rintro ⟨T, t, ⟨y, rfl⟩, ht⟩
      refine ⟨Limits.equalizer.lift t (by rw [ht, Category.comp_id]) y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Limits.equalizer.lift_ι]
    · intro hx
      exact ⟨_, Limits.equalizer.ι (ρ g).hom (𝟙 P), hx, by rw [Limits.equalizer.condition, Category.comp_id]⟩
  rw [h]
  exact (Limits.equalizer.ι (ρ g).hom (𝟙 P)).isClosedEmbedding.isClosed_range

theorem bad_closed [P.IsSeparated] [Finite G] (K : Subgroup G) :
    IsClosed (⋃ k ∈ {k : G | k ∈ K ∧ k ≠ 1}, {x | FixesPointOver ρ k x}) :=
  Set.Finite.isClosed_biUnion (Set.toFinite _) fun k _ => fix_closed ρ k

/-- the locus where K acts freely -/
def freeLocus [P.IsSeparated] [Finite G] (K : Subgroup G) : P.Opens :=
  ⟨(⋃ k ∈ {k : G | k ∈ K ∧ k ≠ 1}, {x | FixesPointOver ρ k x})ᶜ, (bad_closed ρ K).isOpen_compl⟩

theorem mem_freeLocus [P.IsSeparated] [Finite G] (K : Subgroup G) (x : P) :
    x ∈ freeLocus ρ K ↔ ∀ k ∈ K, k ≠ 1 → ¬ FixesPointOver ρ k x := by
  change x ∈ (⋃ k ∈ {k : G | k ∈ K ∧ k ≠ 1}, {x | FixesPointOver ρ k x})ᶜ ↔ _
  rw [Set.mem_compl_iff, Set.mem_iUnion₂]
  constructor
  · intro h k h1 h2 h3
    exact h ⟨k, ⟨h1, h2⟩, h3⟩
  · rintro h ⟨k, ⟨h1, h2⟩, h3⟩
    exact h k h1 h2 h3

theorem free_act [P.IsSeparated] [Finite G] (K : Subgroup G) {k : G} (hk : k ∈ K) {x : P} (hx : x ∈ freeLocus ρ K) :
    (ρ k).hom x ∈ freeLocus ρ K := by
  rw [mem_freeLocus] at hx ⊢
  intro g hg hg1 hf
  refine hx (k⁻¹ * g * k) (K.mul_mem (K.mul_mem (K.inv_mem hk) hg) hk) ?_ (fixes_conj ρ hf)
  intro h
  apply hg1
  have : g = k * (k⁻¹ * g * k) * k⁻¹ := by group
  rw [this, h, mul_one, mul_inv_cancel]

theorem free_stable [P.IsSeparated] [Finite G] (K : Subgroup G) : Stable ρ K (freeLocus ρ K) := by
  intro k hk
  ext x
  constructor
  · intro hx
    have := free_act ρ K (K.inv_mem hk) (x := (ρ k).hom x) hx
    rwa [act_inv] at this
  · exact fun hx => free_act ρ K hk hx

theorem mem_inf [Finite G] {U : G → P.Opens} (y : P) : y ∈ (⨅ g, U g) ↔ ∀ g, y ∈ U g := by
  change y ∈ ((⨅ g, U g : P.Opens) : Set P) ↔ _
  rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

/-- an orbit in an affine open set has a stable affine neighbourhood -/
theorem good_of_orbit [P.IsSeparated] [Finite G] {x : P} {U : P.Opens} (hU : IsAffineOpen U) (h : ∀ g, (ρ g).hom x ∈ U) :
    GoodAt ρ x := by
  refine ⟨⨅ g : G, (ρ g).hom ⁻¹ᵁ U, ?_, IsAffineOpen.iInf fun g => ?_, ?_⟩
  · rw [mem_inf]
    exact h
  · haveI : IsIso (ρ g).hom := (ρ g).isIso_hom
    exact hU.preimage_of_isIso (ρ g).hom
  · intro k _
    ext y
    change (ρ k).hom y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U) ↔ y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U)
    rw [mem_inf, mem_inf]
    constructor
    · intro hy g
      have := hy (g * k⁻¹)
      change (ρ (g * k⁻¹)).hom ((ρ k).hom y) ∈ U at this
      rwa [← act_mul, inv_mul_cancel_right] at this
    · intro hy g
      change (ρ g).hom ((ρ k).hom y) ∈ U
      rw [← act_mul]
      exact hy (g * k)

theorem local_good [P.IsSeparated] [Finite G] (H : AtlasesAreSchemes ρ) (x : P) (hx : StabilizerComplemented ρ x) :
    GoodAt ρ x := by
  obtain ⟨S, K, hS, hSK⟩ := hx
  let V := freeLocus ρ K
  -- every point of the orbit is of the form k x with k in K
  have horb : ∀ g : G, ∃ k ∈ K, (ρ g).hom x = (ρ k).hom x := by
    intro g
    obtain ⟨⟨s, k⟩, hsk⟩ := hSK.2 g⁻¹
    have hsk' : (s : G) * k = g⁻¹ := hsk
    refine ⟨(k : G)⁻¹, K.inv_mem k.2, ?_⟩
    have h1 : g = (k : G)⁻¹ * (s : G)⁻¹ := by rw [← mul_inv_rev, hsk', inv_inv]
    rw [h1, act_mul, (hS _).1 (S.inv_mem s.2)]
  have hdis : ∀ k ∈ K, k ∈ S → k = 1 := by
    intro k hk hs
    have := hSK.disjoint
    exact (Subgroup.disjoint_def.1 this) hs hk
  have hxV : x ∈ V := by
    rw [mem_freeLocus]
    intro k hk hk1 hf
    exact hk1 (hdis k hk ((hS k).2 (fixes_act ρ hf)))
  have hV : Stable ρ K V := free_stable ρ K
  obtain ⟨Y, π, hπ, hinv⟩ := H K V hV (fun k hk hk1 y hy => (mem_freeLocus ρ K y).1 hy k hk hk1)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := π ⟨x, hxV⟩) (U := ⊤) trivial
  have hU : IsAffineOpen (V.ι ''ᵁ (π ⁻¹ᵁ W)) := (hW.preimage π).image_of_isOpenImmersion V.ι
  apply good_of_orbit ρ hU
  intro g
  obtain ⟨k, hk, hgk⟩ := horb g
  rw [hgk]
  have hr : Set.range (V.ι ≫ (ρ k).hom) ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    exact free_act ρ K hk y.2
  let t : (V : Scheme.{u'}) ⟶ V := IsOpenImmersion.lift V.ι (V.ι ≫ (ρ k).hom) hr
  have ht : t ≫ V.ι = V.ι ≫ (ρ k).hom := IsOpenImmersion.lift_fac _ _ _
  have h1 := hinv k hk V (𝟙 _) t (by rw [Category.id_comp, ht])
  have key : ∀ y : (V : Scheme.{u'}), π (t y) = π y ∧ V.ι (t y) = (ρ k).hom (V.ι y) := by
    intro y
    constructor
    · rw [← Scheme.Hom.comp_apply, ← h1, Category.id_comp]
    · rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]
  have h2 : π (t ⟨x, hxV⟩) = π ⟨x, hxV⟩ := (key ⟨x, hxV⟩).1
  refine ⟨t ⟨x, hxV⟩, ?_, ?_⟩
  · change π (t ⟨x, hxV⟩) ∈ W
    rw [h2]
    exact hxW
  · exact (key ⟨x, hxV⟩).2

theorem global_good [P.IsSeparated] [CompactSpace P] [Finite G] (H : AtlasesAreSchemes ρ)
    (h : ∀ x : P, IsClosed {x} → StabilizerComplemented ρ x) : CoarseIsScheme ρ := by
  by_contra hcon
  unfold CoarseIsScheme at hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := hcon
  have hcl : IsClosed {x : P | ¬ GoodAt ρ x} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hzU, hU, hs⟩ := not_not.1 hz
    exact ⟨U, fun w hw => not_not.2 ⟨U, hw, hU, hs⟩, U.2, hzU⟩
  obtain ⟨z, hz, hzc⟩ := hcl.exists_closed_singleton ⟨y, hy⟩
  exact hz (local_good ρ H z (h z hzc))

def stab (x : P) : Subgroup G where
  carrier := {g | (ρ g).hom x = x}
  mul_mem' := by
    intro a b ha hb
    change (ρ (a * b)).hom x = x
    rw [act_mul, hb, ha]
  one_mem' := act_one ρ x
  inv_mem' := by
    intro a ha
    have h : (ρ a).hom x = x := ha
    change (ρ a⁻¹).hom x = x
    conv_lhs => rw [← h]
    exact act_inv ρ a x

end Aux186379

open Aux186379 in
theorem OMA.solution : type_of% @OMA.S_mo_186379.main := by
  intro P _ _
  refine ⟨fun G _ _ ρ H => ⟨local_good ρ H, global_good ρ H⟩, fun G _ _ _ ρ H => global_good ρ H fun x _ => ?_⟩
  obtain ⟨K, hK⟩ := exists_isCompl (stab ρ x)
  refine ⟨stab ρ x, K, fun g => Iff.rfl, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hK.disjoint ?_⟩
  rw [← Subgroup.mul_normal, hK.sup_eq_top, Subgroup.coe_top]
