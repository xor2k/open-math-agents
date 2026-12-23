import OMAStatements.S_mo_482882
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace OMA_482882_Helpers

open OMA.S_mo_482882

variable {G : Type} [Group G]

lemma center_top : centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := by
  ext x
  rw [centerSubgroup, Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ y
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, trivial⟩)
  · intro hx
    exact ⟨⟨x, trivial⟩, Subgroup.mem_center_iff.mpr fun y => Subtype.ext (hx y.val), rfl⟩

lemma perfect_image {B : Type} [Group B] (f : G →* B) (hf : Function.Surjective f)
    (hp : commutator G = ⊤) : commutator B = ⊤ := by
  have h := congrArg (Subgroup.map f) hp
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf] at h
  exact h

lemma simple_quotient_iff {B : Type} [Group B] (f : G →* B) (hf : Function.Surjective f)
    (hk : f.ker = Subgroup.center G) :
    IsSimpleGroup (G ⧸ Subgroup.center G) ↔ IsSimpleGroup B :=
  ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)).isSimpleGroup_congr

lemma center_kernel (H Z : Subgroup G) [Z.Normal] (hz : centerSubgroup H = Z) :
    ((QuotientGroup.mk' Z).comp H.subtype).ker = Subgroup.center H := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hz, centerSubgroup,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective]

lemma part1 : IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  let e := Subgroup.topEquiv (G := G)
  have hp : commutator (⊤ : Subgroup G) = ⊤ ↔ commutator G = ⊤ :=
    ⟨perfect_image e.toMonoidHom e.surjective,
      perfect_image e.symm.toMonoidHom e.symm.surjective⟩
  let f := (QuotientGroup.mk' (Subgroup.center G)).comp (⊤ : Subgroup G).subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    exact ⟨⟨x, trivial⟩, rfl⟩
  have hs := simple_quotient_iff f hf (center_kernel ⊤ (Subgroup.center G) center_top)
  rw [IsNearlySimple, IsQuasisimple, hp, hs, center_top, Subgroup.coe_top,
    Subgroup.centralizer_univ]
  exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨inferInstance, h.1, rfl, h.2⟩⟩

lemma part2 (H : Subgroup G) (hz : Subgroup.center H = ⊥) :
    IsNearlySimple H ↔ H.Normal ∧ IsSimpleGroup H ∧ commutator H = ⊤ ∧
      Subgroup.centralizer (H : Set G) = ⊥ := by
  let e : (H ⧸ Subgroup.center H) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hz).trans QuotientGroup.quotientBot
  rw [IsNearlySimple, e.isSimpleGroup_congr, centerSubgroup, hz, Subgroup.map_bot]
  exact ⟨fun h => ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩⟩

lemma centralizer_image (H Z : Subgroup G) [Z.Normal]
    (hp : commutator H = ⊤) (hc : Subgroup.centralizer (H : Set G) = Z) :
    Subgroup.centralizer (H.map (QuotientGroup.mk' Z) : Set (G ⧸ Z)) = ⊥ := by
  let π := QuotientGroup.mk' Z
  let C := Subgroup.centralizer (H.map π : Set (G ⧸ Z))
  let K := C.comap π
  have hKH : ⁅K, H⁆ ≤ π.ker := by
    rw [← MonoidHom.comap_bot, ← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator,
      le_bot_iff, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact Subgroup.map_le_iff_le_comap.mpr (le_refl K)
  have h₁ : ⁅⁅K, H⁆, H⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer, hc]
    exact hKH.trans_eq (QuotientGroup.ker_mk' Z)
  have h₂ : ⁅⁅H, K⁆, H⁆ = ⊥ := by
    rw [Subgroup.commutator_comm H K]
    exact h₁
  have hHH : ⁅H, H⁆ = H := by
    rw [← Subgroup.map_subtype_commutator, hp, ← MonoidHom.range_eq_map, H.range_subtype]
  have h₃ : ⁅⁅H, H⁆, K⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate h₂ h₁
  rw [hHH, Subgroup.commutator_comm H K, Subgroup.commutator_eq_bot_iff_le_centralizer,
    hc] at h₃
  apply eq_bot_iff.mpr
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (h₃ (show x ∈ K from hq)))

lemma quotient_almost (H Z : Subgroup G) [Z.Normal]
    (h : IsNearlySimple H) (hz : centerSubgroup H = Z) :
    IsAlmostSimpleGroup (G ⧸ Z) := by
  let π := QuotientGroup.mk' Z
  let S := H.map π
  let f : H →* S := (π.comp H.subtype).codRestrict S (fun x => ⟨x.val, x.property, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : f.ker = Subgroup.center H := by
    refine Eq.trans ?_ (center_kernel H Z hz)
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact Subtype.ext_iff
  exact ⟨S, Subgroup.Normal.map h.1 π (QuotientGroup.mk'_surjective Z),
    (simple_quotient_iff f hf hk).mp h.2.2.2, perfect_image f hf h.2.1,
    centralizer_image H Z h.2.1 (h.2.2.1.trans hz)⟩

lemma part3 (H : Subgroup G) (h : IsNearlySimple H) :
    (centerSubgroup H).Normal ∧ Subgroup.center G ≤ centerSubgroup H ∧
      ∀ [hN : (centerSubgroup H).Normal], IsAlmostSimpleGroup (G ⧸ centerSubgroup H) := by
  have hn : H.Normal := h.1
  refine ⟨?_, (Subgroup.center_le_centralizer _).trans_eq h.2.2.1, ?_⟩
  · unfold centerSubgroup
    infer_instance
  · intro hN
    exact quotient_almost H _ h rfl

lemma part4 (h : IsQuasisimple G) :
    ¬ (∀ x y : G, x * y = y * x) ∧ IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  refine ⟨?_, quotient_almost ⊤ _ (part1.mpr h) center_top⟩
  intro hc
  have hs : IsSimpleGroup (G ⧸ Subgroup.center G) := h.2
  obtain ⟨a, ha⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a
  exact ha ((QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_center_iff.mpr fun y => hc y x))

end OMA_482882_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_482882.main :=
  ⟨fun G _ => OMA_482882_Helpers.part1,
   fun G _ => OMA_482882_Helpers.part2,
   fun G _ => OMA_482882_Helpers.part3,
   fun G _ => OMA_482882_Helpers.part4⟩
