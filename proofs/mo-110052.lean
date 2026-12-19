import OMAStatements.S_mo_110052
import Mathlib

open Set OMA.S_mo_110052

namespace OMA_Helpers

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma chart {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) {V : Set Y} (hv : SimpleOver f V) :
    ∃ e : (f ⁻¹' V) ≃ₜ V, ∀ x, (e x).val = f x.val := by
  have hb : Function.Bijective (V.restrictPreimage f) := by
    refine ⟨?_, hs.restrictPreimage _⟩
    intro x y he
    exact Subtype.ext (hv _ _ x.property (congrArg Subtype.val he))
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed
    hc.restrictPreimage (hf.restrictPreimage V), fun _ => rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_110052.main := by
  intro M Z _ _ _ small ball q qc qcl qs p U uo pu simple wild
  have fixed : ∀ h : Z ≃ₜ Z, h p ∈ U → h p = p := by
    intro h hu
    by_contra hn
    apply wild
    intro O ho ko
    let V := U ∩ (q '' Oᶜ)ᶜ
    have vo : IsOpen V := uo.inter (qcl _ ho.isClosed_compl).isOpen_compl
    have pv : p ∈ V := by
      refine ⟨pu, ?_⟩
      rintro ⟨a, ha, ea⟩
      exact ha (ko ea)
    obtain ⟨x, hx⟩ := qs (h p)
    let A := q ⁻¹' ((U \ {p}) ∩ (h.symm ⁻¹' V))
    have ao : IsOpen A :=
      ((uo.sdiff isClosed_singleton).inter (vo.preimage h.symm.continuous)).preimage qc
    have xa : x ∈ A := by
      change q x ∈ (U \ {p}) ∩ (h.symm ⁻¹' V)
      rw [hx]
      exact ⟨⟨hu, hn⟩, by simpa using pv⟩
    obtain ⟨W, D, ⟨wc, dop, side, e, he⟩, xi, xd, wa, da⟩ := small x A ao xa
    let f := h ∘ q
    have fc : Continuous f := h.continuous.comp qc
    have op : ∀ B : Set M, IsOpen B → B ⊆ A → IsOpen (q '' B) := by
      intro B bo ba
      have eq : q '' B = (q '' Bᶜ)ᶜ := by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, eb⟩
          exact hb ((simple a b (ba ha).1 eb.symm) ▸ ha)
        · intro hz
          obtain ⟨b, rfl⟩ := qs z
          exact ⟨b, Classical.byContradiction fun hb => hz ⟨b, hb, rfl⟩, rfl⟩
      rw [eq]
      exact (qcl _ bo.isClosed_compl).isOpen_compl
    have inside : f ⁻¹' (q '' interior W) ⊆ interior (f ⁻¹' (q '' W)) :=
      interior_maximal (preimage_mono (image_mono interior_subset))
        ((op _ isOpen_interior (interior_subset.trans wa)).preimage fc)
    refine ⟨f ⁻¹' (q '' W), ?_, ?_, ball _ (f ⁻¹' (q '' D)) ?_⟩
    · intro a ha
      apply inside
      exact ⟨x, xi, hx.trans (congrArg h (show q a = p from ha)).symm⟩
    · rintro a ⟨b, hb, eb⟩
      have hv : h.symm (q b) ∈ V := (wa hb).2
      rw [eb, show f a = h (q a) from rfl, h.symm_apply_apply] at hv
      exact Classical.byContradiction fun ha => hv.2 ⟨a, ha, rfl⟩
    refine ⟨(qcl _ wc).preimage fc, (op _ dop da).preimage fc, ?_, ?_⟩
    · rintro a ⟨b, hb, eb⟩
      exact (side b hb).imp (fun hd => ⟨b, hd, eb⟩) (fun hi => inside ⟨b, hi, eb⟩)
    have sd : SimpleOver q (q '' D) := by
      rintro a b ⟨z, hz, ez⟩ ab
      exact simple a b (ez ▸ (da hz).1) ab
    have sf : SimpleOver f (q '' D) := by
      rintro a b ⟨z, hz, ez⟩ ab
      apply simple a b ⟨?_, ?_⟩ (h.injective ab)
      · have hv : h.symm (q z) ∈ V := (da hz).2
        rw [ez, show f a = h (q a) from rfl, h.symm_apply_apply] at hv
        exact hv.1
      · intro hap
        apply xd
        have eq : q z = q x := ez.trans ((congrArg h (show q a = p from hap)).trans hx.symm)
        exact (simple z x (da hz).1 eq) ▸ hz
    obtain ⟨g, hg⟩ := OMA_Helpers.chart fc (h.isClosedMap.comp qcl)
      (h.surjective.comp qs) sf
    obtain ⟨k, hk⟩ := OMA_Helpers.chart qc qcl qs sd
    have eqD : q ⁻¹' (q '' D) = D := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro a ⟨b, hb, eb⟩
      exact (simple b a (da hb).1 eb) ▸ hb
    let l := (g.trans k.symm).trans (Homeomorph.setCongr eqD)
    refine ⟨l.trans e, fun a => ?_⟩
    have el : q (l a).val = f a.val := by
      change q (k.symm (g a)).val = _
      rw [← hk, k.apply_symm_apply, hg]
    change f a.val ∈ q '' W ↔ ‖(e (l a)).val‖ ≤ 1
    rw [← he]
    constructor
    · rintro ⟨b, hb, eb⟩
      exact (simple b _ (wa hb).1 (eb.trans el.symm)) ▸ hb
    · exact fun hb => ⟨_, hb, el⟩
  refine ⟨fixed, ?_⟩
  intro I _ _ h hc i hi j
  let t := fun a => h a p
  have eq : t ⁻¹' {p} = t ⁻¹' U :=
    Set.ext fun a => ⟨fun ha => show t a ∈ U from (show t a = p from ha).symm ▸ pu, fixed (h a)⟩
  have cl : IsClopen (t ⁻¹' {p}) :=
    ⟨isClosed_singleton.preimage hc, eq.symm ▸ uo.preimage hc⟩
  exact (show j ∈ t ⁻¹' {p} by rw [cl.eq_univ ⟨i, hi⟩]; trivial)
