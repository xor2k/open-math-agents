import OMAStatements.S_mo_326711
import Mathlib

namespace OMA.P326711
open OMA.S_mo_326711

universe u v

theorem stab_eq {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) :
    MulAction.stabilizer G (tuplePoint H x) = commonStabilizer H x := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap]
  constructor
  · intro h i
    have := congrFun h i
    simp only [tuplePoint, Pi.smul_apply, MulAction.Quotient.smul_mk, smul_eq_mul] at this
    rw [QuotientGroup.eq] at this
    have h2 := (Subgroup.inv_mem_iff _).2 this
    simpa [MulAut.conj_symm_apply, mul_assoc] using h2
  · intro h
    funext i
    have := h i
    simp only [tuplePoint, Pi.smul_apply, MulAction.Quotient.smul_mk, smul_eq_mul]
    rw [QuotientGroup.eq]
    have h2 := (Subgroup.inv_mem_iff _).2 this
    simpa [MulAut.conj_symm_apply, mul_assoc] using h2


theorem part1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (ι : Type v) (H : ι → Subgroup G) (x : ι → G) :
      ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
        Continuous e ∧
        (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
        ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val := by
  have hS := stab_eq H x
  let e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)) :=
    (Subgroup.quotientEquivOfEq hS.symm).trans
      (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm
  have he : ∀ g : G, (e (QuotientGroup.mk g)).val = g • tuplePoint H x := by
    intro g
    simp [e, Subgroup.quotientEquivOfEq]
  refine ⟨e, ?_, ?_, ?_⟩
  · refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have hc : Continuous (fun g : G => (⟨g • tuplePoint H x, MulAction.mem_orbit _ _⟩ :
        ↥(MulAction.orbit G (tuplePoint H x)))) :=
      Continuous.subtype_mk
        (continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_mul_const (x i)))
        _
    have : (e ∘ QuotientGroup.mk) = (fun g : G => (⟨g • tuplePoint H x, MulAction.mem_orbit _ _⟩ :
        ↥(MulAction.orbit G (tuplePoint H x)))) := by
      funext g
      exact Subtype.ext (he g)
    rw [this]; exact hc
  · intro g i
    rw [he]
    rfl
  · intro g z
    induction z using QuotientGroup.induction_on with
    | H z =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, he, he, mul_smul]


theorem part2 (G : Type u) [Group G] (H K : Subgroup G) :
      (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
        ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  have key : ∀ (x : G) (a b : G), x • identityPair H K = (QuotientGroup.mk a, QuotientGroup.mk b) ↔
      x⁻¹ * a ∈ H ∧ x⁻¹ * b ∈ K := by
    intro x a b
    simp only [identityPair, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      Prod.mk.injEq, QuotientGroup.eq]
  constructor
  · intro h g
    obtain ⟨x, hx⟩ := h (QuotientGroup.mk 1, QuotientGroup.mk g)
    obtain ⟨h1, h2⟩ := (key x 1 g).1 hx
    refine ⟨x, ?_, x⁻¹ * g, h2, by simp⟩
    simpa using (Subgroup.inv_mem_iff _).2 h1
  · intro h y
    obtain ⟨y1, y2⟩ := y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y1
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y2
    obtain ⟨h1, hh, k, hk, hhk⟩ := h (a⁻¹ * b)
    refine ⟨a * h1, (key _ a b).2 ⟨?_, ?_⟩⟩
    · simpa [mul_assoc] using (Subgroup.inv_mem_iff _).2 hh
    · have : (a * h1)⁻¹ * b = k := by
        rw [mul_inv_rev, mul_assoc, ← hhk, inv_mul_cancel_left]
      rw [this]; exact hk

end OMA.P326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main :=
  ⟨fun G _ _ _ ι H x => OMA.P326711.part1 G ι H x, fun G _ H K => OMA.P326711.part2 G H K⟩
