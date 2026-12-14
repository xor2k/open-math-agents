import OMAStatements.S_mo_459436

open OMA.S_mo_459436 LinearMap

namespace FiberCriteria

variable {R V1 V0 W1 W0 : Type*} [Ring R]
  [AddCommGroup V1] [Module R V1] [AddCommGroup V0] [Module R V0]
  [AddCommGroup W1] [Module R W1] [AddCommGroup W0] [Module R W0]
  (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
  (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
  (hc : f0.comp dX = dY.comp f1)

lemma first :
    ker (fiberMap1 dX f1) = ⊥ ↔ Function.Injective (hNeg1Map dX dY f1 f0 hc) := by
  rw [← ker_eq_bot, ker_eq_bot', ker_eq_bot']
  constructor
  · intro h v hv
    exact Subtype.ext (h v.val (Prod.ext v.property (congrArg Subtype.val hv)))
  · intro h v hv
    exact congrArg Subtype.val
      (h ⟨v, congrArg Prod.fst hv⟩ (Subtype.ext (congrArg Prod.snd hv)))

lemma middle :
    ker (fiberMap0 dY f0) = range (fiberMap1 dX f1) ↔
      Function.Surjective (hNeg1Map dX dY f1 f0 hc) ∧
      Function.Injective (hZeroMap dX dY f1 f0 hc) := by
  constructor
  · intro h
    have lift (u : V0) (w : W1) (e : f0 u = dY w) :
        ∃ v, fiberMap1 dX f1 v = (u, w) := by
      change (u, w) ∈ range (fiberMap1 dX f1)
      rw [← h]
      exact sub_eq_zero.mpr e
    constructor
    · intro w
      obtain ⟨v, hv⟩ := lift 0 w.val (f0.map_zero.trans (mem_ker.mp w.property).symm)
      exact ⟨⟨v, congrArg Prod.fst hv⟩, Subtype.ext (congrArg Prod.snd hv)⟩
    · rw [← ker_eq_bot, ker_eq_bot']
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ u =>
        change (Submodule.Quotient.mk (f0 u) : W0 ⧸ range dY) = 0 →
          (Submodule.Quotient.mk u : V0 ⧸ range dX) = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
        rintro ⟨w, hw⟩
        obtain ⟨v, hv⟩ := lift u w hw.symm
        exact ⟨v, congrArg Prod.fst hv⟩
  · rintro ⟨hs, hi⟩
    apply le_antisymm
    · rintro ⟨u, w⟩ he
      change f0 u - dY w = 0 at he
      have hu : u ∈ range dX := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        apply hi
        rw [map_zero]
        exact (Submodule.Quotient.mk_eq_zero (range dY)).mpr
          (show f0 u ∈ range dY from ⟨w, (sub_eq_zero.mp he).symm⟩)
      obtain ⟨v, rfl⟩ := hu
      have hw : w - f1 v ∈ ker dY := by
        rw [mem_ker, map_sub, ← comp_apply, ← hc, comp_apply]
        exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
      obtain ⟨z, hz⟩ := hs ⟨_, hw⟩
      have ez : f1 z.val = w - f1 v := congrArg Subtype.val hz
      refine ⟨z.val + v, Prod.ext ?_ ?_⟩
      · change dX (z.val + v) = dX v
        rw [map_add, mem_ker.mp z.property, zero_add]
      · change f1 (z.val + v) = w
        rw [map_add, ez, sub_add_cancel]
    · rintro _ ⟨v, rfl⟩
      exact sub_eq_zero.mpr (LinearMap.congr_fun hc v)

lemma last :
    range (fiberMap0 dY f0) = ⊤ ↔ Function.Surjective (hZeroMap dX dY f1 f0 hc) := by
  rw [range_eq_top]
  constructor
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨⟨u, w⟩, he⟩ := h y
      change f0 u - dY w = y at he
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      change (Submodule.Quotient.mk (f0 u) : W0 ⧸ range dY) = Submodule.Quotient.mk y
      exact (Submodule.Quotient.eq _).mpr ⟨w, by rw [← he, sub_sub_cancel]⟩
  · intro h y
    obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk y)
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      change (Submodule.Quotient.mk (f0 u) : W0 ⧸ range dY) = Submodule.Quotient.mk y at hq
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp hq
      exact ⟨(u, w), by change f0 u - dY w = y; rw [hw, sub_sub_cancel]⟩

end FiberCriteria

open FiberCriteria

theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hc
    have h₁ := first dX dY f1 f0 hc
    have h₂ := middle dX dY f1 f0 hc
    refine ⟨?_, h₁, h₂, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      exact sub_eq_zero.mpr (LinearMap.congr_fun hc v)
    · rw [h₁, h₂, Function.Bijective, and_assoc]
    · rw [h₁, h₂, last dX dY f1 f0 hc, Function.Bijective, Function.Bijective,
        and_assoc, and_assoc]
  · intro R _ _ dX dY f1 f0 hc
    have hn : ¬ Function.Surjective (hNeg1Map dX dY f1 f0 hc) := by
      intro hs
      obtain ⟨v, hv⟩ := hs ⟨1, rfl⟩
      exact zero_ne_one (congrArg Subtype.val hv : (0 : R) = 1)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      hn, fun h => hn (((middle dX dY f1 f0 hc).mp h).1)⟩
  · intro R _ _ dX dY f1 f0 hc
    have hn : ¬ Function.Injective (hNeg1Map dX dY f1 f0 hc) := by
      intro hi
      have he := hi (a₁ := ⟨0, rfl⟩) (a₂ := ⟨1, rfl⟩) rfl
      exact zero_ne_one (congrArg Subtype.val he : (0 : R) = 1)
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _,
      hn, fun h => hn ((first dX dY f1 f0 hc).mp h)⟩
  · intro R _ _ dX dY f1 f0 hc
    have hn : ¬ Function.Injective (hZeroMap dX dY f1 f0 hc) := by
      intro hi
      have he : (Submodule.Quotient.mk (1 : R) : R ⧸ range dX) = 0 := by
        apply hi
        rw [map_zero]
        exact (Submodule.Quotient.mk_eq_zero (range dY)).mpr
          (show f0 1 ∈ range dY from ⟨0, rfl⟩)
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
      exact zero_ne_one (show (0 : R) = 1 from hv)
    exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
      hn, fun h => hn (((middle dX dY f1 f0 hc).mp h).2)⟩
