import OMAStatements.S_mo_248906
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.S_mo_248906

private theorem cm_criterion {G : Type} [Group G] (c : G) (hc : c * c = 1)
    (H : Subgroup' G) :
    IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
  constructor
  · rintro ⟨K, _, hreal, himag, hcoset⟩
    refine ⟨?_, fun g => (hcoset _ (hreal g)).resolve_left (himag g)⟩
    simpa using himag 1
  · rintro ⟨hn, hd⟩
    have himag : IsTotallyImaginary c H := by
      intro g hg
      have hm := H.mul_mem (H.inv_mem hg) (hd g)
      rw [← mul_assoc (g⁻¹ * c * g)⁻¹ (g⁻¹ * c * g) c, inv_mul_cancel, one_mul] at hm
      exact hn hm
    have hnorm (a : G) (ha : H.carrier a) : H.carrier (c * a * c) := by
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using H.mul_mem ha (hd a)
    have hcc (a : G) : c * (c * a) = a := by rw [← mul_assoc, hc, one_mul]
    have hci : c⁻¹ = c := by
      calc
        c⁻¹ = c⁻¹ * (c * c) := by rw [hc, mul_one]
        _ = c := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    let K : Subgroup' G :=
      { carrier := fun a => H.carrier a ∨ H.carrier (a * c)
        one_mem := Or.inl H.one_mem
        mul_mem := by
          intro a b ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (H.mul_mem ha hb)
          · exact Or.inr (by simpa only [mul_assoc] using H.mul_mem ha hb)
          · exact Or.inr (by simpa only [mul_assoc, hcc] using H.mul_mem ha (hnorm b hb))
          · exact Or.inl (by
              simpa only [mul_assoc, hcc, hc, mul_one] using H.mul_mem ha (hnorm (b * c) hb))
        inv_mem := by
          intro a ha
          rcases ha with ha | ha
          · exact Or.inl (H.inv_mem ha)
          · exact Or.inr (by
              simpa only [mul_inv_rev, hci, mul_assoc, hcc] using (hnorm ((a * c)⁻¹) (H.inv_mem ha))) }
    exact ⟨K, fun _ h => Or.inl h, fun g => Or.inr (hd g), himag, fun _ h => h⟩

private theorem reflex_result {G Φ : Type} [Group G] (S : CMTypeSystem G Φ)
    (Ψ : Φ → Prop) (hn : Nonempty Φ) (ht : IsCMType S Ψ) :
    IsCMSubfield S.c (reflexSubgroup S Ψ) ∧
      (∀ {X : Type} (conj : X → X) (x : X), cmPairConj S conj (Ψ, x) ≠ (Ψ, x)) := by
  obtain ⟨φ⟩ := hn
  have hnφ : ¬ (Ψ (S.act S.c φ) ↔ Ψ φ) := by
    have h := ht φ
    tauto
  constructor
  · apply (cm_criterion S.c S.c_sq _).2
    refine ⟨fun h => hnφ (h φ), fun g => ?_⟩
    have he : g⁻¹ * S.c * g * S.c = 1 := by
      rw [mul_assoc g⁻¹, ← S.c_central g, ← mul_assoc, inv_mul_cancel, one_mul, S.c_sq]
    rw [he]
    exact (reflexSubgroup S Ψ).one_mem
  · intro X conj x h
    have he := congrArg (fun p : (Φ → Prop) × X => p.1 φ) h
    exact hnφ (iff_of_eq he)

private theorem dihedral_result (C : Type) [AddCommGroup C] :
    IsReal (dihConj C) (dihNoEndSubgroup C) ∧
    (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
    (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0) := by
  let c := dihConj C
  have hc : c * c = 1 := Prod.ext (show (0 : C) - 0 = 0 from sub_self _) rfl
  have hn : c ≠ 1 := by
    intro h
    have he := congrArg Prod.snd h
    cases he
  have hfalse (x : C) : (x, false)⁻¹ * c * (x, false) = (-(x + x), true) := by
    apply Prod.ext
    · change (-x + 0) - x = -(x + x)
      simp [sub_eq_add_neg, neg_add_rev]
    · rfl
  have htrue (x : C) : (x, true)⁻¹ * c * (x, true) = (x + x, true) := by
    apply Prod.ext
    · change (x - 0) + x = x + x
      rw [sub_zero]
    · rfl
  have hbool (g : GenDihedral C) : (g⁻¹ * c * g).2 = true := by
    rcases g with ⟨x, b⟩
    cases b
    · rw [hfalse]
    · rw [htrue]
  have hconj : (∀ g : GenDihedral C, g⁻¹ * c * g = c) ↔ ∀ x : C, x + x = 0 := by
    constructor
    · intro h x
      have he := h (x, true)
      rw [htrue] at he
      exact congrArg Prod.fst he
    · intro h g
      rcases g with ⟨x, b⟩
      cases b
      · rw [hfalse, h, neg_zero]
        rfl
      · rw [htrue, h]
        rfl
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · refine Iff.trans ?_ hconj
    constructor
    · intro h g
      have hm := h g
      change g⁻¹ * c * g = (0, false) ∨ g⁻¹ * c * g = c at hm
      rcases hm with he | he
      · have hb := hbool g
        rw [he] at hb
        cases hb
      · exact he
    · intro h g
      exact Or.inr (h g)
  · rw [cm_criterion c hc]
    refine Iff.trans ?_ hconj
    constructor
    · intro h g
      have he : g⁻¹ * c * g * c = 1 := h.2 g
      simpa only [mul_assoc, hc, mul_one, one_mul] using (congrArg (fun a => a * c) he)
    · intro h
      refine ⟨hn, fun g => ?_⟩
      change g⁻¹ * c * g * c = 1
      rw [h g, hc]

end OMA.S_mo_248906

open OMA.S_mo_248906 in
theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  refine ⟨cm_criterion, reflex_result, dihedral_result, ?_⟩
  have h3 := dihedral_result (ZMod 3)
  have h2 := dihedral_result (ZMod 2)
  have hn : ¬ ∀ x : ZMod 3, x + x = 0 := by
    intro h
    have he := h 1
    revert he
    decide
  have hp : ∀ x : ZMod 2, x + x = 0 := by decide
  exact ⟨ZMod 3, inferInstance, ZMod 2, inferInstance, h3.1,
    fun h => hn (h3.2.1.mp h), fun h => hn (h3.2.2.mp h),
    h2.2.1.mpr hp, h2.2.2.mpr hp⟩
