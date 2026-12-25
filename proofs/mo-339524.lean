import OMAStatements.S_mo_339524
import Mathlib

namespace OMA.S_mo_339524

open MulOpposite

lemma cls_eq {G P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] (a b : P × F) :
    (cls G a = cls G b) ↔ ∃ g : G, a.1 = op g • b.1 ∧ b.2 = g • a.2 :=
  Quotient.eq (r := balSetoid G P F)

lemma pt_eq {G P : Type} [Group G] [MulAction Gᵐᵒᵖ P] (a b : P) :
    (pt G a = pt G b) ↔ ∃ g : G, op g • b = a := by
  refine (Quotient.eq (r := MulAction.orbitRel Gᵐᵒᵖ P)).trans ?_
  exact ⟨fun ⟨g, h⟩ => ⟨g.unop, h⟩, fun ⟨g, h⟩ => ⟨op g, h⟩⟩

lemma cont_cls {G P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] [TopologicalSpace P]
    [TopologicalSpace F] : Continuous (cls G : P × F → Assoc G P F) := continuous_quotient_mk'

lemma pull {G P Q F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q] [MulAction G F]
    (f : P →[Gᵐᵒᵖ] Q) (hf : ∀ (g : G) (y : Q), op g • y = y → g = 1) (b : Base G P)
    (w : Assoc G Q F) (h : proj w = baseMap f b) :
    ∃! v : Assoc G P F, proj v = b ∧ Assoc.map F f v = w := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep b
  obtain ⟨⟨y, x⟩, rfl⟩ := Quotient.exists_rep w
  obtain ⟨g, hg⟩ := (pt_eq (G := G) y (f p)).mp h
  refine ⟨cls G (p, g • x), ⟨rfl, ?_⟩, ?_⟩
  · refine (cls_eq (G := G) (f p, g • x) (y, x)).mpr ⟨g⁻¹, ?_, ?_⟩
    · change f p = op g⁻¹ • y
      rw [← hg, smul_smul, ← op_mul]; simp
    · change x = g⁻¹ • g • x
      rw [smul_smul]; simp
  · rintro v ⟨hv1, hv2⟩
    obtain ⟨⟨p', x'⟩, rfl⟩ := Quotient.exists_rep v
    obtain ⟨k, hk⟩ := (pt_eq (G := G) p' p).mp hv1
    obtain ⟨l, hl1, hl2⟩ := (cls_eq (G := G) (f p', x') (y, x)).mp hv2
    simp only at hl1 hl2
    refine (cls_eq (G := G) (p', x') (p, g • x)).mpr ⟨k, hk.symm, ?_⟩
    have h1 : op (g * l) • f p = op k • f p := by
      rw [op_mul, ← smul_smul, hg, ← hl1, ← hk, map_smul]
    have h2 : g * l * k⁻¹ = 1 := by
      refine hf _ (f p) ?_
      rw [op_mul, ← smul_smul, h1, smul_smul, ← op_mul]
      simp
    have h3 : k = g * l := (mul_inv_eq_one.mp h2).symm
    change g • x = k • x'
    rw [h3, hl2, smul_smul]

/-- The trivialization of the associated bundle of the trivial bundle. -/
def triv (G P F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] [TopologicalSpace P] :
    Assoc G (Triv P G) F ≃ₜ P × F where
  toFun := Quotient.lift (fun a : Triv P G × F => (a.1.1, a.1.2 • a.2)) (by
    rintro ⟨⟨p, g⟩, x⟩ ⟨⟨p', g'⟩, x'⟩ ⟨k, h1, h2⟩
    have h1a : p = p' := congrArg Prod.fst h1
    have h1b : g = g' * k := congrArg Prod.snd h1
    simp only at h2
    simp only [h1a, h1b, h2, smul_smul])
  invFun a := cls G (((a.1, 1) : P × G), a.2)
  left_inv := by
    rintro ⟨⟨p, g⟩, x⟩
    refine (cls_eq (G := G) (P := Triv P G) _ _).mpr ⟨g⁻¹, ?_, ?_⟩
    · exact Prod.ext rfl (mul_inv_cancel g).symm
    · change x = g⁻¹ • g • x
      rw [smul_smul]; simp
  right_inv := by
    rintro ⟨p, x⟩
    exact Prod.ext rfl (one_smul G x)
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    have h1 : Continuous fun a : Triv P G × F => a.1.1 := continuous_fst.comp continuous_fst
    have h2 : Continuous fun a : Triv P G × F => a.1.2 := continuous_snd.comp continuous_fst
    exact h1.prodMk (h2.smul continuous_snd)
  continuous_invFun := by
    refine cont_cls.comp (Continuous.prodMk ?_ continuous_snd)
    exact (continuous_fst.prodMk continuous_const : Continuous fun a : P × F => ((a.1, 1) : P × G))

lemma cont_map {G P Q F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q] [MulAction G F]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace F] (f : P →[Gᵐᵒᵖ] Q)
    (hf : Continuous f) : Continuous (Assoc.map F f) := by
  refine Continuous.quotient_lift (s := balSetoid G P F) ?_ _
  exact cont_cls.comp ((hf.comp continuous_fst).prodMk continuous_snd)

end OMA.S_mo_339524

open MulOpposite OMA.S_mo_339524 in
theorem OMA.solution : type_of% @OMA.S_mo_339524.main := by
  intro G F _ _ _ _ _ _
  constructor
  · intro P Q R _ _ _ _ _ _ f h
    refine ⟨?_, ?_, cont_map f, ?_, fun hf b w hw => pull f hf b w hw⟩
    · funext w
      obtain ⟨a, rfl⟩ := Quotient.exists_rep w
      rfl
    · funext w
      obtain ⟨a, rfl⟩ := Quotient.exists_rep w
      rfl
    · intro w
      obtain ⟨a, rfl⟩ := Quotient.exists_rep w
      rfl
  · intro P _ _ _
    refine ⟨triv G P F, fun p g x => rfl, ?_, ?_, isQuotientMap_quotient_mk', ?_⟩
    · intro v
      obtain ⟨⟨⟨p, g⟩, x⟩, rfl⟩ := Quotient.exists_rep v
      exact (cls_eq (G := G) (op g • p, x) (p, g • x)).mpr ⟨g, rfl, rfl⟩
    · refine cont_map _ ?_
      have h1 : Continuous fun a : Triv P G => a.1 := continuous_fst
      have h2 : Continuous fun a : Triv P G => a.2 := continuous_snd
      exact (continuous_op.comp h2).smul h1
    · intro Z _ k hk hb
      refine ⟨Quotient.lift k ?_, ⟨hk.quotient_lift _, fun a => rfl⟩, ?_⟩
      · rintro ⟨p, x⟩ ⟨p', x'⟩ ⟨g, h1, h2⟩
        simp only at h1 h2
        rw [h1, h2, hb]
      · rintro l ⟨-, hl⟩
        funext w
        obtain ⟨a, rfl⟩ := Quotient.exists_rep w
        exact hl a
