import OMAStatements.S_mo_267254
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_267254

namespace QuiverProof

variable {n : Nat} {A M : Type} [CommRing A] [CommRing M]
  {gA : GradedRing n A} {gM : GradedRing n M} (F : GradedHom gA gM)

lemma diff {a b : A} (h : F.toFun a = F.toFun b) : F.toFun (a - b) = 0 := by
  suffices he : F.toFun (a - b) + F.toFun b = 0 + F.toFun b from add_right_cancel he
  rw [← F.map_add, sub_add_cancel, zero_add, h]

lemma atZero {a : A}
    (h : Quotient.mk (idealSetoid F) a = Quotient.mk (idealSetoid F) 0) :
    quiverIdeal F a := by
  have hh : quiverIdeal F (a - 0) := Quotient.exact h
  rwa [sub_zero] at hh

lemma piece (χ : Fin n → Nat) :
    PieceInjective F χ ↔ ∀ a, gA.grade χ a → F.toFun a = 0 → quiverIdeal F a := by
  constructor
  · intro hinj a ha hz
    apply atZero F
    exact hinj _ _ ⟨a, ha, rfl⟩ ⟨0, gA.zero_mem χ, rfl⟩ (hz.trans F.map_zero.symm)
  · rintro hk _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ he
    apply Quotient.sound
    exact hk (a - b) (by rw [sub_eq_add_neg]; exact gA.add_mem χ ha (gA.neg_mem χ hb))
      (diff F he)

lemma total :
    (∀ x y : QuiverQuot F, inducedMap F x = inducedMap F y → x = y) ↔
      ∀ a, F.toFun a = 0 → quiverIdeal F a := by
  constructor
  · intro hinj a ha
    apply atZero F
    exact hinj _ _ (ha.trans F.map_zero.symm)
  · intro hk x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b he
    exact Quotient.sound (show idealRel F a b from hk (a - b) (diff F he))

def full : GradedRing 1 ℤ where
  grade _ _ := True
  zero_mem _ := trivial
  add_mem _ _ _ _ _ := trivial
  neg_mem _ _ _ := trivial
  mul_mem _ _ _ _ _ _ := trivial

def layers : GradedRing 1 (ℤ × ℤ) where
  grade χ a := χ 0 < 2 → a.2 = 0
  zero_mem _ _ := rfl
  add_mem := by
    intro χ a b ha hb h
    change a.2 + b.2 = 0
    rw [ha h, hb h, zero_add]
  neg_mem := by
    intro χ a ha h
    change -a.2 = 0
    rw [ha h, neg_zero]
  mul_mem := by
    intro χ ψ a b ha _ h
    change χ 0 + ψ 0 < 2 at h
    change a.2 * b.2 = 0
    rw [ha (by omega), zero_mul]

def proj : GradedHom layers full where
  toFun := Prod.fst
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ _ := trivial

def ident : GradedHom full full where
  toFun := id
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ h := h

lemma vanishes {x : ℤ × ℤ} (hx : quiverIdeal proj x) : x = 0 := by
  induction hx with
  | zero => rfl
  | gen h =>
    obtain ⟨hk, i, j, _, _, hg⟩ := h
    apply Prod.ext
    · exact hk
    · apply hg
      unfold intervalChar
      split <;> decide
  | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  | mul r _ ih => rw [ih, mul_zero]

end QuiverProof

open QuiverProof

theorem OMA.solution : type_of% @OMA.S_mo_267254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i m j him hmj k
    unfold addChar intervalChar
    split_ifs <;> omega
  · intro n A M _ _ gA gM F χ
    exact piece F χ
  · intro n A M _ _ gA gM F
    exact total F
  · intro n A M _ _ gA gM F i j hij hj
    have hi : PieceInjective F (intervalChar n i j) :=
      (piece F _).mpr fun a ha hz => IdealGen.gen ⟨hz, i, j, hij, hj, ha⟩
    refine ⟨hi, ?_⟩
    intro hs y hy
    obtain ⟨a, ha, he⟩ := hs y hy
    refine ⟨Quotient.mk (idealSetoid F) a, ⟨a, ha, rfl⟩, he, ?_⟩
    intro q hq eq
    exact hi _ _ hq ⟨a, ha, rfl⟩ (eq.trans he.symm)
  · refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, layers, full, proj,
      ⟨(1, 0), fun _ => rfl, one_ne_zero⟩, ?_, ?_⟩
    · apply (piece proj _).mpr
      intro a ha hz
      have he : a = 0 := Prod.ext hz (ha (by decide))
      rw [he]
      exact IdealGen.zero
    · intro hi
      have he := vanishes ((piece proj _).mp hi (0, 1) (fun h => False.elim (Nat.lt_irrefl 2 h)) rfl)
      exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Prod.snd he)
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, full, full, ident,
      ⟨1, trivial, one_ne_zero⟩, ⟨1, trivial, one_ne_zero⟩, ?_⟩
    intro χ
    apply (piece ident χ).mpr
    intro a _ ha
    change a = 0 at ha
    rw [ha]
    exact IdealGen.zero
