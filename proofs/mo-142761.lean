import OMAStatements.S_mo_142761
import Mathlib

namespace OMA.S_mo_142761.Pf
open OMA.S_mo_142761
open FirstOrder Language in
section
variable {γ : Type}

def tz : L_PA.Term γ := Term.func (L := L_PA) PAFunc.zero ![]
def ts (t : L_PA.Term γ) : L_PA.Term γ := Term.func (L := L_PA) PAFunc.succ ![t]
def ta (t u : L_PA.Term γ) : L_PA.Term γ := Term.func (L := L_PA) PAFunc.add ![t, u]

variable {M : Type} [L_PA.Structure M]

theorem rz (v : γ → M) : (tz : L_PA.Term γ).realize v = paZero M := by
  show Structure.funMap _ _ = Structure.funMap _ _
  congr 1; funext i; exact i.elim0

theorem rs (t : L_PA.Term γ) (v : γ → M) : (ts t).realize v = paSucc (t.realize v) := by
  show Structure.funMap _ _ = Structure.funMap _ _
  congr 1; funext i; fin_cases i; rfl

theorem ra (t u : L_PA.Term γ) (v : γ → M) :
    (ta t u).realize v = paAdd (t.realize v) (u.realize v) := by
  show Structure.funMap _ _ = Structure.funMap _ _
  congr 1; funext i; fin_cases i <;> rfl
end

section
open FirstOrder Language
variable {M : Type} [L_PA.Structure M]

theorem snoc0 (a : M) : (Fin.snoc (default : Fin 0 → M) a : Fin 1 → M) 0 = a := rfl

theorem I1 (hM : IsPAModel M) : ∀ x : M, paAdd (paZero M) x = x := by
  let X : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) := Term.bdEqual (ta tz X) X
  have key := hM.ind_schema 0 φ Fin.elim0
  have hr : ∀ x : M, φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔ paAdd (paZero M) x = x := by
    intro x
    simp [φ, X, Formula.Realize, ra, rz]
  intro x
  rw [← hr]
  refine key ?_ ?_ x
  · rw [hr]; exact hM.add_zero _
  · intro y hy
    rw [hr] at hy ⊢
    rw [hM.add_succ, hy]

theorem I2 (hM : IsPAModel M) (a : M) : ∀ x : M, paAdd (paSucc a) x = paSucc (paAdd a x) := by
  let X : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let A : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl 0))
  let φ : L_PA.Formula (Fin 1 ⊕ Unit) := Term.bdEqual (ta (ts A) X) (ts (ta A X))
  have key := hM.ind_schema 1 φ (fun _ => a)
  have hr : ∀ x : M, φ.Realize (Sum.elim (fun _ => a) (fun _ => x)) ↔
      paAdd (paSucc a) x = paSucc (paAdd a x) := by
    intro x
    simp [φ, X, A, Formula.Realize, ra, rz, rs, snoc0]
  intro x
  rw [← hr]
  refine key ?_ ?_ x
  · rw [hr, hM.add_zero, hM.add_zero]
  · intro y hy
    rw [hr] at hy ⊢
    rw [hM.add_succ, hy, hM.add_succ]

theorem I3 (hM : IsPAModel M) : ∀ x : M, x = paZero M ∨ ∃ y, x = paSucc y := by
  let X : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let X1 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let B : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    Term.bdEqual X tz ⊔ BoundedFormula.ex (Term.bdEqual X1 (ts B))
  have key := hM.ind_schema 0 φ Fin.elim0
  have hr : ∀ x : M, φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔
      (x = paZero M ∨ ∃ y, x = paSucc y) := by
    intro x
    simp [φ, X, X1, B, Formula.Realize, ra, rz, rs, snoc0]
  intro x
  rw [← hr]
  refine key ?_ ?_ x
  · rw [hr]; exact Or.inl rfl
  · intro y hy
    rw [hr] at hy ⊢
    exact Or.inr ⟨y, rfl⟩

theorem P1 (hM : IsPAModel M) : ∀ x : M,
    (∃ y : M, paAdd y y = x) ∨ (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
  let X : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let B : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    BoundedFormula.ex (Term.bdEqual (ta B B) X) ⊔
      BoundedFormula.ex (Term.bdEqual (ta (ta B B) (ts tz)) X)
  have key := hM.ind_schema 0 φ Fin.elim0
  have hr : ∀ x : M, φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔
      ((∃ y : M, paAdd y y = x) ∨ (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x)) := by
    intro x
    simp [φ, X, B, Formula.Realize, ra, rz, rs, snoc0]
  intro x
  rw [← hr]
  refine key ?_ ?_ x
  · rw [hr]; exact Or.inl ⟨paZero M, hM.add_zero _⟩
  · intro y hy
    rw [hr] at hy ⊢
    rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
    · right
      refine ⟨w, ?_⟩
      rw [hM.add_succ, hM.add_zero, hw]
    · left
      refine ⟨paSucc w, ?_⟩
      rw [hM.add_succ, I2 hM, ← hw, hM.add_succ, hM.add_zero]
end

theorem zm2 : ∀ z : ZMod 2, z + z = -1 → False := by decide

theorem main_proof :
    ∀ (M : Type) [L_PA.Structure M], IsPAModel M →
      (∀ x : M,
        (∃ y : M, paAdd y y = x) ∨
        (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x)) ∧
      ¬ ∃ (m : M) (e : {x : M // ∃ z : M, paAdd x z = m} ≃ @PadicInt 2 ⟨Nat.prime_two⟩),
          (∀ h0 : ∃ z : M, paAdd (paZero M) z = m, e ⟨paZero M, h0⟩ = 0) ∧
          (∀ hm : ∃ z : M, paAdd m z = m, e ⟨m, hm⟩ = -1) ∧
          (∀ a b c : {x : M // ∃ z : M, paAdd x z = m},
            (paAdd a.1 b.1 = c.1 ∨ paAdd a.1 b.1 = paAdd (paSucc m) c.1) →
              e a + e b = e c) := by
  intro M _ hM
  refine ⟨P1 hM, ?_⟩
  rintro ⟨m, e, he0, hem, hadd⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0m : ∃ z : M, paAdd (paZero M) z = m := ⟨m, I1 hM m⟩
  have hmm : ∃ z : M, paAdd m z = m := ⟨paZero M, hM.add_zero m⟩
  rcases P1 hM (paSucc m) with ⟨y, hy⟩ | ⟨y, hy⟩
  · -- y + y = S m
    have hy0 : y ≠ paZero M := by
      intro h
      rw [h, hM.add_zero] at hy
      exact hM.succ_ne_zero m hy.symm
    have hyle : ∃ z : M, paAdd y z = m := by
      rcases I3 hM y with h | ⟨w, hw⟩
      · exact absurd h hy0
      · refine ⟨w, ?_⟩
        apply hM.succ_inj
        rw [← hy, hw, hM.add_succ]
    have := hadd ⟨y, hyle⟩ ⟨y, hyle⟩ ⟨paZero M, h0m⟩ (Or.inr (by
      show paAdd y y = paAdd (paSucc m) (paZero M)
      rw [hM.add_zero, hy]))
    rw [he0 h0m] at this
    have h2 : (2 : @PadicInt 2 ⟨Nat.prime_two⟩) * e ⟨y, hyle⟩ = 0 := by rw [two_mul]; exact this
    have h3 : e ⟨y, hyle⟩ = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (by norm_num)
      · exact h
    rw [← he0 h0m] at h3
    exact hy0 (congrArg Subtype.val (e.injective h3))
  · have hy' : paAdd y y = m := by
      apply hM.succ_inj
      rw [← hy, hM.add_succ, hM.add_zero]
    have hyle : ∃ z : M, paAdd y z = m := ⟨y, hy'⟩
    have := hadd ⟨y, hyle⟩ ⟨y, hyle⟩ ⟨m, hmm⟩ (Or.inl hy')
    rw [hem hmm] at this
    have h4 := congrArg (PadicInt.toZMod (p := 2)) this
    rw [map_add, map_neg, map_one] at h4
    exact zm2 _ h4

end OMA.S_mo_142761.Pf

theorem OMA.solution : type_of% @OMA.S_mo_142761.main := OMA.S_mo_142761.Pf.main_proof
