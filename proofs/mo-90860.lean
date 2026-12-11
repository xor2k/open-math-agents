import OMAStatements.S_mo_90860

namespace OMA.H90860
open FirstOrder FirstOrder.Language OMA.S_mo_90860

variable {M : Type} [L.Structure M]

def z (M : Type) [L.Structure M] : M := Structure.funMap (L := L) (Sum.inl ⟨rfl⟩ : L.Functions 0) Fin.elim0
def p (a b : M) : M := Structure.funMap (L := L) (Sum.inr ⟨rfl⟩ : L.Functions 2) ![a, b]

lemma r_zero (v : Empty ⊕ Fin 1 → M) : (zero : L.Term _).realize v = z M := by
  simp only [zero, Term.realize, z]; congr; funext i; exact i.elim0

lemma r_add (v : Empty ⊕ Fin 1 → M) (s t : L.Term _) :
    (add s t).realize v = p (s.realize v) (t.realize v) := by
  simp only [add, Term.realize, p]; congr; funext i; fin_cases i <;> rfl

lemma r_close (s t : L.Term (Empty ⊕ Fin 1)) :
    M ⊨ close s t ↔ ∀ x : M, s.realize (Sum.elim Empty.elim (fun _ => x)) =
      t.realize (Sum.elim Empty.elim (fun _ => x)) := by
  simp only [close, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.Realize]
  apply forall_congr'; intro x
  have h1 : (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) = fun _ => x := by
    funext i; fin_cases i; rfl
  have h2 : (default : Empty → M) = Empty.elim := by funext i; exact i.elim
  rw [h1, h2]

lemma r_var (x : M) : (Term.var (Sum.inr 0) : L.Term (Empty ⊕ Fin 1)).realize
    (Sum.elim Empty.elim (fun _ => x)) = x := rfl

lemma r_id : M ⊨ identity ↔ ∀ x : M, p (z M) x = x := by
  simp only [identity, r_close, r_add, r_zero, r_var]

lemma r_triv : M ⊨ triviality ↔ ∀ x : M, x = z M := by
  simp only [triviality, r_close, r_zero, r_var]

lemma r_e2 : M ⊨ exponent 2 ↔ ∀ x : M, p (p (z M) x) x = z M := by
  simp only [exponent, multiple, r_close, r_add, r_zero, r_var]

lemma r_e3 : M ⊨ exponent 3 ↔ ∀ x : M, p (p (p (z M) x) x) x = z M := by
  simp only [exponent, multiple, r_close, r_add, r_zero, r_var]

lemma r_e6 : M ⊨ exponent 6 ↔ ∀ x : M,
    p (p (p (p (p (p (z M) x) x) x) x) x) x = z M := by
  simp only [exponent, multiple, r_close, r_add, r_zero, r_var]

lemma r_iff (φ ψ : L.Sentence) : M ⊨ φ.iff ψ ↔ (M ⊨ φ ↔ M ⊨ ψ) :=
  BoundedFormula.realize_iff

lemma r_imp (φ ψ : L.Sentence) : M ⊨ φ.imp ψ ↔ (M ⊨ φ → M ⊨ ψ) :=
  BoundedFormula.realize_imp

def S2 : L.Structure (ZMod 2) where
  funMap := fun {n} f xs => Sum.elim (fun _ => 0)
    (fun h => xs (Fin.cast h.down.symm 0) + xs (Fin.cast h.down.symm 1)) f

def S0 : L.Structure (ZMod 2) where
  funMap := fun _ _ => 0

def SU : L.Structure Unit where
  funMap := fun _ _ => ()

end OMA.H90860

open FirstOrder FirstOrder.Language OMA.S_mo_90860 OMA.H90860 in
theorem OMA.solution : type_of% @OMA.S_mo_90860.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : exponent 6 ∈ A₁ := by rw [h]; simp [A₂]
    simp only [A₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm
    · let _ := S0
      have h6 : (ZMod 2) ⊨ exponent 6 := r_e6.2 (fun x => rfl)
      rw [hm, r_id] at h6
      exact absurd (h6 1) (by decide)
    · let _ := S2
      have h6 : (ZMod 2) ⊨ exponent 6 := r_e6.2 (by decide)
      rw [hm, r_e3] at h6
      exact absurd (h6 1) (by decide)
  · let _ := SU
    have : (A₁ ∪ A₂).Model Unit := ⟨fun φ _ => by
      rcases Set.mem_union _ _ _ |>.1 ‹_› with h | h <;>
      simp only [A₁, A₂, Set.mem_insert_iff, Set.mem_singleton_iff] at h <;>
      rcases h with rfl | rfl <;>
      simp [r_id, r_e3, r_e6]⟩
    exact ⟨Theory.ModelType.of _ Unit⟩
  · intro M _ _ _
    have hid := r_id.1 (Theory.realize_sentence_of_mem (M := M) A₁ (by simp [A₁]))
    have h3 := r_e3.1 (Theory.realize_sentence_of_mem (M := M) A₁ (by simp [A₁]))
    rw [r_iff, r_triv, r_e2]
    constructor
    · intro ht x; exact ht _
    · intro h2 x
      have a := h3 x
      rw [hid] at a
      have b := h2 x
      rw [hid] at b
      rw [b, hid] at a
      exact a
  · intro M _ _ _
    rw [r_imp, r_triv, r_e2]
    intro ht x; exact ht _
  · intro h
    let _ := S2
    have hm : (ZMod 2) ⊨ (A₂ : L.Theory) := ⟨fun φ hφ => by
      simp only [A₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl
      · exact r_id.2 (by decide)
      · exact r_e6.2 (by decide)⟩
    have := h (ZMod 2)
    rw [r_imp, r_triv, r_e2] at this
    exact absurd (this (by decide) 1) (by decide)
