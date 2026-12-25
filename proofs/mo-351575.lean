import OMAStatements.S_mo_351575

/-!
# The full satisfaction class is a new second-order object (Tarski, with parameters)

Source: https://mathoverflow.net/questions/351575

The diagonal argument. Given a candidate truth definition psi(c, x, q), form the formula
delta(x, q) saying that psi(x, x, q) fails, and evaluate it at its own code.
-/

open OMA.S_mo_351575

universe u

private theorem iff_not_absurd {P : Prop} (h : P ↔ ¬ P) : False :=
  have hn : ¬ P := fun hp => h.1 hp hp
  hn (h.2 hn)

/-- The substitution of variables that identifies the code slot with the object slot. -/
private def diagMap (n : ℕ) : Fin (n + 2) → Fin (n + 1) := Fin.cons 0 id

private theorem cons_comp_diagMap {M : Type u} {n : ℕ} (a : M) (q : Fin n → M) :
    (Fin.cons a q : Fin (n + 1) → M) ∘ diagMap n =
      (Fin.cons a (Fin.cons a q : Fin (n + 1) → M) : Fin (n + 2) → M) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [diagMap]
  | succ j => simp [diagMap]

private theorem tarski {L : FirstOrder.Language.{0, 0}} {M : Type u} [L.Structure M] (n : ℕ)
    (code : L.Formula (Fin (n + 1)) → M) (q : Fin n → M) :
    ¬ ∃ ψ : L.Formula (Fin (n + 2)), ∀ (φ : L.Formula (Fin (n + 1))) (a : M),
      ψ.Realize (Fin.cons (code φ) (Fin.cons a q : Fin (n + 1) → M) : Fin (n + 2) → M) ↔
        φ.Realize (Fin.cons a q : Fin (n + 1) → M) := by
  rintro ⟨ψ, hψ⟩
  have h := hψ (ψ.relabel (diagMap n)).not (code (ψ.relabel (diagMap n)).not)
  have h2 : (ψ.relabel (diagMap n)).not.Realize
        (Fin.cons (code (ψ.relabel (diagMap n)).not) q : Fin (n + 1) → M) ↔
      ¬ ψ.Realize (Fin.cons (code (ψ.relabel (diagMap n)).not)
        (Fin.cons (code (ψ.relabel (diagMap n)).not) q : Fin (n + 1) → M) :
          Fin (n + 2) → M) := by
    rw [FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_relabel,
      cons_comp_diagMap]
  exact iff_not_absurd (h.trans h2)

private theorem sat_exists {L : FirstOrder.Language.{0, 0}} {M : Type u} [L.Structure M]
    (n : ℕ) (code : L.Formula (Fin (n + 1)) → M) (hc : Function.Injective code) :
    ∃ S : M → (Fin (n + 1) → M) → Prop,
      ∀ (φ : L.Formula (Fin (n + 1))) (v : Fin (n + 1) → M), S (code φ) v ↔ φ.Realize v := by
  refine ⟨fun c v => ∃ φ : L.Formula (Fin (n + 1)), code φ = c ∧ φ.Realize v, ?_⟩
  intro φ v
  constructor
  · rintro ⟨φ2, h1, h2⟩
    have h3 : φ2 = φ := hc h1
    rw [← h3]
    exact h2
  · intro h
    exact ⟨φ, rfl, h⟩

private theorem diag_class {L : FirstOrder.Language.{0, 0}} {M : Type u} [L.Structure M]
    (n : ℕ) (code : L.Formula (Fin (n + 1)) → M) (S : M → (Fin (n + 1) → M) → Prop)
    (hS : ∀ (φ : L.Formula (Fin (n + 1))) (v : Fin (n + 1) → M), S (code φ) v ↔ φ.Realize v)
    (q : Fin n → M) :
    ¬ ∃ θ : L.Formula (Fin (n + 1)), ∀ a : M,
      θ.Realize (Fin.cons a q : Fin (n + 1) → M) ↔
        ¬ S a (Fin.cons a q : Fin (n + 1) → M) := by
  rintro ⟨θ, hθ⟩
  exact iff_not_absurd
    ((hS θ (Fin.cons (code θ) q : Fin (n + 1) → M)).trans (hθ (code θ)))

theorem OMA.solution : type_of% @OMA.S_mo_351575.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L M _ n code q
    exact tarski n code q
  · intro L M _ n code hc
    exact sat_exists n code hc
  · intro L M _ n code S hS q
    exact diag_class n code S hS q
  · intro n code q
    exact tarski n code q
