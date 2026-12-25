import OMAStatements.S_mo_285766
import Mathlib

namespace OMA.P_mo_285766

open OMA.S_mo_285766 Cardinal

/-- Constants: names of subsets, a generic point, names of natural numbers. -/
abbrev Cn (I : Type) : Type := Set I ⊕ Unit ⊕ ℕ

/-- Relations: membership, successor, the predicate of naturals, and graphs of functions. -/
abbrev Rl (I : Type) : Type := Fin 3 ⊕ (I → ℕ)

abbrev Car (I : Type) : Type := I ⊕ Set I ⊕ ℕ

def stdRel (I : Type) : Rl I → Car I → Car I → Prop
  | .inl 0, a, b => ∃ x X, a = .inl x ∧ b = .inr (.inl X) ∧ x ∈ X
  | .inl 1, a, b => ∃ n : ℕ, a = .inr (.inr n) ∧ b = .inr (.inr (n + 1))
  | .inl _, a, _ => ∃ n : ℕ, a = .inr (.inr n)
  | .inr g, a, b => ∃ x, a = .inl x ∧ b = .inr (.inr (g x))

/-- The intended model, with the generic point interpreted as i. -/
def std (I : Type) (i : I) : Model (Cn I) (Rl I) where
  carrier := Car I
  nonempty := ⟨.inl i⟩
  const := Sum.elim (fun X => .inr (.inl X)) (Sum.elim (fun _ => .inl i) (fun n => .inr (.inr n)))
  rel := stdRel I

variable {I : Type}

abbrev cs (X : Set I) : Term (Cn I) := .const (.inl X)
abbrev cd : Term (Cn I) := .const (.inr (.inl ()))
abbrev cn (n : ℕ) : Term (Cn I) := .const (.inr (.inr n))
abbrev x0 : Term (Cn I) := .var 0
abbrev x1 : Term (Cn I) := .var 1
abbrev E (s t : Term (Cn I)) : Form (Cn I) (Rl I) := .rel (.inl 0) s t

def imp (φ ψ : Form (Cn I) (Rl I)) : Form (Cn I) (Rl I) := .neg (.conj φ (.neg ψ))
def all1 (i : ℕ) (φ : Form (Cn I) (Rl I)) : Form (Cn I) (Rl I) := .neg (.ex1 i (.neg φ))
def all2 (i : ℕ) (φ : Form (Cn I) (Rl I)) : Form (Cn I) (Rl I) := .neg (.ex2 i (.neg φ))

section SatLemmas
variable (M : Model (Cn I) (Rl I)) (v : ℕ → M.carrier) (V : ℕ → Set M.carrier)

lemma sat_imp (φ ψ : Form (Cn I) (Rl I)) :
    Sat M (imp φ ψ) v V ↔ (Sat M φ v V → Sat M ψ v V) := by
  simp [imp, Sat]

lemma sat_all1 (i : ℕ) (φ : Form (Cn I) (Rl I)) :
    Sat M (all1 i φ) v V ↔ ∀ a, Sat M φ (Function.update v i a) V := by
  simp [all1, Sat]

lemma sat_all2 (i : ℕ) (φ : Form (Cn I) (Rl I)) :
    Sat M (all2 i φ) v V ↔ ∀ A, Sat M φ v (Function.update V i A) := by
  simp [all2, Sat]

end SatLemmas

/-- Formulas not mentioning the generic point. -/
def termOk : Term (Cn I) → Prop
  | .const (.inr (.inl _)) => False
  | _ => True

def Ok : Form (Cn I) (Rl I) → Prop
  | .rel _ s t => termOk s ∧ termOk t
  | .eq s t => termOk s ∧ termOk t
  | .mem s _ => termOk s
  | .neg φ => Ok φ
  | .conj φ ψ => Ok φ ∧ Ok ψ
  | .ex1 _ φ => Ok φ
  | .ex2 _ φ => Ok φ

lemma sat_indep (i j : I) (φ : Form (Cn I) (Rl I)) (h : Ok φ) :
    ∀ (v : ℕ → Car I) (V : ℕ → Set (Car I)),
      Sat (std I i) φ v V ↔ Sat (std I j) φ v V := by
  have ht : ∀ (s : Term (Cn I)), termOk s → ∀ v : ℕ → Car I,
      Term.val (std I i) v s = Term.val (std I j) v s := by
    intro s hs v
    match s, hs with
    | .var _, _ => rfl
    | .const (.inl _), _ => rfl
    | .const (.inr (.inr _)), _ => rfl
  induction φ with
  | rel r s t =>
    intro v V
    show stdRel I r _ _ ↔ stdRel I r _ _
    rw [ht s h.1 v, ht t h.2 v]
  | eq s t =>
    intro v V
    show Term.val (std I i) v s = Term.val (std I i) v t ↔
      Term.val (std I j) v s = Term.val (std I j) v t
    rw [ht s h.1 v, ht t h.2 v]
    exact Iff.rfl
  | mem s X =>
    intro v V
    show Term.val (std I i) v s ∈ V X ↔ Term.val (std I j) v s ∈ V X
    rw [ht s h v]
    exact Iff.rfl
  | neg φ ih => intro v V; exact not_congr (ih h v V)
  | conj φ ψ ih1 ih2 => intro v V; exact and_congr (ih1 h.1 v V) (ih2 h.2 v V)
  | ex1 k φ ih => intro v V; exact exists_congr fun a => ih h _ V
  | ex2 k φ ih => intro v V; exact exists_congr fun a => ih h v _

/-- All sentences true in the intended model, together with the type of the generic point. -/
def Th (F : Filter I) : Set (Form (Cn I) (Rl I)) :=
  {φ | Ok φ ∧ ∀ (i : I) v V, Sat (std I i) φ v V} ∪ {φ | ∃ X ∈ F, φ = E cd (cs X)}

lemma small_sat (κ : Cardinal.{0}) (F : Filter I) [F.NeBot]
    (hF : ∀ S : Set (Set I), #S < κ → (∀ X ∈ S, X ∈ F) → ⋂₀ S ∈ F)
    (t : Set (Form (Cn I) (Rl I))) (ht : t ⊆ Th F) (hc : #t < κ) : Satisfiable t := by
  set S : Set (Set I) := {X | X ∈ F ∧ E cd (cs X) ∈ t} with hS
  have hSc : #S < κ := by
    refine lt_of_le_of_lt ?_ hc
    refine Cardinal.mk_le_of_injective (f := fun X : S => (⟨E cd (cs X.1), X.2.2⟩ : t)) ?_
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [Form.rel.injEq, Term.const.injEq, Sum.inl.injEq, true_and] at this
    exact Subtype.ext this
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem (hF S hSc fun X hX => hX.1)
  refine ⟨std I i, fun φ hφ v V => ?_⟩
  rcases ht hφ with h | ⟨X, hX, rfl⟩
  · exact h.2 i v V
  · exact ⟨i, X, rfl, rfl, Set.mem_sInter.mp hi X ⟨hX, hφ⟩⟩

lemma finish (F : Filter I) [F.NeBot] (M : Model (Cn I) (Rl I))
    (hM : ∀ φ ∈ Th F, ∀ v V, Sat M φ v V) :
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧
      ∀ X : ℕ → Set I, (∀ n, X n ∈ U) → (⋂ n, X n) ∈ U := by
  have i0 : I := Classical.choice (Filter.nonempty_of_neBot F)
  have v0 : ℕ → M.carrier := fun _ => Classical.choice M.nonempty
  have tr : ∀ φ : Form (Cn I) (Rl I), Ok φ →
      (∀ v V, Sat (std I i0) φ v V) → ∀ v V, Sat M φ v V := by
    intro φ hok h v V
    exact hM φ (Or.inl ⟨hok, fun i v V => (sat_indep i0 i φ hok v V).mp (h v V)⟩) v V
  set d : M.carrier := M.const (.inr (.inl ())) with hd
  set c : Set I → M.carrier := fun X => M.const (.inl X) with hc
  set num : ℕ → M.carrier := fun n => M.const (.inr (.inr n)) with hnum
  set e : M.carrier → M.carrier → Prop := M.rel (.inl 0) with he
  have dF : ∀ X ∈ F, e d (c X) := by
    intro X hX
    exact hM (E cd (cs X)) (Or.inr ⟨X, hX, rfl⟩) v0 (fun _ => ∅)
  have duniv : e d (c Set.univ) := dF _ Filter.univ_mem
  have hempty : ¬ e d (c ∅) := by
    have h := tr (all1 0 (.neg (E x0 (cs ∅)))) (by simp [all1, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rintro ⟨x, X, _, h2, h3⟩
      change (Sum.inr (Sum.inl ∅) : Car I) = Sum.inr (Sum.inl X) at h2
      cases h2
      exact h3) v0 (fun _ => ∅)
    rw [sat_all1] at h
    have h' := h d
    simpa [Sat, Term.val, e, c] using h'
  have hmono : ∀ X Y : Set I, X ⊆ Y → e d (c X) → e d (c Y) := by
    intro X Y hXY hX
    have h := tr (all1 0 (imp (E x0 (cs X)) (E x0 (cs Y)))) (by simp [all1, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rw [sat_imp]
      rintro ⟨x, Z, h1, h2, h3⟩
      change (Sum.inr (Sum.inl X) : Car I) = Sum.inr (Sum.inl Z) at h2
      cases h2
      exact ⟨x, Y, h1, rfl, hXY h3⟩) v0 (fun _ => ∅)
    rw [sat_all1] at h
    have h' := h d
    rw [sat_imp] at h'
    simp only [Sat, Term.val, Function.update_self] at h'
    exact h' hX
  have hcompl : ∀ X : Set I, ¬ e d (c X) → e d (c Xᶜ) := by
    intro X hX
    have h := tr (all1 0 (imp (E x0 (cs Set.univ))
        (imp (.neg (E x0 (cs X))) (E x0 (cs Xᶜ))))) (by simp [all1, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rw [sat_imp, sat_imp]
      rintro ⟨x, Z, h1, _, _⟩ hn
      exact ⟨x, Xᶜ, h1, rfl, fun hx => hn ⟨x, X, h1, rfl, hx⟩⟩) v0 (fun _ => ∅)
    rw [sat_all1] at h
    have h' := h d
    rw [sat_imp, sat_imp] at h'
    simp only [Sat, Term.val, Function.update_self] at h'
    exact h' duniv hX
  have hinter : ∀ X Y : Set I, e d (c X) → e d (c Y) → e d (c (X ∩ Y)) := by
    intro X Y hX hY
    have h := tr (all1 0 (imp (E x0 (cs X))
        (imp (E x0 (cs Y)) (E x0 (cs (X ∩ Y)))))) (by simp [all1, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rw [sat_imp, sat_imp]
      rintro ⟨x, Z, h1, h2, h3⟩ ⟨x', Z', h1', h2', h3'⟩
      change (Sum.inr (Sum.inl X) : Car I) = Sum.inr (Sum.inl Z) at h2
      change (Sum.inr (Sum.inl Y) : Car I) = Sum.inr (Sum.inl Z') at h2'
      cases h2
      cases h2'
      have hxx : (Sum.inl x : Car I) = Sum.inl x' := h1.symm.trans h1'
      cases hxx
      exact ⟨x, X ∩ Y, h1, rfl, h3, h3'⟩) v0 (fun _ => ∅)
    rw [sat_all1] at h
    have h' := h d
    rw [sat_imp, sat_imp] at h'
    simp only [Sat, Term.val, Function.update_self] at h'
    exact h' hX hY
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have hsucc : ∀ n, M.rel (.inl 1) (num n) (num (n + 1)) := by
    intro n
    exact tr (.rel (.inl 1) (cn n) (cn (n + 1))) (by simp [Ok, termOk])
      (fun v V => ⟨n, rfl, rfl⟩) v0 (fun _ => ∅)
  have hstd : ∀ m : M.carrier, M.rel (.inl 2) m m → ∃ n, m = num n := by
    intro m hm
    have h := tr (all2 0 (imp (.mem (cn 0) 0)
        (imp (all1 0 (all1 1 (imp (.conj (.mem x0 0) (.rel (.inl 1) x0 x1)) (.mem x1 0))))
          (all1 0 (imp (.rel (.inl 2) x0 x0) (.mem x0 0))))))
        (by simp [all1, all2, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all2]
      intro A
      rw [sat_imp, sat_imp]
      intro h0 hstep
      rw [sat_all1]
      intro a
      rw [sat_imp]
      rintro ⟨n, hna⟩
      have all : ∀ k : ℕ, (Sum.inr (Sum.inr k) : Car I) ∈ A := by
        intro k
        induction k with
        | zero =>
          simp only [Sat, Function.update_self] at h0
          exact h0
        | succ k ih =>
          rw [sat_all1] at hstep
          have hk := hstep (Sum.inr (Sum.inr k) : Car I)
          rw [sat_all1] at hk
          have hk' := hk (Sum.inr (Sum.inr (k + 1)) : Car I)
          rw [sat_imp] at hk'
          simp only [Sat, Term.val, Function.update_self, Function.update_of_ne h01] at hk'
          exact hk' ⟨ih, k, rfl, rfl⟩
      simp only [Sat, Term.val, Function.update_self] at hna ⊢
      rw [hna]
      exact all n) v0 (fun _ => ∅)
    rw [sat_all2] at h
    have hA := h (Set.range num)
    rw [sat_imp, sat_imp] at hA
    have h0 : Sat M (.mem (cn 0) 0) v0 (Function.update (fun _ => ∅) 0 (Set.range num)) := by
      simp only [Sat, Term.val, Function.update_self]
      exact ⟨0, rfl⟩
    have hstep : Sat M (all1 0 (all1 1 (imp (.conj (.mem x0 0) (.rel (.inl 1) x0 x1)) (.mem x1 0))))
        v0 (Function.update (fun _ => ∅) 0 (Set.range num)) := by
      rw [sat_all1]
      intro a
      rw [sat_all1]
      intro b
      rw [sat_imp]
      simp only [Sat, Term.val, Function.update_self, Function.update_of_ne h01]
      rintro ⟨⟨k, hk⟩, hr⟩
      refine ⟨k + 1, ?_⟩
      have huniq := tr (all1 1 (imp (.rel (.inl 1) (cn k) x1) (.eq x1 (cn (k + 1)))))
        (by simp [all1, imp, Ok, termOk]) (by
          intro v V
          rw [sat_all1]
          intro b
          rw [sat_imp]
          rintro ⟨j, hj1, hj2⟩
          change (Sum.inr (Sum.inr k) : Car I) = Sum.inr (Sum.inr j) at hj1
          cases hj1
          exact hj2) v0 (fun _ => ∅)
      rw [sat_all1] at huniq
      have hu := huniq b
      rw [sat_imp] at hu
      simp only [Sat, Term.val, Function.update_self] at hu
      rw [← hk] at hr
      exact (hu hr).symm
    have h3 := hA h0 hstep
    rw [sat_all1] at h3
    have h4 := h3 m
    rw [sat_imp] at h4
    simp only [Sat, Term.val, Function.update_self] at h4
    obtain ⟨n, hn⟩ := h4 hm
    exact ⟨n, hn.symm⟩
  have hfun : ∀ g : I → ℕ, ∃ n, e d (c (g ⁻¹' {n})) := by
    intro g
    have h := tr (all1 0 (imp (E x0 (cs Set.univ))
        (.ex1 1 (.conj (.rel (.inl 2) x1 x1) (.rel (.inr g) x0 x1)))))
        (by simp [all1, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rw [sat_imp]
      rintro ⟨x, Z, h1, _, _⟩
      refine ⟨(Sum.inr (Sum.inr (g x)) : Car I), ?_, ?_⟩
      · simp only [Sat, Term.val, Function.update_self]
        exact ⟨g x, rfl⟩
      · simp only [Sat, Term.val, Function.update_self, Function.update_of_ne h01]
        simp only [Term.val, Function.update_self] at h1
        exact ⟨x, h1, rfl⟩) v0 (fun _ => ∅)
    rw [sat_all1] at h
    have h' := h d
    rw [sat_imp] at h'
    simp only [Sat, Term.val, Function.update_self, Function.update_of_ne h01] at h'
    obtain ⟨m, hm1, hm2⟩ := h' duniv
    obtain ⟨n, rfl⟩ := hstd m hm1
    refine ⟨n, ?_⟩
    have hg := tr (all1 0 (imp (.rel (.inr g) x0 (cn n)) (E x0 (cs (g ⁻¹' {n})))))
        (by simp [all1, imp, Ok, termOk]) (by
      intro v V
      rw [sat_all1]
      intro a
      rw [sat_imp]
      rintro ⟨x, h1, h2⟩
      change (Sum.inr (Sum.inr n) : Car I) = Sum.inr (Sum.inr (g x)) at h2
      simp only [Sum.inr.injEq] at h2
      exact ⟨x, g ⁻¹' {n}, h1, rfl, h2.symm⟩) v0 (fun _ => ∅)
    rw [sat_all1] at hg
    have hg' := hg d
    rw [sat_imp] at hg'
    simp only [Sat, Term.val, Function.update_self] at hg'
    exact hg' hm2
  let U0 : Filter I :=
    { sets := {X | e d (c X)}
      univ_sets := duniv
      sets_of_superset := fun hX hXY => hmono _ _ hXY hX
      inter_sets := fun hX hY => hinter _ _ hX hY }
  have hU : ∀ X : Set I, Xᶜ ∉ U0 ↔ X ∈ U0 := by
    intro X
    constructor
    · intro h
      have := hcompl Xᶜ h
      rwa [compl_compl] at this
    · intro h h'
      have := hinter _ _ h h'
      rw [Set.inter_compl_self] at this
      exact hempty this
  let U : Ultrafilter I := Ultrafilter.ofComplNotMemIff U0 hU
  refine ⟨U, fun X hX => dF X hX, ?_⟩
  intro X hX
  classical
  let g : I → ℕ := fun i => if h : ∃ n, i ∉ X n then Nat.find h + 1 else 0
  obtain ⟨k, hk⟩ := hfun g
  change e d (c (⋂ n, X n))
  cases k with
  | zero =>
    refine hmono _ _ ?_ hk
    intro i hi
    rw [Set.mem_iInter]
    intro n
    by_contra hn
    have h : ∃ n, i ∉ X n := ⟨n, hn⟩
    simp [g, h] at hi
  | succ n =>
    exfalso
    have hsub : g ⁻¹' {n + 1} ⊆ (X n)ᶜ := by
      intro i hi
      by_cases h : ∃ n, i ∉ X n
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, g, dif_pos h,
          Nat.add_right_cancel_iff] at hi
        rw [← hi]
        exact Nat.find_spec h
      · simp [g, h] at hi
    have := hinter _ _ (hX n) (hmono _ _ hsub hk)
    rw [Set.inter_compl_self] at this
    exact hempty this

end OMA.P_mo_285766

theorem OMA.solution : type_of% @OMA.S_mo_285766.main := by
  intro κ hκ I F hne hF
  obtain ⟨M, hM⟩ := hκ _ _ (OMA.P_mo_285766.Th F) (OMA.P_mo_285766.small_sat κ F hF)
  exact OMA.P_mo_285766.finish F M hM
