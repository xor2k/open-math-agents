import OMAStatements.S_mo_361180

/-!
In the canonical form for the ordinary cube category, degeneracies delete unused coordinates
and faces insert constants (Grandis and Mauri, *Cubical sets and their site*, §4).
A pointer records each surviving input index or inserted Boolean constant.
-/

open OMA.S_mo_361180

/-- Constant vertices distinguish a constant from a projection, and a vertex with a single
`true` coordinate distinguishes two projections. -/
private lemma eq_of_readPointer_eq {m : ℕ} {a b : Bool ⊕ Fin m}
    (h : ∀ x : Fin m → Bool, readPointer x a = readPointer x b) : a = b := by
  cases a with
  | inl c =>
    cases b with
    | inl d => exact congrArg Sum.inl (h (fun _ => false))
    | inr j => exact ((Bool.eq_not_self c).mp (h (fun _ => !c))).elim
  | inr i =>
    cases b with
    | inl d => exact ((Bool.eq_not_self d).mp (h (fun _ => !d)).symm).elim
    | inr j =>
      apply congrArg Sum.inr
      simpa [readPointer] using h (fun k => decide (k = j))

private lemma evaluate_eq_projection_iff {m n : ℕ} {p : Bool ⊕ Fin n → Bool ⊕ Fin m}
    {j : Fin n} {i : Fin m} : (∀ x, evaluate p x j = x i) ↔ p (.inr j) = .inr i :=
  ⟨fun h => eq_of_readPointer_eq h, fun h x => congrArg (readPointer x) h⟩

private lemma ordinaryCubeMorphism_iff_existsUnique_pointer {m n : ℕ}
    (f : (Fin m → Bool) → (Fin n → Bool)) :
    ordinaryCubeMorphism f ↔
      ∃! p : Bool ⊕ Fin n → Bool ⊕ Fin m, orderedPointer p ∧ evaluate p = f := by
  constructor
  · intro hf
    have hcoord (j : Fin n) : ∃ a : Bool ⊕ Fin m, ∀ x, readPointer x a = f x j := by
      rcases hf.1 j with ⟨b, hb⟩ | ⟨i, hi⟩
      · exact ⟨.inl b, fun x => (hb x).symm⟩
      · exact ⟨.inr i, fun x => (hi x).symm⟩
    choose a ha using hcoord
    let p : Bool ⊕ Fin n → Bool ⊕ Fin m
      | .inl b => .inl b
      | .inr j => a j
    have hpf : evaluate p = f := by
      funext x j
      exact ha j x
    have hCube : ordinaryCubeMorphism (evaluate p) := hpf.symm ▸ hf
    have hp : orderedPointer p :=
      ⟨fun _ => rfl, fun j k i l hjk hj hk =>
        hCube.2 j k i l hjk (evaluate_eq_projection_iff.mpr hj)
          (evaluate_eq_projection_iff.mpr hk)⟩
    refine ⟨p, ⟨hp, hpf⟩, ?_⟩
    rintro q ⟨hq, hqf⟩
    funext a
    cases a with
    | inl b => exact (hq.1 b).trans (hp.1 b).symm
    | inr j =>
      apply eq_of_readPointer_eq
      intro x
      change evaluate q x j = evaluate p x j
      rw [hqf, hpf]
  · rintro ⟨p, ⟨hp, rfl⟩, -⟩
    constructor
    · intro j
      cases h : p (.inr j) with
      | inl b => exact Or.inl ⟨b, fun x => congrArg (readPointer x) h⟩
      | inr i => exact Or.inr ⟨i, evaluate_eq_projection_iff.mpr h⟩
    · intro j k i l hjk hj hk
      exact hp.2 j k i l hjk (evaluate_eq_projection_iff.mp hj)
        (evaluate_eq_projection_iff.mp hk)

theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n f
    exact ordinaryCubeMorphism_iff_existsUnique_pointer f
  · intro m n k p q hp hq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b
      exact (congrArg p (hq.1 b)).trans (hp.1 b)
    · have hindex (a : Bool ⊕ Fin n) (i : Fin m) (h : p a = .inr i) :
          ∃ j, a = .inr j ∧ p (.inr j) = .inr i := by
        cases a with
        | inl b =>
          rw [hp.1 b] at h
          cases h
        | inr j => exact ⟨j, rfl, h⟩
      intro j l i u hjl hji hlu
      obtain ⟨j', hj, hpj⟩ := hindex (q (.inr j)) i hji
      obtain ⟨l', hl, hpl⟩ := hindex (q (.inr l)) u hlu
      exact hp.2 j' l' i u (hq.2 j l j' l' hjl hj hl) hpj hpl
    · funext x j
      change readPointer x (p (q (.inr j))) = readPointer (evaluate p x) (q (.inr j))
      cases q (.inr j) with
      | inl b => exact congrArg (readPointer x) (hp.1 b)
      | inr i => rfl
  · intro n
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    intro j k i l hjk hj hk
    obtain rfl : j = i := Sum.inr.inj hj
    obtain rfl : k = l := Sum.inr.inj hk
    exact hjk
