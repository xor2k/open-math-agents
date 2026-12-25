import OMAStatements.S_mo_289745

/-!
# Proof for arithmetical hierarchy complexity of Pi^0_2 and Pi^0_3 decompositions

Source: https://mathoverflow.net/questions/289745
Credit: @Kay0k1
-/

open OMA.S_mo_289745

private lemma pi02_and_pi02 (Base : (ℕ → Prop) → Prop) (hB : BaseClosed Base)
    (P Q : ℕ → Prop) (hP : IsPi02 Base P) (hQ : IsPi02 Base Q) :
    IsPi02 Base (fun x => P x ∧ Q x) := by
  rcases hP with ⟨R, hR, hPR⟩
  rcases hQ with ⟨S, hS, hQS⟩
  refine ⟨fun x a b =>
    if a % 2 = 0 then R x (a / 2) b else S x (a / 2) b, ?_, ?_⟩
  · intro x a
    by_cases h : a % 2 = 0
    · simpa [h] using hR x (a / 2)
    · simpa [h] using hS x (a / 2)
  · intro x
    dsimp only
    rw [hPR x, hQS x]
    constructor
    · rintro ⟨hp, hq⟩ a
      by_cases h : a % 2 = 0
      · obtain ⟨b, hb⟩ := hp (a / 2)
        exact ⟨b, by simpa [h] using hb⟩
      · obtain ⟨b, hb⟩ := hq (a / 2)
        exact ⟨b, by simpa [h] using hb⟩
    · intro h
      refine ⟨?_, ?_⟩
      · intro a
        have ha := h (2 * a)
        have hmod : (2 * a) % 2 = 0 := by omega
        have hdiv : (2 * a) / 2 = a := by omega
        simpa [hmod, hdiv] using ha
      · intro a
        have ha := h (2 * a + 1)
        have hmod : ¬ (2 * a + 1) % 2 = 0 := by omega
        have hdiv : (2 * a + 1) / 2 = a := by omega
        simpa [hmod, hdiv] using ha

private lemma pi03_and_pi03 (Base : (ℕ → Prop) → Prop) (hB : BaseClosed Base)
    (P Q : ℕ → Prop) (hP : IsPi03 Base P) (hQ : IsPi03 Base Q) :
    IsPi03 Base (fun x => P x ∧ Q x) := by
  rcases hP with ⟨R, hR, hPR⟩
  rcases hQ with ⟨S, hS, hQS⟩
  refine ⟨fun x a b c =>
    if a % 2 = 0 then R x (a / 2) b c else S x (a / 2) b c, ?_, ?_⟩
  · intro x a b
    by_cases h : a % 2 = 0
    · simpa [h] using hR x (a / 2) b
    · simpa [h] using hS x (a / 2) b
  · intro x
    dsimp only
    rw [hPR x, hQS x]
    constructor
    · rintro ⟨hp, hq⟩ a
      by_cases h : a % 2 = 0
      · obtain ⟨b, hb⟩ := hp (a / 2)
        exact ⟨b, fun c => by simpa [h] using hb c⟩
      · obtain ⟨b, hb⟩ := hq (a / 2)
        exact ⟨b, fun c => by simpa [h] using hb c⟩
    · intro h
      refine ⟨?_, ?_⟩
      · intro a
        have ha := h (2 * a)
        have hmod : (2 * a) % 2 = 0 := by omega
        have hdiv : (2 * a) / 2 = a := by omega
        simpa [hmod, hdiv] using ha
      · intro a
        have ha := h (2 * a + 1)
        have hmod : ¬ (2 * a + 1) % 2 = 0 := by omega
        have hdiv : (2 * a + 1) / 2 = a := by omega
        simpa [hmod, hdiv] using ha

private lemma pi02_to_pi03 (Base : (ℕ → Prop) → Prop) (hB : BaseClosed Base) (P : ℕ → Prop)
    (hP : IsPi02 Base P) : IsPi03 Base P := by
  rcases hP with ⟨R, hR, hPR⟩
  refine ⟨fun x a b _ => R x a b, ?_, ?_⟩
  · intro x a b
    exact hB.2.2.2 (R x a) (hR x a) (fun _ => b)
  · intro x
    rw [hPR x]
    constructor
    · intro h a
      obtain ⟨b, hb⟩ := h a
      exact ⟨b, fun _ => hb⟩
    · intro h a
      obtain ⟨b, hb⟩ := h a
      exact ⟨b, hb 0⟩

theorem OMA.solution : type_of% @OMA.S_mo_289745.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Inclusions: Pi02 ⊆ Pi03 and Sigma02 ⊆ Pi03
    intro Base hB
    constructor
    · exact pi02_to_pi03 Base hB
    · intro P ⟨R, hR, hPR⟩
      refine ⟨fun x _ b c => R x b c, fun x _ b => hR x b, ?_⟩
      intro x
      rw [hPR x]
      exact ⟨fun h _ => h, fun h => h 0⟩
  · -- (2) Closure of Pi02 and Pi03 under conjunction
    intro Base hB
    exact ⟨pi02_and_pi02 Base hB, pi03_and_pi03 Base hB⟩
  · -- (3) Pi03 ∧ Pi02 is Pi03
    intro Base hB P Q hP hQ
    exact pi03_and_pi03 Base hB P Q hP (pi02_to_pi03 Base hB Q hQ)
  · -- (4) Exact negation duality
    intro Base hB P
    constructor
    · rintro ⟨R, hR, hPR⟩
      refine ⟨fun x a b => ¬ R x a b, fun x a => hB.1 _ (hR x a), ?_⟩
      intro x
      dsimp only
      rw [hPR x]
      push_neg
      rfl
    · rintro ⟨R, hR, hPR⟩
      refine ⟨fun x a b => ¬ R x a b, fun x a => hB.1 _ (hR x a), ?_⟩
      intro x
      have hneg := not_congr (hPR x)
      dsimp only at hneg ⊢
      push_neg at hneg
      simpa using hneg
  · -- (5) Unconditional universal-predicate diagonal separation
    intro C U huniv hdiag
    obtain ⟨e, he⟩ := huniv _ hdiag
    have hself : ¬ U e e ↔ U e e := he e
    tauto
