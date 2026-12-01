import OMAStatements.S_arxiv_2110_04225

open OMA.S_arxiv_2110_04225

private theorem admissible_repeat_iff {r x y : ℤ} (hx : 0 ≤ x) :
    Admissible r x y y ↔
      x % 2 = 0 ∧ (x ≤ 2 * y ∧ 2 * y ≤ 2 * (r - 2) - x) := by
  unfold Admissible
  constructor
  · rintro ⟨_, htriangle, _, hparity, hlevel⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hparity, htriangle, hlevel⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem admissible_pair_iff {r a b x y : ℤ}
    (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hx : Admissible r b x x) (hy : Admissible r b y y) :
    (Admissible r a x y ∧ Admissible r b x y) ↔
      (x % 2 = y % 2 ∧ ColorBounds r a b x y) := by
  obtain ⟨_, hxLower, _, _, hxUpper⟩ := hx
  obtain ⟨_, hyLower, _, _, hyUpper⟩ := hy
  unfold Admissible ColorBounds
  constructor
  · rintro ⟨⟨hay, haLower, hax, hparity, haUpper⟩, ⟨hby, _, hbx, _, _⟩⟩
    exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, hay⟩, ⟨by omega, hby⟩⟩
  · rintro ⟨hparity, _, ⟨haLower, haUpper⟩, ⟨hax, hay⟩, ⟨hbx, hby⟩⟩
    constructor
    · exact ⟨hay, by omega, by omega, by omega, by omega⟩
    -- Averaging the endpoint bounds gives the bounds on x + y for the b-triple.
    · exact ⟨hby, by omega, by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_04225.main := by
  intro r _ g _ a b c ha hb _
  constructor
  · rintro ⟨habb, haWrap, hbLast, hbWrap, haSteps, hbRepeats, hbSteps⟩
    obtain ⟨haEven, habBound⟩ := (admissible_repeat_iff ha.1).mp habb
    have hbEven := ((admissible_repeat_iff hb.1).mp hbLast).1
    have hRepeat (i : ℕ) (hi : i ≤ g) : Admissible r b (c i) (c i) := by
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact hbRepeats i hlt
      · exact hbLast
    have hStep (i : ℕ) (hi : i < g) :=
      (admissible_pair_iff haEven hbEven
        (hRepeat i (Nat.le_of_lt hi)) (hRepeat (i + 1) hi)).mp
        ⟨haSteps i hi, hbSteps i hi⟩
    have hSame : ∀ i ≤ g, c i % 2 = c 0 % 2 := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        exact (hStep i hi).1.symm.trans (ih (Nat.le_of_lt hi))
    have hParity : (∀ i ≤ g, c i % 2 = 0) ∨ (∀ i ≤ g, c i % 2 = 1) := by
      have hzero : c 0 % 2 = 0 ∨ c 0 % 2 = 1 := by omega
      rcases hzero with h | h
      · exact Or.inl fun i hi => (hSame i hi).trans h
      · exact Or.inr fun i hi => (hSame i hi).trans h
    have hWrap := (admissible_pair_iff haEven hbEven hbLast
      (hRepeat 0 (Nat.zero_le g))).mp ⟨haWrap, hbWrap⟩
    exact ⟨haEven, hbEven, hParity, habBound, fun i hi => (hStep i hi).2, hWrap.2⟩
  · rintro ⟨haEven, hbEven, hParity, habBound, hSteps, hWrap⟩
    have hRepeat (i : ℕ) (hi : i ≤ g) : Admissible r b (c i) (c i) := by
      apply (admissible_repeat_iff hb.1).mpr
      refine ⟨hbEven, ?_⟩
      cases i with
      | zero => exact hWrap.1
      | succ i => exact (hSteps i hi).1
    have hSame (i j : ℕ) (hi : i ≤ g) (hj : j ≤ g) : c i % 2 = c j % 2 := by
      rcases hParity with h | h <;> exact (h i hi).trans (h j hj).symm
    have hPair (i j : ℕ) (hi : i ≤ g) (hj : j ≤ g)
        (hBounds : ColorBounds r a b (c i) (c j)) :
        Admissible r a (c i) (c j) ∧ Admissible r b (c i) (c j) :=
      (admissible_pair_iff haEven hbEven (hRepeat i hi) (hRepeat j hj)).mpr
        ⟨hSame i j hi hj, hBounds⟩
    have hWrapPair := hPair g 0 le_rfl (Nat.zero_le g) hWrap
    have hStep (i : ℕ) (hi : i < g) :=
      hPair i (i + 1) (Nat.le_of_lt hi) hi (hSteps i hi)
    exact ⟨(admissible_repeat_iff ha.1).mpr ⟨haEven, habBound⟩,
      hWrapPair.1, hRepeat g le_rfl, hWrapPair.2, fun i hi => (hStep i hi).1,
      fun i hi => hRepeat i (Nat.le_of_lt hi), fun i hi => (hStep i hi).2⟩
