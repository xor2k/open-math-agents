import OMAStatements.S_oeis_a157795

open OMA.S_oeis_a157795
open Filter Finset

namespace A157795Proof

private lemma in_square {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) :
    S ⊆ range (n + 1) ×ˢ range (n + 1) := by
  rintro ⟨x, y⟩ hp
  have hm := h.1 (x, y) hp
  simp only [Finset.mem_product, mem_range]
  omega

private lemma bounded (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k} := by
  use (range (n + 1) ×ˢ range (n + 1)).card
  rintro k ⟨S, h, rfl⟩
  exact card_le_card (in_square h)

private lemma max_attained (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = maximum n := by
  apply Nat.sSup_mem _ (bounded n)
  exact ⟨0, ∅, by simp [Admissible]⟩

private lemma le_max {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) :
    S.card ≤ maximum n :=
  le_csSup (bounded n) ⟨S, h, rfl⟩

private lemma small : maximum 2 = 4 := by
  have lower : 4 ≤ maximum 2 := by
    let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (1, 1), (0, 2)}
    have hs : Admissible 2 S := by
      constructor
      · intro p hp
        simp [S] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide
      · intro x y r hr h₁ h₂ h₃
        simp [S, Prod.mk.injEq] at h₁ h₂ h₃
        omega
    exact le_max hs
  obtain ⟨S, hs, hcard⟩ := max_attained 2
  let T : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)}
  have sub : S ⊆ T := by
    rintro ⟨x, y⟩ hp
    have h := hs.1 (x, y) hp
    simp [T, Prod.mk.injEq]
    exact (by omega : x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 ∨
      x = 2 ∧ y = 0 ∨ x = 1 ∧ y = 1 ∨ x = 0 ∧ y = 2)
  apply le_antisymm _ lower
  by_contra! h
  have ht : T.card = 6 := by decide
  have hdiff : (T \ S).card ≤ 1 := by
    rw [card_sdiff, inter_eq_left.mpr sub, ht, hcard]
    omega
  have same {p q : ℕ × ℕ} (hp : p ∈ T) (hq : q ∈ T) (hnp : p ∉ S) (hnq : q ∉ S) :
      p = q := card_le_one.mp hdiff p (mem_sdiff.mpr ⟨hp, hnp⟩) q (mem_sdiff.mpr ⟨hq, hnq⟩)
  have corners0 : ¬ ((0, 0) ∈ S ∧ (1, 0) ∈ S ∧ (0, 1) ∈ S) :=
    fun h => hs.2 0 0 1 (by decide) h.1 h.2.1 h.2.2
  have corners1 : ¬ ((1, 0) ∈ S ∧ (2, 0) ∈ S ∧ (1, 1) ∈ S) :=
    fun h => hs.2 1 0 1 (by decide) h.1 h.2.1 h.2.2
  have corners2 : ¬ ((0, 0) ∈ S ∧ (2, 0) ∈ S ∧ (0, 2) ∈ S) :=
    fun h => hs.2 0 0 2 (by decide) h.1 h.2.1 h.2.2
  have forced (p q : ℕ × ℕ) (hp : p ∈ T) (hq : q ∈ T)
      (hne : p ≠ q) (hn : p ∉ S) : q ∈ S := by
    by_contra hnq
    exact hne (same hp hq hn hnq)
  by_cases h0 : (0, 0) ∈ S
  · by_cases h1 : (1, 0) ∈ S
    · have h2 : (0, 1) ∉ S := fun h2 => corners0 ⟨h0, h1, h2⟩
      exact corners2 ⟨h0,
        forced (0, 1) (2, 0) (by decide) (by decide) (by decide) h2,
        forced (0, 1) (0, 2) (by decide) (by decide) (by decide) h2⟩
    · exact corners2 ⟨h0,
        forced (1, 0) (2, 0) (by decide) (by decide) (by decide) h1,
        forced (1, 0) (0, 2) (by decide) (by decide) (by decide) h1⟩
  · exact corners1 ⟨
      forced (0, 0) (1, 0) (by decide) (by decide) (by decide) h0,
      forced (0, 0) (2, 0) (by decide) (by decide) (by decide) h0,
      forced (0, 0) (1, 1) (by decide) (by decide) (by decide) h0⟩

private def pairSum (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1.1 + p.2.1, p.1.2 + p.2.2)

private def pairFiber (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (S ×ˢ S).filter (fun p => pairSum p = c)

private def slice (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (pairFiber S c).image Prod.fst

private lemma mem_slice {S : Finset (ℕ × ℕ)} {c p : ℕ × ℕ} :
    p ∈ slice S c ↔ p ∈ S ∧ ∃ q ∈ S, pairSum (p, q) = c := by
  simp only [slice, pairFiber, mem_image, mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨q, r⟩, ⟨⟨hq, hr⟩, hc⟩, rfl⟩
    exact ⟨hq, r, hr, hc⟩
  · rintro ⟨hp, q, hq, hc⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, hc⟩, rfl⟩

private lemma card_slice (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    (slice S c).card = (pairFiber S c).card := by
  apply card_image_of_injOn
  rintro ⟨p, q⟩ hp ⟨r, s⟩ hr (h : p = r)
  subst r
  have hq := (mem_filter.mp (show (p, q) ∈ pairFiber S c from hp)).2
  have hs := (mem_filter.mp (show (p, s) ∈ pairFiber S c from hr)).2
  have he := hq.trans hs.symm
  simp only [pairSum, Prod.mk.injEq, Nat.add_left_cancel_iff] at he
  rw [Prod.ext he.1 he.2]

private lemma cornerFree_slice {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : Admissible n S)
    (c : ℕ × ℕ) : IsCornerFree (slice S c : Set (ℕ × ℕ)) := by
  intro x y u v hc
  rcases hc with ⟨hxy, hxv, huy, he⟩
  obtain ⟨h₀, ⟨a, b⟩, hab, e₀⟩ := mem_slice.mp (show (x, y) ∈ slice S c from hxy)
  obtain ⟨h₁, ⟨d, e⟩, hde, e₁⟩ := mem_slice.mp (show (x, v) ∈ slice S c from hxv)
  obtain ⟨h₂, ⟨f, g⟩, hfg, e₂⟩ := mem_slice.mp (show (u, y) ∈ slice S c from huy)
  rcases lt_trichotomy x u with hl | hl | hl
  · exfalso
    apply hS.2 x y (u - x) (by omega) h₀
    · rwa [show x + (u - x) = u by omega]
    · rwa [show y + (u - x) = v by omega]
  · exact hl
  · exfalso
    have e₁' := e₀.trans e₁.symm
    have e₂' := e₀.trans e₂.symm
    simp only [pairSum, Prod.mk.injEq] at e₁' e₂'
    obtain ⟨ea, eb⟩ := e₁'
    obtain ⟨ec, ed⟩ := e₂'
    apply hS.2 a b (x - u) (by omega) hab
    · rwa [show a + (x - u) = f by omega, show b = g by omega]
    · rwa [show b + (x - u) = e by omega, show a = d by omega]

private lemma density :
    Tendsto (fun n : ℕ => (maximum n : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans_le (by positivity)
  intro δ hδ
  let ε : ℝ := δ ^ 2 / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine eventually_atTop.mpr ⟨cornersTheoremBound (ε / 9), ?_⟩
  intro n hn
  obtain ⟨S, hS, hcard⟩ := max_attained n
  let U := range (2 * n + 1) ×ˢ range (2 * n + 1)
  have maps : Set.MapsTo pairSum ((S ×ˢ S : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Set ((ℕ × ℕ) × (ℕ × ℕ))) U := by
    rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ hp
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (show ((x, y), (u, v)) ∈ S ×ˢ S from hp)
    have h₁ := hS.1 (x, y) hp
    have h₂ := hS.1 (u, v) hq
    change pairSum ((x, y), (u, v)) ∈ U
    simp only [U, pairSum, Finset.mem_product, mem_range]
    omega
  have bound (c : ℕ × ℕ) : ((pairFiber S c).card : ℝ) ≤ ε * ((n : ℝ) + 1) ^ 2 := by
    rw [← card_slice]
    apply le_of_lt
    by_contra! hc
    have sub : slice S c ⊆ range (n + 1) ×ˢ range (n + 1) :=
      fun p hp => in_square hS (mem_slice.mp hp).1
    have hh : ε * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((slice S c).card : ℝ) := by
      simpa using hc
    exact (corners_theorem_nat hε (by omega) _ sub hh) (cornerFree_slice hS c)
  have hsum : (S.card : ℝ) ^ 2 = ∑ c ∈ U, ((pairFiber S c).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise maps
    rw [card_product, ← pow_two] at h
    exact_mod_cast h
  have hle : (S.card : ℝ) ^ 2 ≤ ((2 * (n : ℝ) + 1) ^ 2) * (ε * ((n : ℝ) + 1) ^ 2) := by
    rw [hsum]
    calc
      _ ≤ ∑ _c ∈ U, ε * ((n : ℝ) + 1) ^ 2 := sum_le_sum fun c _ => bound c
      _ = _ := by simp [U, pow_two]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : (2 * (n : ℝ) + 1) ^ 2 < (2 * ((n : ℝ) + 1)) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by positivity)
    decide
  have hsq : (S.card : ℝ) ^ 2 < (δ * ((n : ℝ) + 1) ^ 2) ^ 2 := by
    calc
      _ ≤ _ := hle
      _ < (2 * ((n : ℝ) + 1)) ^ 2 * (ε * ((n : ℝ) + 1) ^ 2) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      _ = _ := by dsimp [ε]; ring
  apply (div_lt_iff₀ (sq_pos_of_pos hpos)).2
  rw [← hcard]
  by_contra! h
  exact hsq.not_ge (pow_le_pow_left₀ (by positivity) h 2)

private def gridPoint (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 2 * m - 2 * p.2, p.2)

private lemma grid_bound {m n : ℕ} (hmn : 3 * m ≤ n) :
    rothNumberNat m * m ≤ maximum n := by
  obtain ⟨A, hA, hcard, hfree⟩ := rothNumberNat_spec m
  let S := (A ×ˢ range m).image (gridPoint m)
  have fval {p : ℕ × ℕ} (hp : p ∈ A ×ˢ range m) :
      (gridPoint m p).1 + 2 * (gridPoint m p).2 = p.1 + 2 * m := by
    have hy := mem_range.mp (Finset.mem_product.mp hp).2
    dsimp [gridPoint]
    omega
  have recover {x y : ℕ} (hp : (x, y) ∈ S) :
      ∃ a ∈ A, x + 2 * y = a + 2 * m := by
    obtain ⟨p, hp, he⟩ := mem_image.mp hp
    refine ⟨p.1, (Finset.mem_product.mp hp).1, ?_⟩
    simpa only [he] using fval hp
  have admissible : Admissible n S := by
    constructor
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      have ha := mem_range.mp (hA (Finset.mem_product.mp hp).1)
      have hh := fval hp
      omega
    · intro x y r hr h₀ h₁ h₂
      obtain ⟨a, ha, ea⟩ := recover h₀
      obtain ⟨b, hb, eb⟩ := recover h₁
      obtain ⟨c, hc, ec⟩ := recover h₂
      have hab := hfree ha hb hc (by omega)
      omega
  have eqcard : S.card = rothNumberNat m * m := by
    have heq : S.card = (A ×ˢ range m).card := by
      apply card_image_of_injOn
      intro p hp q hq h
      have h₁ := fval hp
      have h₂ := fval hq
      have hy := congrArg (fun z : ℕ × ℕ => z.2) h
      change p.2 = q.2 at hy
      rw [h] at h₁
      exact Prod.ext (by omega) hy
    simpa [card_product, hcard] using heq
  rw [← eqcard]
  exact le_max admissible

private lemma growth (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (2 - ε) ≤ (maximum n : ℝ) := by
  let K := max ((8 / ε) ^ 2) (4 * Real.log 4 / ε)
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp K)
  refine ⟨max 12 N, ?_⟩
  intro n hn
  have hn₁ : 12 ≤ n := (le_max_left 12 N).trans hn
  have hn₂ : N ≤ n := (le_max_right 12 N).trans hn
  let m := n / 3
  have hm₁ : 0 < m := by dsimp [m]; omega
  have hm₂ : m ≤ n := by dsimp [m]; omega
  have hm₃ : n ≤ m * 4 := by dsimp [m]; omega
  have hm₄ : 3 * m ≤ n := by dsimp [m]; omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm₁
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK : K ≤ Real.log (n : ℝ) := by
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
    have hh := Real.log_le_log (Real.exp_pos K) (hN.trans hcast)
    simpa only [Real.log_exp] using hh
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    (sq_nonneg (8 / ε)).trans ((le_max_left _ _).trans hK)
  have hlog : Real.log (n : ℝ) ≤ Real.log (m : ℝ) + Real.log 4 := by
    rw [← Real.log_mul hmpos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    exact Real.log_le_log hnpos (by exact_mod_cast hm₃)
  have hlog₄ : 4 * Real.log 4 ≤ ε * Real.log (n : ℝ) := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hK)
    simpa only [mul_comm] using hh
  have hsqrt : 8 / ε ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hh := Real.sqrt_le_sqrt ((le_max_left _ _).trans hK)
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 / ε)] at hh
  have hε₈ : ε * (8 / ε) = 8 := by field_simp
  have hmul : 8 * Real.sqrt (Real.log (n : ℝ)) ≤ ε * Real.log (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hε.le)
      (Real.sqrt_nonneg (Real.log (n : ℝ)))
    rwa [hε₈, mul_assoc, ← pow_two, Real.sq_sqrt hlogn] at hh
  have hroot : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hmpos (by exact_mod_cast hm₂))
  calc
    (n : ℝ) ^ (2 - ε) ≤
        Real.exp (Real.log (m : ℝ) + Real.log (m : ℝ) + -4 * Real.sqrt (Real.log (m : ℝ))) := by
      rw [Real.rpow_def_of_pos hnpos]
      apply Real.exp_le_exp.mpr
      linarith
    _ = (m : ℝ) * ((m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ)))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hmpos, mul_assoc]
    _ ≤ (m : ℝ) * (rothNumberNat m : ℝ) :=
      mul_le_mul_of_nonneg_left Behrend.roth_lower_bound hmpos.le
    _ ≤ (maximum n : ℝ) := by
      rw [mul_comm]
      exact_mod_cast grid_bound hm₄

end A157795Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a157795.main := by
  exact ⟨A157795Proof.small, A157795Proof.density, A157795Proof.growth⟩
