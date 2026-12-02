import OMAStatements.S_oeis_a239067

namespace OMA.A239067Proof

open OMA.S_oeis_a239067

private def gapTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 16).flatMap fun a =>
    (List.range 16).flatMap fun b =>
      (List.range 16).flatMap fun c =>
        if c ≤ b ∧ b ≤ a ∧ a % 2 = b % 2 ∧ b % 2 = c % 2 then [(a, b, c)] else []

private def moments (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2, t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4)

-- The second and fourth moments distinguish descending triples of one parity in [0, 15].
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem moments_nodup : (gapTriples.map moments).Nodup := by decide

private def gaps (x : Fin 6 → ℕ) : ℕ × ℕ × ℕ :=
  (x 5 - x 0, x 4 - x 1, x 3 - x 2)

private theorem gaps_mem (x : Fin 6 → ℕ) (hx : Monotone x) (hpos : 0 < x 0)
    (hmax : x 5 < 17) {s : ℕ} (h05 : x 0 + x 5 = s) (h14 : x 1 + x 4 = s)
    (h23 : x 2 + x 3 = s) : gaps x ∈ gapTriples := by
  have h01 : x 0 ≤ x 1 := hx (by decide)
  have h12 : x 1 ≤ x 2 := hx (by decide)
  have h23le : x 2 ≤ x 3 := hx (by decide)
  have h34 : x 3 ≤ x 4 := hx (by decide)
  have h45 : x 4 ≤ x 5 := hx (by decide)
  have hab : x 4 - x 1 ≤ x 5 - x 0 := by omega
  have hbc : x 3 - x 2 ≤ x 4 - x 1 := by omega
  have hpab : (x 5 - x 0) % 2 = (x 4 - x 1) % 2 := by omega
  have hpbc : (x 4 - x 1) % 2 = (x 3 - x 2) % 2 := by omega
  unfold gaps gapTriples
  rw [List.mem_flatMap]
  refine ⟨x 5 - x 0, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨x 4 - x 1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨x 3 - x 2, List.mem_range.mpr (by omega), ?_⟩
  simp [hab, hbc, hpab, hpbc]

private theorem pairMoments {a b s : ℕ} (h : a ≤ b) (hs : a + b = s) :
    2 * (a ^ 2 + b ^ 2) = s ^ 2 + (b - a) ^ 2 ∧
    8 * (a ^ 4 + b ^ 4) = s ^ 4 + 6 * s ^ 2 * (b - a) ^ 2 + (b - a) ^ 4 := by
  subst s
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  constructor <;> ring

private theorem tupleMoments (x : Fin 6 → ℕ) (hx : Monotone x) {s : ℕ}
    (h05 : x 0 + x 5 = s) (h14 : x 1 + x 4 = s) (h23 : x 2 + x 3 = s) :
    2 * psum 2 x = 3 * s ^ 2 + (moments (gaps x)).1 ∧
    8 * psum 4 x = 3 * s ^ 4 + 6 * s ^ 2 * (moments (gaps x)).1 +
      (moments (gaps x)).2 := by
  obtain ⟨h05sq, h05four⟩ := pairMoments (hx (by decide : (0 : Fin 6) ≤ 5)) h05
  obtain ⟨h14sq, h14four⟩ := pairMoments (hx (by decide : (1 : Fin 6) ≤ 4)) h14
  obtain ⟨h23sq, h23four⟩ := pairMoments (hx (by decide : (2 : Fin 6) ≤ 3)) h23
  dsimp only [moments, gaps, psum]
  constructor
  · omega
  · simp only [Nat.mul_add]
    omega

private theorem eq_of_gaps_eq {x y : Fin 6 → ℕ} (hx : Monotone x) (hy : Monotone y)
    (h05 : x 0 + x 5 = y 0 + y 5) (h14 : x 1 + x 4 = y 1 + y 4)
    (h23 : x 2 + x 3 = y 2 + y 3) (hg : gaps x = gaps y) : x = y := by
  have hx05 : x 0 ≤ x 5 := hx (by decide)
  have hx14 : x 1 ≤ x 4 := hx (by decide)
  have hx23 : x 2 ≤ x 3 := hx (by decide)
  have hy05 : y 0 ≤ y 5 := hy (by decide)
  have hy14 : y 1 ≤ y 4 := hy (by decide)
  have hy23 : y 2 ≤ y 3 := hy (by decide)
  simp only [gaps, Prod.mk.injEq] at hg
  obtain ⟨hg05, hg14, hg23⟩ := hg
  have indices : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  funext i
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.A239067Proof

open OMA.S_oeis_a239067 OMA.A239067Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a239067.main := by
  intro x y hgrade hsym
  obtain ⟨hx, hy, hxpos, hypos, hne, _, hsq, _, hfour, _⟩ := hgrade
  obtain ⟨hx14, hx23, hy14, hy23, hxy⟩ := hsym
  by_contra! h
  obtain ⟨hxmax, hymax⟩ := h
  have hxmem := gaps_mem x hx (hxpos 0) hxmax rfl hx14.symm (hx14.trans hx23).symm
  have hymem := gaps_mem y hy (hypos 0) hymax hxy.symm (hxy.trans hy14).symm
    (hxy.trans (hy14.trans hy23)).symm
  obtain ⟨hxsq, hxfour⟩ := tupleMoments x hx rfl hx14.symm (hx14.trans hx23).symm
  obtain ⟨hysq, hyfour⟩ := tupleMoments y hy hxy.symm (hxy.trans hy14).symm
    (hxy.trans (hy14.trans hy23)).symm
  have hgapSq : (moments (gaps x)).1 = (moments (gaps y)).1 := by omega
  have hgapFour : (moments (gaps x)).2 = (moments (gaps y)).2 := by
    rw [hgapSq] at hxfour
    omega
  have hg := List.inj_on_of_nodup_map moments_nodup hxmem hymem (Prod.ext hgapSq hgapFour)
  exact hne (eq_of_gaps_eq hx hy hxy (hx14.symm.trans (hxy.trans hy14))
    ((hx14.trans hx23).symm.trans (hxy.trans (hy14.trans hy23))) hg)
