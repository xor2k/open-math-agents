import OMAStatements.S_mo_507062

open OMA.S_mo_507062

namespace MO507062

def normals : Fin 4 → P := ![(-1, 0), (0, -1), (0, 1), (1, 1)]

def bounds (t r : ℝ) : Fin 4 → ℝ := ![0, 0, t, r]

def horizontalSegment : Set P := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0}

def witnesses : Fin 4 → P := ![(-1, 0), (0, -1), (0, 2), (3, 0)]

lemma mem_polygon (p : P) (t r : ℝ) :
    p ∈ poly normals (bounds t r) ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ t ∧ p.1 + p.2 ≤ r := by
  change (∀ i, dot (normals i) p ≤ bounds t r i) ↔ _
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (Fin.succ (0 : Fin 3))
    have h2 := h (Fin.succ (Fin.succ (0 : Fin 2)))
    have h3 := h (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))
    change (-1 : ℝ) * p.1 + 0 * p.2 ≤ 0 at h0
    change 0 * p.1 + (-1 : ℝ) * p.2 ≤ 0 at h1
    change 0 * p.1 + 1 * p.2 ≤ t at h2
    change 1 * p.1 + 1 * p.2 ≤ r at h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> norm_num [normals, bounds, dot] <;> linarith

lemma interior : ∃ p, ∀ i, dot (normals i) p < bounds 1 2 i := by
  refine ⟨(1 / 2, 1 / 2), ?_⟩
  intro i
  fin_cases i <;> norm_num [normals, bounds, dot]

lemma irredundant :
    ∀ i, ∃ p, bounds 1 2 i < dot (normals i) p ∧
      ∀ j, j ≠ i → dot (normals j) p ≤ bounds 1 2 j := by
  intro i
  refine ⟨witnesses i, ?_, ?_⟩
  · fin_cases i <;> norm_num [witnesses, normals, bounds, dot]
  · intro j hji
    fin_cases i <;> fin_cases j <;> norm_num [witnesses, normals, bounds, dot] at *

lemma bounded : ∃ R : ℝ, ∀ p ∈ poly normals (bounds 1 2), |p.1| ≤ R ∧ |p.2| ≤ R := by
  refine ⟨2, ?_⟩
  intro p hp
  rcases (mem_polygon p 1 2).mp hp with ⟨h0, h1, h2, h3⟩
  rw [abs_of_nonneg h0, abs_of_nonneg h1]
  exact ⟨by linarith, by linarith⟩

lemma original_decomposition : decom (poly normals (bounds 1 2)) horizontalSegment := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    rcases (mem_polygon p 1 2).mp hp with ⟨h0, h1, h2, h3⟩
    let a := min p.1 1
    have ha0 : 0 ≤ a := le_min h0 (by norm_num)
    have ha1 : a ≤ 1 := min_le_right _ _
    have hap : a ≤ p.1 := min_le_left _ _
    have hres : p.1 - a + p.2 ≤ 1 := by
      dsimp [a]
      rcases le_total p.1 1 with hp1 | hp1
      · rw [min_eq_left hp1]
        linarith
      · rw [min_eq_right hp1]
        linarith
    refine ⟨(a, 0), ⟨ha0, ha1, rfl⟩, (p.1 - a, p.2), ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨hy0, hy1, hy2⟩
      apply (mem_polygon _ _ _).mpr
      change 0 ≤ p.1 - a + y.1 ∧ 0 ≤ p.2 + y.2 ∧ p.2 + y.2 ≤ 1 ∧
        p.1 - a + y.1 + (p.2 + y.2) ≤ 2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · apply Prod.ext
      · change p.1 = a + (p.1 - a)
        ring
      · change p.2 = 0 + p.2
        ring
  · rintro ⟨x, hx, q, hq, rfl⟩
    simpa only [add_comm q x] using hq x hx

end MO507062

open MO507062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro h
  obtain ⟨ε, hε, h⟩ :=
    h 4 normals (bounds 1 2) horizontalSegment interior irredundant bounded original_decomposition
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let s : Fin 4 → ℝ := ![δ, δ, δ, δ / 4]
  have hs : ∀ i, 0 < s i ∧ s i < ε := by
    intro i
    fin_cases i <;> simp [s, hδ, hδε]
    linarith
  have heq : (fun i => bounds 1 2 i * (1 + s i)) = bounds (1 + δ) (2 * (1 + δ / 4)) := by
    funext i
    fin_cases i <;> simp [bounds, s]
  have hd := h s hs
  rw [heq] at hd
  let p : P := (0, 1 + δ)
  have hp : p ∈ poly normals (bounds (1 + δ) (2 * (1 + δ / 4))) := by
    apply (mem_polygon _ _ _).mpr
    dsimp [p]
    exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  unfold decom at hd
  rw [hd] at hp
  rcases hp with ⟨x, hx, q, hq, he⟩
  have hxy : x.2 = 0 := hx.2.2
  have hqy : q.2 = 1 + δ := by
    have hh := congrArg Prod.snd he
    change 1 + δ = x.2 + q.2 at hh
    linarith
  have hzero : (0, 0) ∈ horizontalSegment := by norm_num [horizontalSegment]
  have hone : (1, 0) ∈ horizontalSegment := by norm_num [horizontalSegment]
  have hz := (mem_polygon _ _ _).mp (hq (0, 0) hzero)
  have ho := (mem_polygon _ _ _).mp (hq (1, 0) hone)
  have hq0 : 0 ≤ q.1 + 0 := hz.1
  have hq1 : q.1 + 1 + (q.2 + 0) ≤ 2 * (1 + δ / 4) := ho.2.2.2
  linarith
