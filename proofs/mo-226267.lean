import OMAStatements.S_mo_226267
import Mathlib

open OMA.S_mo_226267 Finset

namespace CoverProof

lemma sf {n : ℕ} (f : Fin n → ℕ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma bounds (c : MultisectionCover) :
    (∀ i, c.mult i ∣ c.d) ∧ orbifoldDefect c ≤ 2 * c.d - 2 := by
  constructor
  · intro i
    rw [← c.hram_sum i, sf]
    exact dvd_sum fun j _ => c.hram_dvd i j
  refine le_trans ?_ c.hRH
  unfold orbifoldDefect
  rw [sf, sf]
  apply sum_le_sum
  intro i _
  have hm := c.hmult i
  have hs := c.hram_sum i
  rw [sf] at hs
  have hn : c.fiberSize i ≤ c.d / c.mult i := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [← hs]
    simpa using sum_le_sum (s := univ) (f := fun _ : Fin (c.fiberSize i) => c.mult i)
      (g := c.ramIdx i) fun j _ => Nat.le_of_dvd (c.hram_pos i j) (c.hram_dvd i j)
  rw [sf]
  have he : (∑ j, (c.ramIdx i j - 1)) + c.fiberSize i = c.d := by
    calc
      _ = ∑ j, (c.ramIdx i j - 1 + 1) := by simp [sum_add_distrib]
      _ = c.d := by simpa [Nat.sub_add_cancel (c.hram_pos i _)] using hs
  omega

lemma scale {d m k : ℕ} (h : k ≤ m) : k * (d / m) ≤ d :=
  (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le d m)

lemma basic (c : MultisectionCover) :
    c.d * c.s ≤ 2 * orbifoldDefect c ∧
    (c.d * c.s = 2 * orbifoldDefect c ↔ ∀ i, c.mult i = 2) ∧
    orbifoldDefect c ≤ c.s * (c.d - 1) := by
  have hd := c.hd
  have h (i : Fin c.s) := scale (d := c.d) (c.hmult i)
  have he (i : Fin c.s) := Nat.div_mul_cancel ((bounds c).1 i)
  have hp (i : Fin c.s) : 1 ≤ c.d / c.mult i := by
    by_contra! hlt
    have := he i
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt), zero_mul] at this
    omega
  let f := fun i : Fin c.s => 2 * (c.d - c.d / c.mult i)
  have hl : ∀ i ∈ (univ : Finset (Fin c.s)), c.d ≤ f i := by
    intro i _
    dsimp [f]
    have := h i
    omega
  unfold orbifoldDefect
  rw [sf, mul_sum]
  have hc : (∑ _ : Fin c.s, c.d) = c.d * c.s := by simp [mul_comm]
  refine ⟨hc ▸ sum_le_sum hl, ?_, ?_⟩
  · rw [← hc, sum_eq_sum_iff_of_le hl]
    simp only [mem_univ, forall_const, f]
    apply forall_congr'
    intro i
    have hm := c.hmult i
    constructor
    · intro hi
      by_contra! hn
      have := scale (d := c.d) (show 3 ≤ c.mult i by omega)
      omega
    · intro hi
      have := he i
      rw [hi] at this ⊢
      omega
  · simpa using sum_le_sum (s := univ)
      (f := fun i : Fin c.s => c.d - c.d / c.mult i)
      (g := fun _ => c.d - 1) fun i _ => Nat.sub_le_sub_left (hp i) _

lemma three {n : ℕ} (f : Fin n → ℕ) (h : n = 3) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst n
  simp [sumFin]

lemma triple {a b c d : ℕ} (hd : 1 ≤ d) (ha : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (h : d - d / a + (d - d / b) + (d - d / c) ≤ 2 * d - 2) :
    IsPlatonicTriple a b c ∧
    (a = 2 ∧ b = 2 → 2 * c ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ c = 3 → 12 ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ c = 4 → 24 ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ c = 5 → 60 ≤ d) := by
  have ea : a = 2 := by
    by_contra! hne
    have := scale (d := d) (show 3 ≤ a by omega)
    have := scale (d := d) (show 3 ≤ b by omega)
    have := scale (d := d) (show 3 ≤ c by omega)
    omega
  subst a
  have hb : b ≤ 3 := by
    by_contra! hne
    have := scale (d := d) (show 4 ≤ b by omega)
    have := scale (d := d) (show 4 ≤ c by omega)
    omega
  unfold IsPlatonicTriple
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · have hc : 2 ≤ d / c := by omega
    have := (Nat.le_div_iff_mul_le (show 0 < c by omega)).1 hc
    omega
  · have hc : c ≤ 5 := by
      by_contra! hn
      have := scale (d := d) (show 6 ≤ c by omega)
      omega
    interval_cases c <;> omega

lemma sizes (c : MultisectionCover) :
    c.d * c.s ≤ 4 * c.d - 4 ∧ c.s ≤ 3 ∧ (c.d = 1 → c.s = 0) := by
  have hd := c.hd
  have := (bounds c).2
  have := (basic c).1
  have h : c.d * c.s ≤ 4 * c.d - 4 := by omega
  refine ⟨h, ?_, ?_⟩
  · by_contra! hn
    have := Nat.mul_le_mul_left c.d (show 4 ≤ c.s by omega)
    omega
  · intro he
    rw [he, one_mul] at h
    omega

lemma euler (L : List KodairaFiber) :
    (0 < sumListEuler L → ∃ F ∈ L, ¬ F.isSmoothMultiple ∧ 1 ≤ F.euler) ∧
    ((∀ F ∈ L, F.euler ≤ 10) →
      sumListEuler L ≤ 10 * (L.filter (fun F => decide (1 ≤ F.euler))).length) := by
  induction L with
  | nil => simp [sumListEuler]
  | cons F L ih =>
    rw [sumListEuler]
    constructor
    · intro h
      by_cases hp : 1 ≤ F.euler
      · refine ⟨F, by simp, ?_, hp⟩
        cases F <;> simp_all [KodairaFiber.isSmoothMultiple, KodairaFiber.euler]
      · obtain ⟨G, hg, hG⟩ := ih.1 (by omega)
        exact ⟨G, by simp [hg], hG⟩
    · intro h
      have hf := h F (by simp)
      have := ih.2 fun G hg => h G (by simp [hg])
      by_cases hp : 1 ≤ F.euler <;> simp [List.filter, hp] <;> omega

def uniform (d n : ℕ) (m r : Fin n → ℕ) (hd : 1 ≤ d) (hm : ∀ i, 2 ≤ m i)
    (hr : ∀ i, r i * m i = d)
    (h : sumFin (fun i => r i * (m i - 1)) ≤ 2 * d - 2) : MultisectionCover where
  d := d
  hd := hd
  s := n
  mult := m
  hmult := hm
  fiberSize := r
  ramIdx := fun i _ => m i
  hram_pos := fun i _ => le_trans (by decide : 1 ≤ 2) (hm i)
  hram_dvd := fun _ _ => dvd_refl _
  hram_sum := by intro i; simp [sf, hr]
  hRH := by simpa [sf] using h

def dihedral (m : ℕ) (hm : 2 ≤ m) : MultisectionCover :=
  uniform (2*m) 3 ![2,2,m] ![m,m,2] (by omega)
    (by intro i; fin_cases i <;> simp [hm])
    (by intro i; fin_cases i <;> simp [mul_comm])
    (by simp [sumFin, Matrix.cons_val]; omega)

lemma curves {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, 1 ≤ f i) :
    n ≤ sumFin (fun i => f i * f i) ∧
    ((∃ i, 2 ≤ f i) → 4 ≤ sumFin (fun i => f i * f i)) := by
  rw [sf]
  constructor
  · simpa using sum_le_sum (s := univ) (f := fun _ : Fin n => 1)
      (g := fun i => f i * f i) fun i _ => Nat.mul_le_mul (hf i) (hf i)
  · rintro ⟨i, hi⟩
    exact (Nat.mul_le_mul hi hi).trans (single_le_sum (f := fun j => f j * f j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_226267.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨dvd, defect⟩ := bounds c
    obtain ⟨ds, hs, one⟩ := sizes c
    refine ⟨dvd, defect, ds, hs, one, ?_, ?_, ?_⟩
    · intro h
      rw [h] at ds
      refine ⟨by omega, fun i => ?_⟩
      have := Nat.le_of_dvd c.hd (dvd i)
      have := c.hmult i
      omega
    · intro h
      rw [h] at ds
      refine ⟨by omega, fun i => ?_⟩
      have := Nat.le_of_dvd c.hd (dvd i)
      have := c.hmult i
      have hn : c.mult i ≠ 2 := by
        intro he
        have hv := dvd i
        rw [he, h] at hv
        contradiction
      omega
    · intro h
      dsimp only
      intro ab bc
      unfold orbifoldDefect at defect
      rw [three _ h] at defect
      exact triple c.hd (c.hmult _) ab bc defect
  · intro c chi h
    have hd := c.hd
    have hb := (bounds c).2
    have hp : 1 ≤ chi := by
      by_contra! hn
      rw [show chi = 0 by omega, zero_mul] at h
      omega
    obtain ⟨hl, he, hu⟩ := basic c
    have hs (h1 : chi = 1) : 2 ≤ c.s := by
      rw [h1, one_mul] at h
      by_contra! hn
      have := Nat.mul_le_mul_right (c.d - 1) (show c.s ≤ 1 by omega)
      omega
    refine ⟨hp, ?_, ?_, ?_⟩
    · intro h1
      have := hs h1
      have := (sizes c).2.2
      exact ⟨hs h1, (sizes c).2.1, by omega⟩
    · intro h1
      have h2 := hs h1
      rw [h1, one_mul, ← he]
      constructor
      · intro hh
        have h3 : c.s = 2 := by
          by_contra! hn
          have := Nat.mul_le_mul_left c.d (show 3 ≤ c.s by omega)
          omega
        rw [h3]
        omega
      · rintro ⟨h3, hh⟩
        rw [h3] at hh
        omega
    · intro L _ hL
      refine ⟨(CoverProof.euler L).1 (by omega), fun ht => ?_⟩
      have := (CoverProof.euler L).2 ht
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨uniform 1 0 (fun _ => 2) (fun _ => 0) (by decide)
        (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
        (by decide), rfl, rfl⟩
    · exact ⟨uniform 2 2 (fun _ => 2) (fun _ => 1) (by decide)
        (fun _ => by decide) (fun _ => by decide) (by decide), rfl, rfl, rfl, fun _ => rfl⟩
    · intro m hm
      exact ⟨dihedral m hm, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨uniform 12 3 ![2,3,3] ![6,4,4] (by decide)
        (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨uniform 24 3 ![2,3,4] ![12,8,6] (by decide)
        (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨uniform 60 3 ![2,3,5] ![30,20,12] (by decide)
        (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
  · intro B
    have ha := B.hAdj
    have hk := B.hK_nef
    obtain ⟨hl, he⟩ := curves B.mult B.hmult_pos
    unfold strictSelfInt strictGenus
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro hi hg
    by_cases h : ∃ j, 2 ≤ B.mult j
    · have := he h
      exact Or.inr ⟨h, by omega, by omega⟩
    · push Not at h
      have hm (j : Fin B.t) : B.mult j = 1 := by
        have := h j
        have := B.hmult_pos j
        omega
      simp [sf, hm] at hg
      left
      omega
