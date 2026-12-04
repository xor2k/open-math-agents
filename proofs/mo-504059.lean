import OMAStatements.S_mo_504059
import Mathlib

open OMA.S_mo_504059

def cexCells : Finset (ℤ × ℤ) := {(0, 0), (1, 1), (0, 1), (2, 2)}

def cexComplex : LatticeComplex where
  cells := cexCells
  ordered := by
    intro c hc
    simp only [cexCells, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> (try dsimp) <;> omega
  endpoints := by
    intro c hc
    simp only [cexCells, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  commonFace := by
    intro c hc d hd hne
    simp only [cexCells, Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl <;>
      first | contradiction | ((try dsimp); omega)
  oneDimensional := ⟨(0, 1), by simp [cexCells], by (try dsimp); omega⟩

lemma empty_mem_iff (x : ℤ) : x ∈ (∅ : Finset ℤ) ↔ False := by
  simp

lemma card_union_singleton {s : Finset ℤ} {a : ℤ} (h : a ∉ s) :
    (s ∪ {a}).card = s.card + 1 := by
  have hi : s ∩ {a} = ∅ := by
    apply Finset.ext
    intro x
    rw [Finset.mem_inter, Finset.mem_singleton, empty_mem_iff]
    constructor
    · rintro ⟨hxs, rfl⟩
      exact h hxs
    · exact False.elim
  have h1 := Finset.card_union_add_card_inter s {a}
  rw [hi, Finset.card_empty, Finset.card_singleton] at h1
  omega

lemma card_Icc_zero_nat (n : ℕ) : (Finset.Icc (0 : ℤ) (n : ℤ)).card = n + 1 := by
  induction n with
  | zero =>
    have h0 : Finset.Icc (0 : ℤ) ((0 : ℕ) : ℤ) = {0} := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero]
      omega
    rw [h0, Finset.card_singleton]
  | succ n ih =>
    have hu : Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        Finset.Icc (0 : ℤ) (n : ℤ) ∪ {((n + 1 : ℕ) : ℤ)} := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (0 : ℤ) (n : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    rw [hu, card_union_singleton hnotmem, ih]

lemma latticePoints_cex (t : ℤ) (ht : 0 < t) :
    latticePoints cexComplex t = Finset.Icc 0 t ∪ {2 * t} := by
  apply Finset.ext
  intro x
  simp only [latticePoints, cexComplex, cexCells, Finset.mem_biUnion,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, hx⟩
    rcases hc with rfl | rfl | rfl | rfl <;> (try dsimp at hx) <;> omega
  · rintro (hx | rfl)
    · exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by (try dsimp); omega⟩
    · exact ⟨(2, 2), Or.inr (Or.inr (Or.inr rfl)), by (try dsimp); omega⟩

lemma card_latticePoints_cex (t : ℤ) (ht : 0 < t) :
    ((latticePoints cexComplex t).card : ℤ) = t + 2 := by
  have hnat : ∃ n : ℕ, t = (n : ℤ) := by
    cases t with
    | ofNat n => exact ⟨n, rfl⟩
    | negSucc n => omega
  rcases hnat with ⟨n, rfl⟩
  have hnotmem : (2 * (n : ℤ)) ∉ Finset.Icc (0 : ℤ) (n : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [latticePoints_cex (n : ℤ) ht, card_union_singleton hnotmem, card_Icc_zero_nat n]
  simp only [Nat.cast_add, Nat.cast_one]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have hp : ∀ t : ℤ, 0 < t →
      (Polynomial.X + Polynomial.C 2 : Polynomial ℤ).eval t =
        ((latticePoints cexComplex t).card : ℤ) := by
    intro t ht
    rw [card_latticePoints_cex t ht]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have h1 := h cexComplex (Polynomial.X + Polynomial.C 2) hp 1 (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
  omega
