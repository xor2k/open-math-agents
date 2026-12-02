import OMAReductions.R_oeis_a116473_R1
import Mathlib

namespace OMA.A116473H1

open YoungDiagram Finset
open OMA.S_oeis_a116473

-- Adapted from `rectangle` in proofs/mo-133067.lean.
private def rectangle (rows cols : ℕ) : YoungDiagram where
  cells := range rows ×ˢ range cols
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hb ⊢
    exact ⟨hab.1.trans_lt hb.1, hab.2.trans_lt hb.2⟩

-- Adapted from `mem_rectangle` in proofs/mo-133067.lean.
private lemma mem_rectangle {rows cols i j : ℕ} :
    (i, j) ∈ rectangle rows cols ↔ i < rows ∧ j < cols := by
  change (i, j) ∈ range rows ×ˢ range cols ↔ _
  simp

-- Adapted from `rowLen_eq_of_mem` in proofs/mo-133067.lean.
private lemma rowLen_eq_of_mem {ν : YoungDiagram} {i k : ℕ}
    (h : ∀ j, (i, j) ∈ ν ↔ j < k) : ν.rowLen i = k := by
  simp only [YoungDiagram.mem_iff_lt_rowLen] at h
  have h₁ := h (ν.rowLen i)
  have h₂ := h k
  omega

/-- The union of the first row, the two-row rectangle, and the first column. -/
private def shape (w b h : ℕ) : YoungDiagram :=
  rectangle 1 w ⊔ rectangle 2 b ⊔ rectangle h 1

private lemma mem_shape {w b h i j : ℕ} (hb : b ≤ w) :
    (i, j) ∈ shape w b h ↔ i = 0 ∧ j < w ∨ i = 1 ∧ j < b ∨ i < h ∧ j = 0 := by
  simp only [shape, mem_sup, mem_rectangle]
  omega

private lemma row_dimensions {w b h : ℕ} (hb : b ≤ w)
    (hh : h = 0 ∨ 0 < b) :
    (shape w b h).rowLen 0 = w ∧ (shape w b h).rowLen 1 = b := by
  constructor <;> apply rowLen_eq_of_mem <;> intro j <;> rw [mem_shape hb] <;> omega

private lemma col_dimension {w b h : ℕ} (hb : b ≤ w) (hh : 2 ≤ h) :
    (shape w b h).colLen 0 = h := by
  rw [← rowLen_transpose]
  apply rowLen_eq_of_mem
  intro i
  rw [mem_transpose, Prod.swap_prod_mk, mem_shape hb]
  omega

private lemma rowLen_mono {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) :
    ν.rowLen i ≤ μ.rowLen i := by
  by_contra! hlt
  have hc : (i, μ.rowLen i) ∈ ν := mem_iff_lt_rowLen.mpr hlt
  exact (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp (h hc))

private lemma shape_mono {w b h w' b' h' : ℕ} (hw : w ≤ w') (hb : b ≤ b')
    (hh : h ≤ h') :
    shape w b h ≤ shape w' b' h' := by
  rintro ⟨i, j⟩ hij
  simp only [shape, mem_sup, mem_rectangle] at hij ⊢
  omega

private lemma subdiagram_cells {ν : YoungDiagram} {w b h : ℕ}
    (hν : ν ≤ shape w b h) (hb : b ≤ w) (i j : ℕ) :
    (i, j) ∈ ν ↔
      i = 0 ∧ j < ν.rowLen 0 ∨ i = 1 ∧ j < ν.rowLen 1 ∨ i < ν.colLen 0 ∧ j = 0 := by
  constructor
  · intro hij
    rcases (mem_shape hb).mp (hν hij) with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨rfl, mem_iff_lt_rowLen.mp hij⟩
    · exact Or.inr (Or.inl ⟨rfl, mem_iff_lt_rowLen.mp hij⟩)
    · exact Or.inr (Or.inr ⟨mem_iff_lt_colLen.mp hij, rfl⟩)
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨hi, rfl⟩)
    · exact mem_iff_lt_rowLen.mpr hj
    · exact mem_iff_lt_rowLen.mpr hj
    · exact mem_iff_lt_colLen.mpr hi

/-- A subdiagram has either at most one row or three parameters given by its
second row length, the excess length of its first row, and its height. -/
private abbrev SubdiagramIndex (w b t : ℕ) :=
  Fin (w + 1) ⊕ (Σ k : Fin b, Fin (w - k.val) × Fin t)

private def fromIndex {w b t : ℕ} : SubdiagramIndex w b t → YoungDiagram
  | .inl a => shape a.val 0 0
  | .inr ⟨k, a, r⟩ => shape (k.val + 1 + a.val) (k.val + 1) (r.val + 2)

private lemma fromIndex_le {w b t : ℕ} (x : SubdiagramIndex w b t) :
    fromIndex x ≤ shape w b (t + 1) := by
  rcases x with a | ⟨k, a, r⟩
  · exact shape_mono (by have := a.isLt; omega) (Nat.zero_le _) (Nat.zero_le _)
  · have hk := k.isLt
    have ha := a.isLt
    have hr := r.isLt
    exact shape_mono (by omega) (by omega) (by omega)

private lemma fromIndex_injective (w b t : ℕ) :
    Function.Injective (fromIndex : SubdiagramIndex w b t → YoungDiagram) := by
  have single (a : ℕ) := row_dimensions (w := a) (b := 0) (h := 0) (Nat.zero_le a)
    (Or.inl rfl)
  have multiple (k a r : ℕ) :=
    row_dimensions (w := k + 1 + a) (b := k + 1) (h := r + 2) (by omega) (Or.inr (by omega))
  have height (k a r : ℕ) :=
    col_dimension (w := k + 1 + a) (b := k + 1) (h := r + 2) (by omega) (by omega)
  rintro (a | ⟨k, a, r⟩) (a' | ⟨k', a', r'⟩) e
  · have h := congrArg (fun ν : YoungDiagram => ν.rowLen 0) e
    simp only [fromIndex, (single _).1] at h
    exact congrArg Sum.inl (Fin.ext h)
  · have h := congrArg (fun ν : YoungDiagram => ν.rowLen 1) e
    simp only [fromIndex, (single _).2, (multiple _ _ _).2] at h
    omega
  · have h := congrArg (fun ν : YoungDiagram => ν.rowLen 1) e
    simp only [fromIndex, (single _).2, (multiple _ _ _).2] at h
    omega
  · have hk := congrArg (fun ν : YoungDiagram => ν.rowLen 1) e
    simp only [fromIndex, (multiple _ _ _).2] at hk
    have ek : k = k' := Fin.ext (by omega)
    subst k'
    have ha := congrArg (fun ν : YoungDiagram => ν.rowLen 0) e
    simp only [fromIndex, (multiple _ _ _).1] at ha
    have ea : a = a' := Fin.ext (by omega)
    have hr := congrArg (fun ν : YoungDiagram => ν.colLen 0) e
    simp only [fromIndex, height] at hr
    have er : r = r' := Fin.ext (by omega)
    subst a'
    subst r'
    rfl

private lemma fromIndex_surjective {w b t : ℕ} (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t) :
    Function.Surjective
      (fun x : SubdiagramIndex w b t => (⟨fromIndex x, fromIndex_le x⟩ :
        {ν : YoungDiagram | ν ≤ shape w b (t + 1)})) := by
  rintro ⟨ν, hν⟩
  change ν ≤ shape w b (t + 1) at hν
  have hrows := row_dimensions (h := t + 1) hbw (Or.inr hb)
  have hwidth := rowLen_mono hν 0
  rw [hrows.1] at hwidth
  by_cases hsingle : ν.rowLen 1 = 0
  · refine ⟨.inl ⟨ν.rowLen 0, by omega⟩, Subtype.ext ?_⟩
    apply SetLike.ext
    rintro ⟨i, j⟩
    change (i, j) ∈ shape (ν.rowLen 0) 0 0 ↔ (i, j) ∈ ν
    rw [mem_shape (Nat.zero_le _)]
    simp only [Nat.not_lt_zero, and_false, false_and, or_false]
    constructor
    · rintro ⟨rfl, hj⟩
      exact mem_iff_lt_rowLen.mpr hj
    · intro hc
      have hi : i = 0 := by
        by_contra h
        have hcell := ν.up_left_mem (show 1 ≤ i by omega) (Nat.zero_le j) hc
        have hpos := mem_iff_lt_rowLen.mp hcell
        omega
      subst i
      exact ⟨rfl, mem_iff_lt_rowLen.mp hc⟩
  · have hsecond := rowLen_mono hν 1
    rw [hrows.2] at hsecond
    have hheight := rowLen_mono (YoungDiagram.transpose_mono hν) 0
    rw [rowLen_transpose, rowLen_transpose, col_dimension hbw (by omega)] at hheight
    have htwo : 2 ≤ ν.colLen 0 := by
      have hc : (1, 0) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
      exact mem_iff_lt_colLen.mp hc
    have horder := ν.rowLen_anti 0 1 (by decide)
    let k : Fin b := ⟨ν.rowLen 1 - 1, by omega⟩
    let a : Fin (w - k.val) := ⟨ν.rowLen 0 - ν.rowLen 1, by dsimp [k]; omega⟩
    let r : Fin t := ⟨ν.colLen 0 - 2, by omega⟩
    refine ⟨.inr ⟨k, a, r⟩, Subtype.ext ?_⟩
    apply SetLike.ext
    rintro ⟨i, j⟩
    change (i, j) ∈ shape (k.val + 1 + a.val) (k.val + 1) (r.val + 2) ↔ (i, j) ∈ ν
    rw [show k.val + 1 = ν.rowLen 1 by dsimp [k]; omega,
      show ν.rowLen 1 + a.val = ν.rowLen 0 by dsimp [a]; omega,
      show r.val + 2 = ν.colLen 0 by dsimp [r]; omega,
      mem_shape horder, subdiagram_cells hν hbw i j]

private lemma numSub_shape {w b t : ℕ} (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t) :
    numSub (shape w b (t + 1)) = w + 1 + (∑ k ∈ range b, (w - k)) * t := by
  let e : SubdiagramIndex w b t ≃ {ν : YoungDiagram | ν ≤ shape w b (t + 1)} :=
    Equiv.ofBijective (fun x => ⟨fromIndex x, fromIndex_le x⟩)
      ⟨fun _ _ h => fromIndex_injective w b t (congrArg Subtype.val h),
        fromIndex_surjective hb hbw ht⟩
  change Nat.card {ν : YoungDiagram | ν ≤ shape w b (t + 1)} = _
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  simp only [SubdiagramIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_prod, ← sum_mul, Fin.sum_univ_eq_sum_range]

private lemma sum_widths (w b : ℕ) (hb : b ≤ w) :
    2 * (∑ k ∈ range b, (w - k)) + b * (b + 1) = 2 * (w + 1) * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    have hsub : w - b + b = w := Nat.sub_add_cancel (by omega)
    nlinarith only [ih (by omega), hsub]

end OMA.A116473H1

open OMA.A116473H1 in
theorem OMA.solution : OMA.R_oeis_a116473_R1.H1 := by
  intro w b t hb hbw ht
  refine ⟨shape w b (t + 1), (row_dimensions hbw (Or.inr hb)).2,
    col_dimension hbw (by omega), ?_⟩
  rw [numSub_shape hb hbw ht]
  have h := congrArg (fun n : ℕ => t * n) (sum_widths w b hbw)
  nlinarith only [h]
