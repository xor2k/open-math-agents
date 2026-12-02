import OMAReductions.R_mo_506584_R1
import Mathlib

/-! Bender–Knuth involutions exchange adjacent multiplicities in a semistandard tableau. -/

namespace Mo506584H1

open OMA.S_mo_506584

private abbrev Cell {n : ℕ} (p : Nat.Partition n) := ↥(cells p)

private abbrev Tableau {n : ℕ} (p : Nat.Partition n) := Cell p → Fin n

private abbrev rowIndex {n : ℕ} {p : Nat.Partition n} (c : Cell p) : ℕ := c.val.1

private abbrev colIndex {n : ℕ} {p : Nat.Partition n} (c : Cell p) : ℕ := c.val.2

private lemma cell_ext {n : ℕ} {p : Nat.Partition n} {c d : Cell p}
    (hr : rowIndex c = rowIndex d) (hc : colIndex c = colIndex d) : c = d :=
  Subtype.ext (Prod.ext hr hc)

private lemma row_antitone {n : ℕ} (p : Nat.Partition n) : Antitone (row p) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk, hj⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk, hij.trans_lt hj⟩

private def northwest {n : ℕ} {p : Nat.Partition n} (c : Cell p) (i j : ℕ)
    (hi : i ≤ rowIndex c) (hj : j ≤ colIndex c) : Cell p :=
  ⟨(i, j), by
    obtain ⟨bounds, hrow⟩ := Finset.mem_filter.mp c.property
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp bounds
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hi.trans_lt (Finset.mem_range.mp h₁)),
        Finset.mem_range.mpr (hj.trans_lt (Finset.mem_range.mp h₂))⟩,
        (hj.trans_lt hrow).trans_le (row_antitone p hi)⟩⟩

private def Semistandard {n : ℕ} {p : Nat.Partition n} (T : Tableau p) : Prop :=
  (∀ c d : Cell p, rowIndex c = rowIndex d → colIndex c ≤ colIndex d → T c ≤ T d) ∧
  (∀ c d : Cell p, colIndex c = colIndex d → rowIndex c < rowIndex d → T c < T d)

private lemma column_injective {n : ℕ} {p : Nat.Partition n} {T : Tableau p}
    (hT : Semistandard T) {c d : Cell p} (hc : colIndex c = colIndex d)
    (he : T c = T d) : c = d := by
  rcases lt_trichotomy (rowIndex c) (rowIndex d) with h | h | h
  · exact ((hT.2 c d hc h).ne he).elim
  · exact cell_ext h hc
  · exact ((hT.2 d c hc.symm h).ne he.symm).elim

private def InBand {n : ℕ} (a b x : Fin n) : Prop := a ≤ x ∧ x ≤ b

private lemma inBand_iff {n : ℕ} {a b : Fin n} (hab : b.val = a.val + 1) (x : Fin n) :
    InBand a b x ↔ x = a ∨ x = b := by
  simp only [InBand, Fin.le_def, Fin.ext_iff]
  omega

private lemma swap_inBand {n : ℕ} {a b : Fin n} (hab : b.val = a.val + 1) (x : Fin n) :
    InBand a b (Equiv.swap a b x) ↔ InBand a b x := by
  rw [inBand_iff hab, inBand_iff hab]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]

private lemma swap_antitone {n : ℕ} {a b : Fin n} (hab : b.val = a.val + 1)
    {x y : Fin n} (hx : InBand a b x) (hy : InBand a b y) (hxy : x ≤ y) :
    Equiv.swap a b y ≤ Equiv.swap a b x := by
  rcases (inBand_iff hab x).mp hx with rfl | rfl <;>
    rcases (inBand_iff hab y).mp hy with rfl | rfl <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.le_def] at hxy ⊢ <;> omega

private def Paired {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : Tableau p)
    (c d : Cell p) : Prop :=
  c ≠ d ∧ colIndex c = colIndex d ∧ InBand a b (T c) ∧ InBand a b (T d)

private lemma paired_symm {n : ℕ} {p : Nat.Partition n} {a b : Fin n} {T : Tableau p}
    {c d : Cell p} (h : Paired a b T c d) : Paired a b T d c :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

private def Free {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : Tableau p)
    (c : Cell p) : Prop :=
  InBand a b (T c) ∧ ¬ ∃ d, Paired a b T c d

private lemma paired_swap {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) {c d : Cell p}
    (h : Paired a b T c d) : T d = Equiv.swap a b (T c) := by
  have hne : T c ≠ T d := fun he => h.1 (column_injective hT h.2.1 he)
  rcases (inBand_iff hab _).mp h.2.2.1 with hca | hcb <;>
    rcases (inBand_iff hab _).mp h.2.2.2 with hda | hdb <;> simp_all

private lemma paired_unique {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) {c d e : Cell p}
    (hd : Paired a b T c d) (he : Paired a b T c e) : d = e :=
  column_injective hT (hd.2.1.symm.trans he.2.1)
    ((paired_swap hab hT hd).trans (paired_swap hab hT he).symm)

/-- In a row, any active cell to the right of a paired upper label is paired. -/
private lemma paired_high_right {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) {c d e : Cell p}
    (hr : rowIndex c = rowIndex d) (hc : colIndex c ≤ colIndex d)
    (hpair : Paired a b T c e) (hhigh : T c = b) (hd : InBand a b (T d)) :
    ∃ f, Paired a b T d f := by
  have he : T e = a := by simpa [hhigh] using paired_swap hab hT hpair
  have hre : rowIndex e < rowIndex c := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hpair.1 (cell_ext heq hpair.2.1)
    · have hlt' := hT.2 c e hpair.2.1 hlt
      rw [hhigh, he] at hlt'
      simp only [Fin.lt_def] at hlt'
      omega
  let f := northwest d (rowIndex e) (colIndex d) (hre.le.trans_eq hr) le_rfl
  have low : T e ≤ T f := hT.1 e f rfl (hpair.2.1.symm.le.trans hc)
  have high : T f < T d := hT.2 f d rfl (hre.trans_eq hr)
  have hf : InBand a b (T f) := ⟨he ▸ low, high.le.trans hd.2⟩
  refine ⟨f, ?_, rfl, hd, hf⟩
  intro eq
  have hr' : rowIndex f = rowIndex d := congrArg rowIndex eq.symm
  exact (hre.trans_eq hr).ne hr'

/-- In a row, any active cell to the left of a paired lower label is paired. -/
private lemma paired_low_left {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) {c d e : Cell p}
    (hr : rowIndex c = rowIndex d) (hc : colIndex c ≤ colIndex d)
    (hpair : Paired a b T d e) (hlow : T d = a) (hc' : InBand a b (T c)) :
    ∃ f, Paired a b T c f := by
  have he : T e = b := by simpa [hlow] using paired_swap hab hT hpair
  have hre : rowIndex d < rowIndex e := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hpair.1 (cell_ext heq.symm hpair.2.1)
    · have hlt' := hT.2 e d hpair.2.1.symm hlt
      rw [hlow, he] at hlt'
      simp only [Fin.lt_def] at hlt'
      omega
  let f := northwest e (rowIndex e) (colIndex c) le_rfl (hc.trans_eq hpair.2.1)
  have low : T c < T f := hT.2 c f rfl (hr.trans_lt hre)
  have high : T f ≤ T e := hT.1 f e rfl (hc.trans_eq hpair.2.1)
  have hf : InBand a b (T f) := ⟨hc'.1.trans low.le, he ▸ high⟩
  refine ⟨f, ?_, rfl, hc', hf⟩
  intro eq
  have hr' : rowIndex c = rowIndex f := congrArg rowIndex eq
  exact (hr.trans_lt hre).ne hr'

private noncomputable def reverseAt {α : Type} [LinearOrder α]
    (s : Finset α) (x : α) (hx : x ∈ s) : α :=
  let e := s.orderIsoOfFin rfl
  (e ((e.symm ⟨x, hx⟩).rev)).val

private lemma reverseAt_mem {α : Type} [LinearOrder α] (s : Finset α) (x : α) (hx : x ∈ s) :
    reverseAt s x hx ∈ s :=
  ((s.orderIsoOfFin rfl) (((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).rev)).property

private lemma reverseAt_twice {α : Type} [LinearOrder α] (s : Finset α) (x : α) (hx : x ∈ s) :
    reverseAt s (reverseAt s x hx) (reverseAt_mem s x hx) = x := by
  let e := s.orderIsoOfFin rfl
  change (e ((e.symm (e (e.symm ⟨x, hx⟩).rev)).rev)).val = x
  rw [e.symm_apply_apply, Fin.rev_rev, e.apply_symm_apply]

private lemma reverseAt_le {α : Type} [LinearOrder α] (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≤ y) : reverseAt s y hy ≤ reverseAt s x hx := by
  let e := s.orderIsoOfFin rfl
  exact e.monotone (Fin.rev_le_rev.mpr (e.symm.monotone (show (⟨x, hx⟩ : s) ≤ ⟨y, hy⟩ from h)))

private lemma reverseAt_congr {α : Type} [LinearOrder α] {s t : Finset α} (h : s = t)
    (x : α) (hs : x ∈ s) (ht : x ∈ t) : reverseAt s x hs = reverseAt t x ht := by
  subst t
  rfl

local instance cellLinearOrder {n : ℕ} (p : Nat.Partition n) : LinearOrder (Cell p) :=
  LinearOrder.lift' (fun c => toLex c.val) (toLex.injective.comp Subtype.val_injective)

private lemma cell_le_iff {n : ℕ} {p : Nat.Partition n} {c d : Cell p}
    (hr : rowIndex c = rowIndex d) : toLex c.val ≤ toLex d.val ↔ colIndex c ≤ colIndex d := by
  rw [Prod.Lex.toLex_le_toLex]
  simp [hr]

private noncomputable def freeRow {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : Tableau p) (i : ℕ) : Finset (Cell p) := by
  classical
  exact Finset.univ.filter (fun c => rowIndex c = i ∧ Free a b T c)

private lemma mem_freeRow {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {i : ℕ} {c : Cell p} :
    c ∈ freeRow a b T i ↔ rowIndex c = i ∧ Free a b T c := by
  classical
  simp [freeRow]

private noncomputable def mirror {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} (c : Cell p) (h : Free a b T c) : Cell p :=
  reverseAt (freeRow a b T (rowIndex c)) c (mem_freeRow.mpr ⟨rfl, h⟩)

private lemma mirror_mem {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) :
    mirror c h ∈ freeRow a b T (rowIndex c) :=
  reverseAt_mem _ _ _

private lemma mirror_row {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) : rowIndex (mirror c h) = rowIndex c :=
  (mem_freeRow.mp (mirror_mem h)).1

private lemma mirror_free {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) : Free a b T (mirror c h) :=
  (mem_freeRow.mp (mirror_mem h)).2

private lemma mirror_eq_reverseAt {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} {i : ℕ} (h : c ∈ freeRow a b T i) :
    mirror c (mem_freeRow.mp h).2 = reverseAt (freeRow a b T i) c h :=
  reverseAt_congr (congrArg (freeRow a b T) (mem_freeRow.mp h).1) _ _ _

private lemma mirror_twice {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) :
    mirror (mirror c h) (mirror_free h) = c := by
  rw [show mirror (mirror c h) (mirror_free h) =
    reverseAt (freeRow a b T (rowIndex c)) (mirror c h) (mirror_mem h) from
      mirror_eq_reverseAt (mirror_mem h)]
  exact reverseAt_twice _ _ _

private lemma mirror_antitone {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c d : Cell p} (hc : Free a b T c) (hd : Free a b T d)
    (hr : rowIndex c = rowIndex d) (hcd : colIndex c ≤ colIndex d) :
    colIndex (mirror d hd) ≤ colIndex (mirror c hc) := by
  have hd' : d ∈ freeRow a b T (rowIndex c) := mem_freeRow.mpr ⟨hr.symm, hd⟩
  apply (cell_le_iff ((mirror_row hd).trans (hr.symm.trans (mirror_row hc).symm))).mp
  rw [show mirror d hd = reverseAt (freeRow a b T (rowIndex c)) d hd' from mirror_eq_reverseAt hd']
  exact @reverseAt_le (Cell p) (cellLinearOrder p) _ c d _ hd' ((cell_le_iff hr).mpr hcd)

/-- Reverse and exchange the free entries in each row. -/
private noncomputable def flip {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : Tableau p) : Tableau p := by
  classical
  exact fun c => if h : Free a b T c then Equiv.swap a b (T (mirror c h)) else T c

private lemma flip_apply_free {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) :
    flip a b T c = Equiv.swap a b (T (mirror c h)) := by
  classical
  simp [flip, h]

private lemma flip_apply_fixed {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : ¬ Free a b T c) : flip a b T c = T c := by
  classical
  simp [flip, h]

private lemma flip_inBand {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) (T : Tableau p) (c : Cell p) :
    InBand a b (flip a b T c) ↔ InBand a b (T c) := by
  by_cases h : Free a b T c
  · rw [flip_apply_free h, swap_inBand hab]
    exact iff_of_true (mirror_free h).1 h.1
  · rw [flip_apply_fixed h]

private lemma flip_free_iff {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) (T : Tableau p) (c : Cell p) :
    Free a b (flip a b T) c ↔ Free a b T c := by
  simp only [Free, Paired, flip_inBand hab]

private lemma flip_involutive {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) : Function.Involutive (flip (p := p) a b) := by
  intro T
  funext c
  by_cases hc : Free a b T c
  · have hc' := (flip_free_iff hab T c).mpr hc
    have hrows : freeRow a b (flip a b T) (rowIndex c) = freeRow a b T (rowIndex c) := by
      ext d
      simp only [mem_freeRow, flip_free_iff hab]
    have hm : mirror c hc' = mirror c hc := reverseAt_congr hrows _ _ _
    rw [flip_apply_free hc', hm, flip_apply_free (mirror_free hc), mirror_twice hc,
      Equiv.swap_apply_self]
  · have hc' : ¬ Free a b (flip a b T) c := (flip_free_iff hab T c).not.mpr hc
    rw [flip_apply_fixed hc', flip_apply_fixed hc]

private lemma flip_semistandard {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) :
    Semistandard (flip a b T) := by
  classical
  constructor
  · intro c d hr hcd
    have hrow := hT.1 c d hr hcd
    by_cases hc : Free a b T c
    · by_cases hd : Free a b T d
      · rw [flip_apply_free hc, flip_apply_free hd]
        exact swap_antitone hab (mirror_free hd).1 (mirror_free hc).1
          (hT.1 _ _ ((mirror_row hd).trans (hr.symm.trans (mirror_row hc).symm))
            (mirror_antitone hc hd hr hcd))
      · rw [flip_apply_fixed hd]
        apply ((flip_inBand hab T c).mpr hc.1).2.trans
        by_contra! h
        have hband : InBand a b (T d) := ⟨hc.1.1.trans hrow, h.le⟩
        have hlow : T d = a := ((inBand_iff hab _).mp hband).resolve_right h.ne
        obtain ⟨e, he⟩ := Classical.not_not.mp (fun hn => hd ⟨hband, hn⟩)
        exact hc.2 (paired_low_left hab hT hr hcd he hlow hc.1)
    · rw [flip_apply_fixed hc]
      by_cases hd : Free a b T d
      · apply le_trans _ ((flip_inBand hab T d).mpr hd.1).1
        by_contra! h
        have hband : InBand a b (T c) := ⟨h.le, hrow.trans hd.1.2⟩
        have hhigh : T c = b := ((inBand_iff hab _).mp hband).resolve_left h.ne'
        obtain ⟨e, he⟩ := Classical.not_not.mp (fun hn => hc ⟨hband, hn⟩)
        exact hd.2 (paired_high_right hab hT hr hcd he hhigh hd.1)
      · rw [flip_apply_fixed hd]
        exact hrow
  · intro c d hcol hcd
    have hlt := hT.2 c d hcol hcd
    by_cases hc : InBand a b (T c) <;> by_cases hd : InBand a b (T d)
    · have hp : Paired a b T c d := ⟨fun h => hcd.ne (congrArg rowIndex h), hcol, hc, hd⟩
      rw [flip_apply_fixed (fun h => h.2 ⟨d, hp⟩),
        flip_apply_fixed (fun h => h.2 ⟨c, paired_symm hp⟩)]
      exact hlt
    · rw [flip_apply_fixed (fun h => hd h.1)]
      have bound := ((flip_inBand hab T c).mpr hc).2
      simp only [InBand, Fin.le_def, Fin.lt_def] at hc hd hlt bound ⊢
      omega
    · rw [flip_apply_fixed (fun h => hc h.1)]
      have bound := ((flip_inBand hab T d).mpr hd).1
      simp only [InBand, Fin.le_def, Fin.lt_def] at hc hd hlt bound ⊢
      omega
    · rw [flip_apply_fixed (fun h => hc h.1), flip_apply_fixed (fun h => hd h.1)]
      exact hlt

/-- For counting labels, pair the reflected free cells within each row and the paired cells
within each column. -/
private noncomputable def exchangeCells {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : Tableau p) : Cell p → Cell p := by
  classical
  exact fun c => if hf : Free a b T c then mirror c hf
    else if hp : ∃ d, Paired a b T c d then hp.choose
    else c

private lemma exchangeCells_free {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : Free a b T c) : exchangeCells a b T c = mirror c h := by
  classical
  simp [exchangeCells, h]

private lemma exchangeCells_paired {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) {c d : Cell p}
    (h : Paired a b T c d) : exchangeCells a b T c = d := by
  classical
  have hp : ∃ e, Paired a b T c e := ⟨d, h⟩
  have hf : ¬ Free a b T c := fun hf => hf.2 hp
  simp only [exchangeCells, dif_neg hf, dif_pos hp]
  exact paired_unique hab hT hp.choose_spec h

private lemma exchangeCells_outside {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    {T : Tableau p} {c : Cell p} (h : ¬ InBand a b (T c)) : exchangeCells a b T c = c := by
  classical
  have hf : ¬ Free a b T c := fun hf => h hf.1
  have hp : ¬ ∃ d, Paired a b T c d := fun ⟨_, hd⟩ => h hd.2.2.1
  simp [exchangeCells, hf, hp]

private lemma exchangeCells_involutive {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) :
    Function.Involutive (exchangeCells a b T) := by
  intro c
  by_cases hc : InBand a b (T c)
  · by_cases hp : ∃ d, Paired a b T c d
    · obtain ⟨d, hd⟩ := hp
      rw [exchangeCells_paired hab hT hd, exchangeCells_paired hab hT (paired_symm hd)]
    · have hfree : Free a b T c := ⟨hc, hp⟩
      rw [exchangeCells_free hfree, exchangeCells_free (mirror_free hfree), mirror_twice hfree]
  · rw [exchangeCells_outside hc, exchangeCells_outside hc]

private lemma flip_as_swap {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) (c : Cell p) :
    flip a b T c = Equiv.swap a b (T (exchangeCells a b T c)) := by
  by_cases hc : InBand a b (T c)
  · by_cases hp : ∃ d, Paired a b T c d
    · obtain ⟨d, hd⟩ := hp
      rw [exchangeCells_paired hab hT hd, paired_swap hab hT hd, Equiv.swap_apply_self,
        flip_apply_fixed (fun hf => hf.2 ⟨d, hd⟩)]
    · have hf : Free a b T c := ⟨hc, hp⟩
      rw [flip_apply_free hf, exchangeCells_free hf]
  · have hn := not_or.mp (fun h => hc ((inBand_iff hab _).mpr h))
    rw [exchangeCells_outside hc, flip_apply_fixed (fun hf => hc hf.1),
      Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]

private lemma flip_count {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {T : Tableau p} (hT : Semistandard T) (k : Fin n) :
    (Finset.univ.filter (fun c => flip a b T c = k)).card =
      (Finset.univ.filter (fun c => T c = Equiv.swap a b k)).card := by
  let e := exchangeCells a b T
  have he := exchangeCells_involutive hab hT
  have hmap (c : Cell p) : flip a b T c = k ↔ T (e c) = Equiv.swap a b k := by
    rw [flip_as_swap hab hT, Equiv.swap_apply_eq_iff]
  apply Finset.card_bij' (fun c _ => e c) (fun d _ => e d)
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap c).mp (Finset.mem_filter.mp hc).2⟩
  · intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap (e d)).mpr ?_⟩
    rw [show e (e d) = d from he d]
    exact (Finset.mem_filter.mp hd).2
  · intro c _
    exact he c
  · intro d _
    exact he d

private noncomputable def fillings {n : ℕ} (p : Nat.Partition n) (w : Fin n → ℕ) :
    Finset (Tableau p) := by
  classical
  exact Finset.univ.filter (fun T => Semistandard T ∧
    ∀ k : Fin n, (Finset.univ.filter (fun c => T c = k)).card = w k)

private lemma mem_fillings {n : ℕ} {p : Nat.Partition n} {w : Fin n → ℕ} {T : Tableau p} :
    T ∈ fillings p w ↔ Semistandard T ∧
      ∀ k : Fin n, (Finset.univ.filter (fun c => T c = k)).card = w k := by
  classical
  simp only [fillings, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma kostka_eq_card {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) :
    kostka p w = (fillings p (fun k => w k)).card := by
  classical
  unfold kostka fillings
  congr 1
  ext T
  simp only [Finset.mem_filter, Semistandard, and_assoc]

private lemma flip_mem_fillings {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (hab : b.val = a.val + 1) {w : Fin n → ℕ} {T : Tableau p} (hT : T ∈ fillings p w) :
    flip a b T ∈ fillings p (w ∘ Equiv.swap a b) := by
  obtain ⟨hsemi, hcontent⟩ := mem_fillings.mp hT
  apply mem_fillings.mpr
  refine ⟨flip_semistandard hab hsemi, fun k => ?_⟩
  exact (flip_count hab hsemi k).trans (hcontent (Equiv.swap a b k))

private lemma adjacent_card {n : ℕ} (p : Nat.Partition n) {a b : Fin n}
    (hab : b.val = a.val + 1) (w : Fin n → ℕ) :
    (fillings p (w ∘ Equiv.swap a b)).card = (fillings p w).card := by
  apply Finset.card_bij' (fun T _ => flip a b T) (fun T _ => flip a b T)
  · intro T hT
    have hcomp : (w ∘ Equiv.swap a b) ∘ Equiv.swap a b = w := by
      funext k
      simp only [Function.comp_apply, Equiv.swap_apply_self]
    simpa only [hcomp] using flip_mem_fillings hab hT
  · intro T hT
    exact flip_mem_fillings hab hT
  · intro T _
    exact flip_involutive hab T
  · intro T _
    exact flip_involutive hab T

/-- Adjacent transpositions generate all permutations of the labels. -/
private lemma perm_card {n : ℕ} (p : Nat.Partition n) (σ : Equiv.Perm (Fin n)) :
    ∀ w : Fin n → ℕ, (fillings p (w ∘ σ)).card = (fillings p w).card := by
  cases n with
  | zero =>
    intro w
    have hw : w ∘ σ = w := funext (fun k => Fin.elim0 k)
    rw [hw]
  | succ n =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hσ using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      exact adjacent_card p (by simp only [Fin.val_castSucc, Fin.val_succ])
    | one =>
      intro w
      rfl
    | mul f g _ _ hf hg =>
      intro w
      change (fillings p ((w ∘ f) ∘ g)).card = (fillings p w).card
      exact (hg (w ∘ f)).trans (hf w)

end Mo506584H1

open Mo506584H1 in
theorem OMA.solution : OMA.R_mo_506584_R1.H1 := by
  intro size shape weight first second hfirst hsecond
  let a : Fin size := ⟨first, hfirst⟩
  let b : Fin size := ⟨second, hsecond⟩
  have hw :
      (fun k : Fin size =>
        if k.val = first then weight second else if k.val = second then weight first else weight k.val) =
      (fun k : Fin size => weight k.val) ∘ Equiv.swap a b := by
    funext k
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, a, b]
    split_ifs <;> rfl
  simp only [kostka_eq_card]
  rw [hw]
  exact perm_card shape (Equiv.swap a b) (fun k => weight k.val)
