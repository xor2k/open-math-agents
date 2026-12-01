import OMAStatements.S_mo_270482

open Finset
open scoped BigOperators

namespace OMA.Mo270482

open OMA.S_mo_270482

private def Rows (s : YoungDiagram) (k : ℕ) : Prop :=
  ∀ c ∈ s.cells, c.1 < k

private theorem row_zero {s : YoungDiagram} {k i : ℕ}
    (hs : Rows s k) (hi : k ≤ i) : s.rowLen i = 0 := by
  by_contra h
  have hc : (i, 0) ∈ s := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact (not_lt_of_ge hi) (hs _ hc)

private def ofRows {k : ℕ} (a : Fin k → ℕ) (ha : Antitone a) : YoungDiagram where
  cells := ((univ : Finset (Fin k)).biUnion fun i =>
    {i.val} ×ˢ range (a i))
  isLowerSet := by
    rintro ⟨r,s⟩ ⟨i,j⟩ ⟨hir : i ≤ r, hjs : j ≤ s⟩ h
    simp only [mem_coe, mem_biUnion, mem_univ, mem_product, mem_singleton, mem_range,
      true_and] at h ⊢
    obtain ⟨l, hl, hs⟩ := h
    subst r
    exact ⟨⟨i, hir.trans_lt l.isLt⟩, rfl, hjs.trans_lt (hs.trans_le (ha hir))⟩

private theorem mem_ofRows {k : ℕ} {a : Fin k → ℕ} {ha : Antitone a} {i j : ℕ} :
    (i,j) ∈ ofRows a ha ↔ ∃ h : i < k, j < a ⟨i,h⟩ := by
  change (i,j) ∈ (ofRows a ha).cells ↔ _
  simp only [ofRows, mem_biUnion, mem_univ, mem_product, mem_singleton, mem_range, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, h, hj⟩
    change i = r at h
    subst r
    exact ⟨hr, hj⟩
  · rintro ⟨hi,hj⟩
    exact ⟨⟨i,hi⟩, rfl, hj⟩

private theorem rows_ofRows {k : ℕ} {a : Fin k → ℕ} {ha : Antitone a} :
    Rows (ofRows a ha) k := by
  rintro ⟨i,j⟩ h
  exact (mem_ofRows.mp h).choose

private theorem rowLen_ofRows {k : ℕ} {a : Fin k → ℕ} {ha : Antitone a} (i : Fin k) :
    (ofRows a ha).rowLen i = a i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_ofRows]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

private theorem diagram_ext_rows {s t : YoungDiagram} {k : ℕ} (hs : Rows s k)
    (ht : Rows t k) (h : ∀ i : Fin k, s.rowLen i = t.rowLen i) : s = t := by
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < k
  · rw [h ⟨i,hi⟩]
  · rw [row_zero hs (Nat.le_of_not_gt hi), row_zero ht (Nat.le_of_not_gt hi)]

private theorem card_rows {s : YoungDiagram} {k : ℕ} (hs : Rows s k) :
    s.card = ∑ i : Fin k, s.rowLen i := by
  classical
  have h : s = ofRows (fun i : Fin k => s.rowLen i) (fun _ _ hij => s.rowLen_anti _ _ hij) :=
    diagram_ext_rows hs rows_ofRows (fun i => (rowLen_ofRows (a := fun i : Fin k => s.rowLen i) i).symm)
  conv_lhs => rw [h]
  unfold YoungDiagram.card ofRows
  rw [card_biUnion]
  · simp
  · intro i _ j _ hij
    change Disjoint ({i.val} ×ˢ range (s.rowLen i)) ({j.val} ×ˢ range (s.rowLen j))
    rw [Finset.disjoint_left]
    intro c hi hj
    exact hij (Fin.ext ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1)))

/-- The shifted row lengths, read from bottom to top, form a strictly increasing sequence. -/
private def beta (s : YoungDiagram) {k : ℕ} (i : Fin k) : ℕ :=
  s.rowLen i.rev + i

private theorem beta_strict (s : YoungDiagram) (k : ℕ) :
    StrictMono (beta s : Fin k → ℕ) := by
  intro i j hij
  have h := s.rowLen_anti j.rev i.rev (Fin.rev_le_rev.mpr hij.le)
  exact Nat.add_lt_add_of_le_of_lt h hij

private instance (s : YoungDiagram) (k : ℕ) : Finite (BoundedTableau s k) := by
  apply Finite.of_injective (fun t (c : ↥s.cells) => (⟨t.1 c.1.1 c.1.2, t.2 c.1 c.2⟩ : Fin k))
  intro t u h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j) ∈ s
  · exact congrArg Fin.val (congrFun h ⟨(i,j), hc⟩)
  · rw [t.1.zeros hc, u.1.zeros hc]

private noncomputable instance (s : YoungDiagram) (k : ℕ) : Fintype (BoundedTableau s k) :=
  Fintype.ofFinite _

private noncomputable instance (s : Finset (ℕ × ℕ)) : Fintype (StandardTableau s) := by
  classical
  unfold StandardTableau
  infer_instance

private noncomputable def ss (s : YoungDiagram) (k : ℕ) : ℕ :=
  Fintype.card (BoundedTableau s k)

private noncomputable def st (s : Finset (ℕ × ℕ)) : ℕ :=
  Fintype.card (StandardTableau s)


private abbrev Inter {k : ℕ} (x : Fin (k+1) → ℕ) :=
  ∀ i : Fin k, ↥(Ico (x i.castSucc) (x i.succ))

private def chooseMat {k : ℕ} (x : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  .of fun i j => (x i).choose j

private theorem sum_choose_range (b j : ℕ) :
    ∑ a ∈ range b, ((a.choose j : ℕ) : ℚ) = (b.choose (j+1) : ℕ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ac_rfl

private theorem sum_choose_Ico {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    ∑ r ∈ Ico a b, ((r.choose j : ℕ) : ℚ) =
      (b.choose (j+1) : ℚ) - (a.choose (j+1) : ℚ) := by
  rw [← sum_choose_range b, ← sum_choose_range a, eq_sub_iff_add_eq]
  rw [add_comm]
  exact sum_range_add_sum_Ico _ hab

private theorem det_row_choices {k : ℕ} (a : Fin k → Finset ℕ)
    (f : Fin k → ℕ → Fin k → ℚ) :
    (Matrix.of fun i j => ∑ r ∈ a i, f i r j).det =
      ∑ y : (∀ i, ↥(a i)), (Matrix.of fun i j => f i (y i) j).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  congr 1
  calc
    (∏ i, ∑ r ∈ a (σ i), f (σ i) r i) =
        ∏ i, ∑ r ∈ a i, f i r (σ.symm i) :=
      Fintype.prod_equiv σ _ _ (by intro i; simp)
    _ = ∑ y : (∀ i, ↥(a i)), ∏ i, f i (y i) (σ.symm i) := by
      simp only [sum_subtype (a _) (fun _ => Iff.rfl)]
      exact Fintype.prod_sum _
    _ = ∑ y : (∀ i, ↥(a i)), ∏ i, f (σ i) (y (σ i)) i := by
      apply sum_congr rfl
      intro y _
      exact (Fintype.prod_equiv σ _ _ (by intro i; simp)).symm

/-- Consecutive row differences eliminate the first column below its initial entry. -/
private theorem det_differences {k : ℕ} (M : Matrix (Fin (k+1)) (Fin (k+1)) ℚ)
    (h : ∀ i, M i 0 = 1) :
    M.det = (Matrix.of fun (i j : Fin k) => M i.succ j.succ - M i.castSucc j.succ).det := by
  let L : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
    Matrix.of (Fin.cons (Pi.single 0 1) fun i => Pi.single i.succ 1 - Pi.single i.castSucc 1)
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply prod_eq_one
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [L]
      · simp [L, Pi.single_eq_of_ne, show ∀ j : Fin k, j.succ ≠ j.castSucc from
          fun j e => by have := congrArg Fin.val e; simp at this]
    · intro i j hij
      change i < j at hij
      revert hij
      refine Fin.cases ?_ (fun a => ?_) i
      · intro hij
        simp [L, Pi.single_eq_of_ne (ne_of_gt hij)]
      · intro hij
        have h₁ : a.succ ≠ j := ne_of_lt hij
        have h₂ : a.castSucc ≠ j := by
          intro e
          rw [← e] at hij
          exact (Nat.not_lt_of_ge (Nat.le_succ _)) hij
        simp [L, Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne h₂.symm]
  have hmul₀ (j : Fin (k+1)) : (L * M) 0 j = M 0 j := by
    simp [Matrix.mul_apply, L, Pi.single_apply, ite_mul]
  have hmul (i : Fin k) (j : Fin (k+1)) :
      (L * M) i.succ j = M i.succ j - M i.castSucc j := by
    simp [Matrix.mul_apply, L, Pi.single_apply, ite_mul, sub_mul, sum_sub_distrib]
  calc
    M.det = (L * M).det := by rw [Matrix.det_mul, hL, one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [hmul₀, h, hmul, sub_self, mul_zero, zero_mul, sum_const_zero, add_zero,
        Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      congr 1
      ext i j
      exact hmul i j.succ

/-- Pascal summation expresses the binomial determinant as a sum over interlacing rows. -/
private theorem choose_branch {k : ℕ} (x : Fin (k+1) → ℕ) (hx : StrictMono x) :
    (chooseMat x).det =
      ∑ y : Inter x, (chooseMat fun i => (y i).val).det := by
  rw [det_differences _ (by simp [chooseMat])]
  unfold chooseMat
  rw [← det_row_choices (fun i => Ico (x i.castSucc) (x i.succ))
    (fun _ r j => (r.choose j : ℚ))]
  congr 1
  ext i j
  exact (sum_choose_Ico (hx (show i.castSucc < i.succ from Nat.lt_succ_self _)).le _).symm


private theorem entry_ge_row {s : YoungDiagram} (t : SemistandardYoungTableau s)
    {i j : ℕ} (h : (i,j) ∈ s) : i ≤ t i j := by
  induction i with
  | zero => omega
  | succ i ih =>
    exact (ih (s.up_left_mem (Nat.le_succ _) le_rfl h)).trans_lt
      (t.col_strict (Nat.lt_succ_self _) h)

private def cut {s : YoungDiagram} (t : SemistandardYoungTableau s) (k : ℕ) : YoungDiagram where
  cells := s.cells.filter fun c => t c.1 c.2 < k
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hi : a ≤ i, hj : b ≤ j⟩ h
    simp only [mem_coe, mem_filter, YoungDiagram.mem_cells] at h ⊢
    exact ⟨s.up_left_mem hi hj h.1,
      ((t.row_weak_of_le hj (s.up_left_mem hi le_rfl h.1)).trans
        (t.col_weak hi h.1)).trans_lt h.2⟩

private theorem mem_cut {s : YoungDiagram} {t : SemistandardYoungTableau s} {k i j : ℕ} :
    (i,j) ∈ cut t k ↔ (i,j) ∈ s ∧ t i j < k := by
  change (i,j) ∈ s.cells.filter _ ↔ _
  simp

private def Strip (s t : YoungDiagram) : Prop :=
  t ≤ s ∧ ∀ i j, (i+1,j) ∈ s → (i,j) ∈ t

private theorem cut_strip {s : YoungDiagram} {k : ℕ} (t : BoundedTableau s (k+1)) :
    Strip s (cut t.1 k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i,j⟩ h
    exact (mem_cut.mp h).1
  · intro i j h
    have hlt : t.1 i j < t.1 (i+1) j := t.1.col_strict (Nat.lt_succ_self i) h
    have hh := t.2 (i+1,j) h
    change t.1 (i+1) j < k+1 at hh
    exact mem_cut.mpr ⟨s.up_left_mem (Nat.le_succ _) le_rfl h, by omega⟩

private theorem cut_rows {s : YoungDiagram} (t : SemistandardYoungTableau s) (k : ℕ) :
    Rows (cut t k) k := by
  rintro ⟨i,j⟩ h
  obtain ⟨hc, ht⟩ := mem_cut.mp h
  exact (entry_ge_row t hc).trans_lt ht

private def cutTableau {s : YoungDiagram} (t : SemistandardYoungTableau s) (k : ℕ) :
    BoundedTableau (cut t k) k := by
  refine ⟨⟨fun i j => if (i,j) ∈ cut t k then t i j else 0, ?_, ?_, ?_⟩, ?_⟩
  · intro i a b hab hb
    simp only [if_pos hb, if_pos ((cut t k).up_left_mem le_rfl hab.le hb)]
    exact t.row_weak hab (mem_cut.mp hb).1
  · intro a b j hab hb
    simp only [if_pos hb, if_pos ((cut t k).up_left_mem hab.le le_rfl hb)]
    exact t.col_strict hab (mem_cut.mp hb).1
  · intro i j h
    exact if_neg h
  · rintro ⟨i,j⟩ h
    change (i,j) ∈ cut t k at h
    change (if (i,j) ∈ cut t k then t i j else 0) < k
    simpa only [if_pos h] using (mem_cut.mp h).2

private def extendTableau {s t : YoungDiagram} {k : ℕ} (h : Strip s t)
    (u : BoundedTableau t k) : BoundedTableau s (k+1) := by
  let f := fun i j => if (i,j) ∈ t then u.1 i j else if (i,j) ∈ s then k else 0
  refine ⟨⟨f, ?_, ?_, ?_⟩, ?_⟩
  · intro i a b hab hb
    by_cases hbt : (i,b) ∈ t
    · simpa only [f, if_pos hbt, if_pos (t.up_left_mem le_rfl hab.le hbt)] using
        u.1.row_weak hab hbt
    · have ha := s.up_left_mem le_rfl hab.le hb
      by_cases hat : (i,a) ∈ t
      · simpa only [f, if_neg hbt, if_pos hb, if_pos hat] using (u.2 (i,a) hat).le
      · simp only [f, if_neg hbt, if_pos hb, if_neg hat, if_pos ha, le_rfl]
  · intro a b j hab hb
    have hat : (a,j) ∈ t := h.2 a j (s.up_left_mem hab le_rfl hb)
    by_cases hbt : (b,j) ∈ t
    · simpa only [f, if_pos hbt, if_pos hat] using u.1.col_strict hab hbt
    · simpa only [f, if_pos hat, if_neg hbt, if_pos hb] using u.2 (a,j) hat
  · intro i j hc
    exact if_neg (fun h' => hc (h.1 h')) |>.trans (if_neg hc)
  · rintro ⟨i,j⟩ hc
    change f i j < k+1
    change (i,j) ∈ s at hc
    by_cases ht : (i,j) ∈ t
    · simpa only [f, if_pos ht] using (u.2 (i,j) ht).trans (Nat.lt_succ_self k)
    · simp [f, ht, hc]

private theorem cut_extend {s t : YoungDiagram} {k : ℕ} (h : Strip s t)
    (u : BoundedTableau t k) : cut (extendTableau h u).1 k = t := by
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, mem_cut]
  change ((i,j) ∈ s ∧ (if (i,j) ∈ t then u.1 i j else if (i,j) ∈ s then k else 0) < k) ↔ _
  by_cases ht : (i,j) ∈ t
  · simp [ht, h.1 ht, u.2 (i,j) ht]
  · simp [ht]; intro hs; simp [hs]

private def StripShape (s : YoungDiagram) (k : ℕ) :=
  {t : YoungDiagram // Strip s t ∧ Rows t k}

private theorem sigmaTableau_ext {s : YoungDiagram} {k : ℕ}
    {a b : Σ t : StripShape s k, BoundedTableau t.1 k}
    (h : a.1 = b.1) (he : ∀ i j, a.2.1 i j = b.2.1 i j) : a = b := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  dsimp at h
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext (SemistandardYoungTableau.ext he))

private noncomputable def cutEquiv (s : YoungDiagram) (k : ℕ) :
    BoundedTableau s (k+1) ≃ Σ t : StripShape s k, BoundedTableau t.1 k := by
  refine Equiv.ofBijective
    (fun u => ⟨⟨cut u.1 k, cut_strip u, cut_rows u.1 k⟩, cutTableau u.1 k⟩) ⟨?_, ?_⟩
  · intro u v h
    have hh := congrArg (fun x : Σ t : StripShape s k, BoundedTableau t.1 k => x.1.1) h
    change cut u.1 k = cut v.1 k at hh
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hs : (i,j) ∈ s
    · by_cases hu : u.1 i j < k
      · have hc : (i,j) ∈ cut u.1 k := mem_cut.mpr ⟨hs,hu⟩
        have hc' : (i,j) ∈ cut v.1 k := hh ▸ hc
        have hv := congrArg (fun x : Σ t : StripShape s k, BoundedTableau t.1 k =>
          x.2.1 i j) h
        change (if (i,j) ∈ cut u.1 k then u.1 i j else 0) =
          (if (i,j) ∈ cut v.1 k then v.1 i j else 0) at hv
        simpa [hc, hc'] using hv
      · have hv : ¬ v.1 i j < k := by
          intro h'
          have hc : (i,j) ∈ cut v.1 k := mem_cut.mpr ⟨hs,h'⟩
          exact hu (mem_cut.mp (hh.symm ▸ hc)).2
        have hu' : u.1 i j < k+1 := u.2 (i,j) hs
        have hv' : v.1 i j < k+1 := v.2 (i,j) hs
        omega
    · rw [u.1.zeros hs, v.1.zeros hs]
  · rintro ⟨⟨t, h, hr⟩, u⟩
    refine ⟨extendTableau h u, ?_⟩
    apply sigmaTableau_ext
    · exact Subtype.ext (cut_extend h u)
    · intro i j
      change (if (i,j) ∈ cut (extendTableau h u).1 k then
        (extendTableau h u).1 i j else 0) = u.1 i j
      rw [cut_extend]
      by_cases ht : (i,j) ∈ t
      · change (if (i,j) ∈ t then
          (if (i,j) ∈ t then u.1 i j else if (i,j) ∈ s then k else 0) else 0) = _
        simp [ht]
      · simp [ht, u.1.zeros ht]


private theorem strip_iff_rows {s t : YoungDiagram} :
    Strip s t ↔ ∀ r, s.rowLen (r+1) ≤ t.rowLen r ∧ t.rowLen r ≤ s.rowLen r := by
  constructor
  · intro h r
    constructor
    · apply le_of_not_gt
      intro hh
      have hc := h.2 r (t.rowLen r) (YoungDiagram.mem_iff_lt_rowLen.mpr hh)
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hc)
    · apply le_of_not_gt
      intro hh
      have hc := h.1 (YoungDiagram.mem_iff_lt_rowLen.mpr hh : (r, s.rowLen r) ∈ t)
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hc)
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i,j⟩ hc
      exact YoungDiagram.mem_iff_lt_rowLen.mpr
        ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h i).2)
    · intro i j hc
      exact YoungDiagram.mem_iff_lt_rowLen.mpr
        ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h i).1)

private theorem beta_castSucc (s : YoungDiagram) {k : ℕ} (i : Fin k) :
    beta s i.castSucc = s.rowLen (i.rev.val+1) + i.val := by
  have he : i.castSucc.rev.val = i.rev.val + 1 := by
    simp only [Fin.val_rev, Fin.val_castSucc]
    omega
  simp only [beta, he, Fin.val_castSucc]

private theorem beta_succ (s : YoungDiagram) {k : ℕ} (i : Fin k) :
    beta s i.succ = s.rowLen i.rev + (i.val+1) := by
  have he : i.succ.rev.val = i.rev.val := by
    simp only [Fin.val_rev, Fin.val_succ]
    omega
  simp only [beta, he, Fin.val_succ]

private def stripToInter (s : YoungDiagram) (k : ℕ) (t : StripShape s k) :
    Inter (beta s : Fin (k+1) → ℕ) := fun i =>
  ⟨beta t.1 i, by
    have h := strip_iff_rows.mp t.2.1 i.rev
    rw [mem_Ico, beta_castSucc, beta_succ]
    unfold beta
    omega⟩

private def interRows {s : YoungDiagram} {k : ℕ}
    (y : Inter (beta s : Fin (k+1) → ℕ)) (r : Fin k) : ℕ :=
  (y r.rev).val - r.rev.val

private theorem interRows_bounds {s : YoungDiagram} {k : ℕ}
    (y : Inter (beta s : Fin (k+1) → ℕ)) (r : Fin k) :
    s.rowLen (r.val+1) ≤ interRows y r ∧ interRows y r ≤ s.rowLen r := by
  have h := (y r.rev).2
  have h' := mem_Ico.mp h
  have h₁ := h'.1
  have h₂ := h'.2
  simp only [beta_castSucc, beta_succ, Fin.rev_rev] at h₁ h₂
  unfold interRows
  omega

private theorem interRows_anti {s : YoungDiagram} {k : ℕ}
    (y : Inter (beta s : Fin (k+1) → ℕ)) : Antitone (interRows y) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  · exact (interRows_bounds y b).2.trans
      ((s.rowLen_anti (a.val+1) b hab).trans (interRows_bounds y a).1)

private def interToStrip {s : YoungDiagram} {k : ℕ} (hs : Rows s (k+1))
    (y : Inter (beta s : Fin (k+1) → ℕ)) : StripShape s k := by
  let t := ofRows (interRows y) (interRows_anti y)
  refine ⟨t, strip_iff_rows.mpr ?_, rows_ofRows⟩
  intro r
  by_cases hr : r < k
  · rw [show t.rowLen r = interRows y ⟨r, hr⟩ from rowLen_ofRows ⟨r, hr⟩]
    exact interRows_bounds y ⟨r, hr⟩
  · rw [row_zero (show Rows t k from rows_ofRows) (Nat.le_of_not_gt hr),
      row_zero hs (by omega : k+1 ≤ r+1)]
    exact ⟨le_rfl, Nat.zero_le _⟩

private def stripEquiv {s : YoungDiagram} {k : ℕ} (hs : Rows s (k+1)) :
    StripShape s k ≃ Inter (beta s : Fin (k+1) → ℕ) where
  toFun := stripToInter s k
  invFun := interToStrip hs
  left_inv t := by
    apply Subtype.ext
    apply diagram_ext_rows (interToStrip hs (stripToInter s k t)).2.2 t.2.2
    intro i
    change (ofRows (interRows (stripToInter s k t)) (interRows_anti _)).rowLen i = _
    rw [rowLen_ofRows]
    simp [interRows, stripToInter, beta]
  right_inv y := by
    funext i
    apply Subtype.ext
    change beta (ofRows (interRows y) (interRows_anti y)) i = _
    unfold beta
    rw [rowLen_ofRows]
    have h := (y i).2
    have h' := (mem_Ico.mp h).1
    simp only [beta_castSucc] at h'
    change (y i.rev.rev).val - i.rev.rev.val + i.val = (y i).val
    have he := congrArg (fun j => (y j).val) (Fin.rev_rev i)
    change (y i.rev.rev).val = (y i).val at he
    rw [he]
    simp only [Fin.rev_rev]
    omega

/-- Removing the largest letter from a semistandard tableau leaves an interlacing diagram. -/
private theorem ss_formula (k : ℕ) (s : YoungDiagram) (hs : Rows s k) :
    (ss s k : ℚ) = (chooseMat (beta s : Fin k → ℕ)).det := by
  induction k generalizing s with
  | zero =>
    rw [Matrix.det_fin_zero]
    have : Unique (BoundedTableau s 0) := {
      default := ⟨SemistandardYoungTableau.highestWeight s,
        fun c hc => (Nat.not_lt_zero _ (hs c hc)).elim⟩
      uniq := fun u => by
        apply Subtype.ext
        apply SemistandardYoungTableau.ext
        intro i j
        have hn : (i,j) ∉ s := fun h => Nat.not_lt_zero _ (hs _ h)
        exact (u.1.zeros hn).trans (SemistandardYoungTableau.zeros _ hn).symm }
    simp [ss]
  | succ k ih =>
    classical
    let : Fintype (StripShape s k) := Fintype.ofEquiv _ (stripEquiv hs).symm
    rw [ss, Fintype.card_congr (cutEquiv s k), Fintype.card_sigma, Nat.cast_sum,
      choose_branch _ (beta_strict s (k+1))]
    apply Fintype.sum_equiv (stripEquiv hs)
    intro t
    exact ih t.1 t.2.2


private def invFact (a : ℤ) : ℚ :=
  if 0 ≤ a then ((a.toNat.factorial : ℕ) : ℚ)⁻¹ else 0

private theorem invFact_step (a : ℤ) :
    invFact (a-1) = (a : ℚ) * invFact a := by
  by_cases ha : 0 < a
  · have h₀ : 0 ≤ a := ha.le
    have h₁ : 0 ≤ a-1 := by omega
    have he : a.toNat = (a-1).toNat + 1 := by omega
    have hc : (((a-1).toNat + 1 : ℕ) : ℚ) = (a : ℚ) := by
      rw [← he]
      exact_mod_cast Int.toNat_of_nonneg h₀
    simp only [invFact, if_pos h₀, if_pos h₁, he, Nat.factorial_succ, Nat.cast_mul, hc]
    have hn : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  · have hn : ¬ 0 ≤ a-1 := by omega
    rw [invFact, if_neg hn]
    by_cases hz : 0 ≤ a
    · have h : a = 0 := by omega
      simp [h]
    · simp [invFact, hz]

private def factMat {k : ℕ} (x : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  .of fun i j => invFact (x i - j.val)

private def down {k : ℕ} (x : Fin k → ℤ) (i : Fin k) : Fin k → ℤ :=
  Function.update x i (x i - 1)

/-- In each determinant monomial, shifting a row down multiplies it by the corresponding index difference. -/
private theorem fact_branch {k : ℕ} (x : Fin k → ℤ) :
    ∑ i, (factMat (down x i)).det =
      ((∑ i, (x i : ℚ)) - ∑ i : Fin k, (i.val : ℚ)) * (factMat x).det := by
  classical
  conv_lhs => arg 2; ext i; rw [← Matrix.det_transpose]
  conv_rhs => arg 2; rw [← Matrix.det_transpose]
  simp only [Matrix.det_apply', Matrix.transpose_apply, factMat, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  have hσ : (∑ i, ((σ i).val : ℚ)) = ∑ i : Fin k, (i.val : ℚ) :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [← hσ, ← sum_sub_distrib, sum_mul]
  simp only [← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc, mul_left_comm ((x a : ℚ) - (σ a).val)]
  apply congrArg (fun z : ℚ => ((Equiv.Perm.sign σ : ℤ) : ℚ) * z)
  let f : Fin k → ℚ := fun i => invFact (x i - (σ i).val)
  calc
    (∏ i, invFact (down x a i - (σ i).val)) =
        ∏ i, Function.update f a (((x a : ℚ) - (σ a).val) * f a) i := by
      apply prod_congr rfl
      intro i _
      by_cases h : i = a
      · subst i
        simp only [down, Function.update_self, f]
        rw [show x a - 1 - (σ a).val = (x a - (σ a).val) - 1 by ring,
          invFact_step, Int.cast_sub, Int.cast_natCast]
      · simp [down, h, f]
    _ = _ := by
      rw [prod_update_of_mem (s := univ) (mem_univ a), sdiff_singleton_eq_erase, mul_assoc]
      exact congrArg (fun z : ℚ => ((x a : ℚ) - (σ a).val) * z)
        (mul_prod_erase _ f (mem_univ a))

private theorem fact_identity (k : ℕ) :
    (factMat (fun i : Fin k => (i.val : ℤ))).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    simp [factMat, invFact]
  · intro i j h
    change i < j at h
    have h' : ¬ 0 ≤ (i.val : ℤ) - j.val := by
      exact not_le.mpr (sub_neg.mpr (by exact_mod_cast h))
    change invFact ((i.val : ℤ) - j.val) = 0
    exact if_neg h'

private theorem choose_fact (a b : ℕ) :
    (a.choose b : ℚ) = (a.factorial : ℚ) * invFact ((a : ℤ) - b) * (b.factorial : ℚ)⁻¹ := by
  by_cases h : b ≤ a
  · have h' : 0 ≤ (a : ℤ) - b := by omega
    have ht : ((a : ℤ) - b).toNat = a-b := by omega
    have hf : (a.choose b : ℚ) * (b.factorial : ℚ) * ((a-b).factorial : ℚ) =
        (a.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    rw [invFact, if_pos h', ht]
    field_simp
    linarith only [hf]
  · have h' : ¬ 0 ≤ (a : ℤ) - b := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : a < b), invFact, if_neg h']
    simp

private def factProd {k : ℕ} (x : Fin k → ℕ) : ℚ :=
  ∏ i, ((x i).factorial : ℚ)

private theorem factProd_pos {k : ℕ} (x : Fin k → ℕ) : 0 < factProd x := by
  exact prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (x i)

private theorem choose_fact_det {k : ℕ} (x : Fin k → ℕ) :
    (chooseMat x).det =
      factProd x * (factMat fun i => (x i : ℤ)).det / factProd (fun i : Fin k => i.val) := by
  let d : Fin k → ℚ := fun i => ((x i).factorial : ℚ)
  let e : Fin k → ℚ := fun i => (i.val.factorial : ℚ)⁻¹
  have he : chooseMat x =
      Matrix.diagonal d * factMat (fun i => (x i : ℤ)) * Matrix.diagonal e := by
    ext i j
    simpa [chooseMat, d, e, factMat, Matrix.diagonal_mul, Matrix.mul_diagonal] using
      choose_fact (x i) j.val
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [d, e, prod_inv_distrib, factProd, div_eq_mul_inv]


private def Removable (s : YoungDiagram) {k : ℕ} (i : Fin k) : Prop :=
  s.rowLen (i.rev.val+1) < s.rowLen i.rev

private abbrev Corners (s : YoungDiagram) (k : ℕ) :=
  {i : Fin k // Removable s i}

private def corner {s : YoungDiagram} {k : ℕ} (i : Corners s k) : ↥s.cells :=
  ⟨(i.1.rev.val, s.rowLen i.1.rev - 1), YoungDiagram.mem_iff_lt_rowLen.mpr
    (by have h := i.2; unfold Removable at h; omega)⟩

private theorem corner_row {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    {j : ℕ} (h : (corner i).val.2 < j) : (i.1.rev.val,j) ∉ s := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  change s.rowLen i.1.rev - 1 < j at h
  omega

private theorem corner_col {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    {r : ℕ} (h : (corner i).val.1 < r) : (r,(corner i).val.2) ∉ s := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  have hr := s.rowLen_anti (i.1.rev.val+1) r h
  have hi := i.2
  unfold Removable at hi
  change ¬s.rowLen i.1.rev - 1 < s.rowLen r
  omega

private def eraseCorner {s : YoungDiagram} {k : ℕ} (i : Corners s k) : YoungDiagram where
  cells := s.cells.erase (corner i).val
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨r,j⟩ ⟨hr : r ≤ a, hj : j ≤ b⟩ h
    simp only [mem_coe, mem_erase, YoungDiagram.mem_cells] at h ⊢
    refine ⟨?_, s.up_left_mem hr hj h.2⟩
    intro he
    have hr' := congrArg Prod.fst he
    have hj' := congrArg Prod.snd he
    change r = (corner i).val.1 at hr'
    change j = (corner i).val.2 at hj'
    subst r
    subst j
    rcases eq_or_lt_of_le hr with h₁ | h₁
    · rcases eq_or_lt_of_le hj with h₂ | h₂
      · exact h.1 (Prod.ext h₁.symm h₂.symm)
      · apply corner_row i h₂
        change (corner i).val.1 = a at h₁
        rw [show i.1.rev.val = a from h₁]
        exact h.2
    · exact corner_col i h₁ (s.up_left_mem le_rfl hj h.2)

private theorem erase_rows {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (hs : Rows s k) : Rows (eraseCorner i) k :=
  fun c h => hs c (mem_erase.mp h).2

private theorem erase_len {s : YoungDiagram} {k : ℕ} (i : Corners s k) (r : ℕ) :
    (eraseCorner i).rowLen r =
      if r = i.1.rev.val then s.rowLen r - 1 else s.rowLen r := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (r,j) ∈ s.cells.erase (corner i).val ↔ _
  rw [mem_erase, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  by_cases h : r = i.1.rev.val
  · subst r
    simp only [corner, Ne, Prod.mk.injEq, true_and, if_true]
    omega
  · rw [if_neg h]
    exact and_iff_right (fun he => h (congrArg Prod.fst he))

private theorem erase_beta {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    (fun j : Fin k => (beta (eraseCorner i) j : ℤ)) =
      down (fun j : Fin k => (beta s j : ℤ)) i.1 := by
  funext j
  by_cases h : j = i.1
  · subst j
    simp only [beta, erase_len, if_true, down, Function.update_self, Nat.cast_add]
    have hi := i.2
    unfold Removable at hi
    omega
  · have hn : j.rev.val ≠ i.1.rev.val :=
      fun he => h (Fin.rev_injective (Fin.ext he))
    simp only [beta, erase_len, hn, if_false, down, Function.update_of_ne h]

private theorem erase_card {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    (eraseCorner i).card + 1 = s.card := by
  exact card_erase_add_one (corner i).2

private def cornerLast {s : YoungDiagram} {k p : ℕ} (hs : Rows s k)
    (hp : s.card = p+1) (t : StandardTableau s.cells) : Corners s k := by
  let c := t.1.symm ((finCongr hp).symm (Fin.last p))
  have hc : (c.val.1,c.val.2) ∈ s := c.2
  have hl : ∀ b : ↥s.cells, ¬ t.1 c < t.1 b := by
    intro b hb
    have h' : (finCongr hp) (t.1 c) < (finCongr hp) (t.1 b) := hb
    have hlast : (finCongr hp) (t.1 c) = Fin.last p := by simp [c]
    rw [hlast] at h'
    exact (not_lt_of_ge (Fin.le_last _)) h'
  have hr : s.rowLen c.val.1 = c.val.2+1 := by
    have h₁ := YoungDiagram.mem_iff_lt_rowLen.mp hc
    suffices h : ¬ (c.val.1,c.val.2+1) ∈ s by
      rw [YoungDiagram.mem_iff_lt_rowLen] at h
      omega
    intro hh
    exact hl ⟨_,hh⟩ (t.2.1 c ⟨_,hh⟩ rfl (Nat.lt_succ_self _))
  have hv : s.rowLen (c.val.1+1) ≤ c.val.2 := by
    apply le_of_not_gt
    intro hh
    have he : (c.val.1+1,c.val.2) ∈ s := YoungDiagram.mem_iff_lt_rowLen.mpr hh
    exact hl ⟨_, he⟩ (t.2.2 c ⟨_,he⟩ rfl (Nat.lt_succ_self _))
  let r : Fin k := ⟨c.val.1, hs _ c.2⟩
  refine ⟨r.rev, ?_⟩
  unfold Removable
  rw [Fin.rev_rev]
  exact hv.trans_lt (hr.symm ▸ Nat.lt_succ_self _)

private theorem corner_cornerLast {s : YoungDiagram} {k p : ℕ} (hs : Rows s k)
    (hp : s.card = p+1) (t : StandardTableau s.cells) :
    corner (cornerLast hs hp t) = t.1.symm ((finCongr hp).symm (Fin.last p)) := by
  -- The largest label occupies the last cell of its row.
  let c := t.1.symm ((finCongr hp).symm (Fin.last p))
  have hrow : (corner (cornerLast hs hp t)).val.1 = c.val.1 := by
    change ((Fin.rev (Fin.rev (⟨c.val.1, hs _ c.2⟩ : Fin k))).val) = c.val.1
    simp
  have hr : s.rowLen c.val.1 = c.val.2+1 := by
    have h₁ := YoungDiagram.mem_iff_lt_rowLen.mp (show (c.val.1,c.val.2) ∈ s from c.2)
    suffices h : ¬ (c.val.1,c.val.2+1) ∈ s by
      rw [YoungDiagram.mem_iff_lt_rowLen] at h
      omega
    intro hh
    have hlt := t.2.1 c ⟨(c.val.1,c.val.2+1),hh⟩ rfl (Nat.lt_succ_self _)
    have h' : (finCongr hp) (t.1 c) < (finCongr hp) (t.1 ⟨_,hh⟩) := hlt
    have hlast : (finCongr hp) (t.1 c) = Fin.last p := by simp [c]
    rw [hlast] at h'
    exact (not_lt_of_ge (Fin.le_last _)) h'
  apply Subtype.ext
  apply Prod.ext hrow
  change s.rowLen (corner (cornerLast hs hp t)).val.1 - 1 = c.val.2
  rw [hrow, hr, Nat.add_sub_cancel]

private theorem corner_injective {s : YoungDiagram} {k : ℕ} :
    Function.Injective (corner (s := s) (k := k)) := by
  intro i j h
  exact Subtype.ext (Fin.rev_injective (Fin.ext (congrArg (fun c : ↥s.cells => c.val.1) h)))


private def erasedCell {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    ↥(eraseCorner i).cells ≃ {c : ↥s.cells // c ≠ corner i} where
  toFun c := ⟨⟨c.val, (mem_erase.mp c.2).2⟩,
    fun h => (mem_erase.mp c.2).1 (congrArg Subtype.val h)⟩
  invFun c := ⟨c.1.val, mem_erase.mpr ⟨fun h => c.2 (Subtype.ext h), c.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def lastLabel {s : YoungDiagram} {k : ℕ} (i : Corners s k) : Fin s.card :=
  (finCongr (erase_card i)) (Fin.last (eraseCorner i).card)

private def optionCell {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    Option ↥(eraseCorner i).cells ≃ ↥s.cells :=
  (erasedCell i).optionCongr.trans (Equiv.optionSubtypeNe (corner i))

private def optionLabel {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    Option (Fin (eraseCorner i).card) ≃ Fin s.card :=
  finSuccEquivLast.symm.trans (finCongr (erase_card i))

private theorem optionLabel_some {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (a : Fin (eraseCorner i).card) : (optionLabel i (some a)).val = a.val := by
  simp [optionLabel]

private theorem optionLabel_none {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    optionLabel i none = lastLabel i := by
  simp [optionLabel, lastLabel]

private theorem optionCell_none {s : YoungDiagram} {k : ℕ} (i : Corners s k) :
    optionCell i none = corner i := rfl

private theorem optionCell_some {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (c : ↥(eraseCorner i).cells) : (optionCell i (some c)).val = c.val := rfl

private theorem lastLabel_eq {s : YoungDiagram} {k p : ℕ} (i : Corners s k)
    (hp : s.card = p+1) : lastLabel i = (finCongr hp).symm (Fin.last p) := by
  apply Fin.ext
  change (eraseCorner i).card = p
  have := erase_card i
  omega

private def extendStd {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (t : StandardTableau (eraseCorner i).cells) : StandardTableau s.cells := by
  let e := (optionCell i).symm.trans (t.1.optionCongr.trans (optionLabel i))
  have hs : ∀ a : ↥(eraseCorner i).cells, (e (optionCell i (some a))).val = (t.1 a).val := by
    intro a
    simp [e, optionLabel_some]
  have hz : (e (optionCell i none)).val = (eraseCorner i).card := by
    simp [e, optionLabel_none, lastLabel]
  have hcompare (a b : ↥s.cells) :
      ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
        (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → e a < e b := by
    obtain ⟨a, rfl⟩ := (optionCell i).surjective a
    obtain ⟨b, rfl⟩ := (optionCell i).surjective b
    cases a with
    | none =>
      rw [optionCell_none]
      rintro (⟨he, hl⟩ | ⟨he, hl⟩)
      · exact (corner_row i hl (by
          rw [show i.1.rev.val = (optionCell i b).val.1 from he]
          exact (optionCell i b).2)).elim
      · exact (corner_col i hl (by rw [he]; exact (optionCell i b).2)).elim
    | some a =>
      cases b with
      | none =>
        intro _
        change (e (optionCell i (some a))).val < (e (optionCell i none)).val
        rw [hs, hz]
        exact (t.1 a).isLt
      | some b =>
        change _ → (e (optionCell i (some a))).val < (e (optionCell i (some b))).val
        rw [hs, hs]
        simp only [optionCell_some]
        rintro (⟨he, hl⟩ | ⟨he, hl⟩)
        · exact t.2.1 a b he hl
        · exact t.2.2 a b he hl
  exact ⟨e, fun a b he hl => hcompare a b (Or.inl ⟨he,hl⟩),
    fun a b he hl => hcompare a b (Or.inr ⟨he,hl⟩)⟩

private theorem extendStd_none {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (t : StandardTableau (eraseCorner i).cells) : (extendStd i t).1 (corner i) = lastLabel i := by
  rw [← optionCell_none i]
  simp [extendStd, optionLabel_none]

private theorem extendStd_some {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (t : StandardTableau (eraseCorner i).cells) (c : ↥(eraseCorner i).cells) :
    ((extendStd i t).1 (optionCell i (some c))).val = (t.1 c).val := by
  simp [extendStd, optionLabel_some]

private def reduceStd {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (t : StandardTableau s.cells) (ht : t.1 (corner i) = lastLabel i) :
    StandardTableau (eraseCorner i).cells := by
  let e := ((erasedCell i).trans (t.1.subtypeEquiv
    (p := (· ≠ corner i)) (q := (· ≠ lastLabel i)) (fun _ => by rw [← ht]; simp))).trans
      (((finCongr (erase_card i)).symm.subtypeEquiv
        (p := (· ≠ lastLabel i)) (q := (· ≠ Fin.last (eraseCorner i).card))
        (fun a => by
          change a ≠ (finCongr (erase_card i)) _ ↔ (finCongr (erase_card i)).symm a ≠ _
          exact not_congr (Equiv.symm_apply_eq (finCongr (erase_card i))).symm)).trans
          (finSuccAboveEquiv (Fin.last (eraseCorner i).card)).symm)
  have he (c : ↥(eraseCorner i).cells) : (e c).val = (t.1 (optionCell i (some c))).val := by
    simp [e, finSuccAboveEquiv_symm_apply_last, optionCell]
  refine ⟨e, ?_, ?_⟩
  · intro a b h₁ h₂
    change (e a).val < (e b).val
    rw [he, he]
    exact t.2.1 _ _ h₁ h₂
  · intro a b h₁ h₂
    change (e a).val < (e b).val
    rw [he, he]
    exact t.2.2 _ _ h₁ h₂

private theorem reduceStd_some {s : YoungDiagram} {k : ℕ} (i : Corners s k)
    (t : StandardTableau s.cells) (ht : t.1 (corner i) = lastLabel i)
    (c : ↥(eraseCorner i).cells) :
    ((reduceStd i t ht).1 c).val = (t.1 (optionCell i (some c))).val := by
  simp [reduceStd, finSuccAboveEquiv_symm_apply_last, optionCell]

private noncomputable def standardBranch {s : YoungDiagram} {k p : ℕ}
    (hs : Rows s k) (hp : s.card = p+1) :
    (Σ i : Corners s k, StandardTableau (eraseCorner i).cells) ≃ StandardTableau s.cells := by
  classical
  refine Equiv.ofBijective (fun a => extendStd a.1 a.2) ⟨?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    change extendStd i u = extendStd j v at h
    have hc : corner i = corner j := by
      apply (extendStd i u).1.injective
      rw [extendStd_none, h, extendStd_none, lastLabel_eq i hp, lastLabel_eq j hp]
    have hi := corner_injective hc
    subst j
    congr 1
    apply Subtype.ext
    ext c
    rw [← extendStd_some i u, h, extendStd_some]
  · intro t
    let i := cornerLast hs hp t
    have hi : t.1 (corner i) = lastLabel i := by
      rw [lastLabel_eq i hp, show corner i = _ from corner_cornerLast hs hp t,
        Equiv.apply_symm_apply]
    refine ⟨⟨i, reduceStd i t hi⟩, ?_⟩
    change extendStd i (reduceStd i t hi) = t
    apply Subtype.ext
    ext a
    obtain ⟨a, rfl⟩ := (optionCell i).surjective a
    cases a with
    | none => rw [optionCell_none, extendStd_none, hi]
    | some a => exact (extendStd_some i _ a).trans (reduceStd_some i t hi a)


private theorem invalid_down_zero {s : YoungDiagram} {k : ℕ} (hs : Rows s k)
    (i : Fin k) (hi : ¬ Removable s i) :
    (factMat (down (fun j => (beta s j : ℤ)) i)).det = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    revert hi
    refine Fin.cases ?_ (fun a ha => ?_) i
    · intro hi
      have hrev : (0 : Fin (k+1)).rev.val = k := by simp
      have h := row_zero hs (show k+1 ≤ k+1 by rfl)
      have h' : s.rowLen k = 0 := by
        unfold Removable at hi
        rw [hrev, h] at hi
        omega
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro j
      have hx : beta s (0 : Fin (k+1)) = 0 := by simp only [beta, hrev, h', Fin.val_zero, add_zero]
      have hneg : ¬ (0 : ℤ) ≤ -1 - j.val := by omega
      simp only [factMat, Matrix.of_apply, down, Function.update_self, hx, Nat.cast_zero,
        zero_sub, invFact, if_neg hneg]
    · have hEq : s.rowLen a.rev = s.rowLen (a.rev.val+1) := by
        have hrev : a.succ.rev.val = a.rev.val := by simp
        unfold Removable at ha
        rw [hrev] at ha
        exact (s.rowLen_anti _ _ (Nat.le_succ _)).antisymm (Nat.le_of_not_gt ha) |>.symm
      have hne : a.succ ≠ a.castSucc := fun h =>
        (Nat.succ_ne_self a.val) (congrArg Fin.val h)
      apply Matrix.det_zero_of_row_eq hne
      funext j
      simp only [factMat, Matrix.of_apply, down, Function.update_self,
        Function.update_of_ne hne.symm, beta_castSucc, beta_succ, Nat.cast_add, Nat.cast_one, hEq]
      congr 1
      ring

private theorem sum_beta {s : YoungDiagram} {k : ℕ} (hs : Rows s k) :
    (∑ i : Fin k, (beta s i : ℚ)) - ∑ i : Fin k, (i.val : ℚ) = s.card := by
  have he : (∑ i : Fin k, (s.rowLen i.rev : ℚ)) = ∑ i : Fin k, (s.rowLen i : ℚ) :=
    Fintype.sum_equiv (Fin.revPerm : Fin k ≃ Fin k) _ _ (fun _ => rfl)
  simp only [beta, Nat.cast_add, sum_add_distrib, add_sub_cancel_right, he, card_rows hs,
    Nat.cast_sum]

/-- The reciprocal factorial determinant satisfies the corner-deletion recurrence after multiplication by the diagram size factorial. -/
private theorem st_formula (k : ℕ) (s : YoungDiagram) (hs : Rows s k) :
    (st s.cells : ℚ) = (s.card.factorial : ℚ) *
      (factMat fun i : Fin k => (beta s i : ℤ)).det := by
  classical
  generalize hp : s.card = p
  induction p generalizing s with
  | zero =>
    have hz : ∀ i, s.rowLen i = 0 := by
      intro i
      by_contra ht
      have hc : (i,0) ∈ s := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero ht)
      have hh : 0 < s.card := card_pos.mpr ⟨_,hc⟩
      omega
    have hmat : (factMat fun i : Fin k => (beta s i : ℤ)) =
        factMat (fun i : Fin k => (i.val : ℤ)) := by
      congr 1
      funext i
      simp [beta, hz]
    have hn (a : ↥s.cells) : False := by
      have h := card_pos.mpr ⟨_,a.2⟩
      change 0 < s.card at h
      omega
    let : Unique (StandardTableau s.cells) :=
      { default := ⟨Equiv.ofBijective (fun a => (hn a).elim) ⟨
          fun a _ _ => (hn a).elim, fun a => (Nat.not_lt_zero _ (hp ▸ (show a.val < s.card from a.isLt))).elim⟩,
          fun a => (hn a).elim, fun a => (hn a).elim⟩
        uniq := fun _ => Subtype.ext (Equiv.ext (fun a => (hn a).elim)) }
    simp [st, hmat, fact_identity]
  | succ p ih =>
    rw [st, ← Fintype.card_congr (standardBranch hs hp), Fintype.card_sigma, Nat.cast_sum]
    change (∑ i : Corners s k, (st (eraseCorner i).cells : ℚ)) = _
    have hc (i : Corners s k) : (eraseCorner i).card = p := by
      have h := erase_card i
      omega
    have hRec (i : Corners s k) :
        (st (eraseCorner i).cells : ℚ) = (p.factorial : ℚ) *
          (factMat (down (fun j => (beta s j : ℤ)) i.1)).det := by
      rw [ih _ (erase_rows i hs) (hc i), erase_beta]
    simp_rw [hRec]
    rw [← mul_sum]
    have he : (∑ i : Corners s k, (factMat (down (fun j => (beta s j : ℤ)) i.1)).det) =
        ∑ i : Fin k, (factMat (down (fun j => (beta s j : ℤ)) i)).det := by
      rw [← sum_subtype (univ.filter (Removable s : Fin k → Prop)) (by simp)
        (fun i => (factMat (down (fun j => (beta s j : ℤ)) i)).det)]
      exact sum_subset (filter_subset _ _) fun i _ hi => invalid_down_zero hs i (by simpa using hi)
    rw [he, fact_branch]
    simp only [Int.cast_natCast, sum_beta hs, hp, Nat.factorial_succ, Nat.cast_mul]
    ring


private def reflect {k : ℕ} (L : ℕ) (x : Fin k → ℕ) (i : Fin k) : ℕ :=
  L - x i.rev

private theorem reflect_bound {k L : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    reflect L x i ≤ L := Nat.sub_le _ _

private theorem reflect_strict {k L : ℕ} {x : Fin k → ℕ}
    (hx : StrictMono x) (hb : ∀ i, x i ≤ L) : StrictMono (reflect L x) := by
  intro i j h
  have he := hx (Fin.rev_lt_rev.mpr h)
  have := hb i.rev
  unfold reflect
  omega

private theorem reflect_involution {k L : ℕ} {x : Fin k → ℕ} (hb : ∀ i, x i ≤ L) :
    reflect L (reflect L x) = x := by
  funext i
  simp only [reflect, Fin.rev_rev]
  have := hb i
  omega

private theorem rev_castSucc {k : ℕ} (i : Fin k) : i.castSucc.rev = i.rev.succ := by
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

private theorem rev_succ {k : ℕ} (i : Fin k) : i.succ.rev = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

private theorem inter_bounds {k L : ℕ} {x : Fin (k+1) → ℕ} (hb : ∀ i, x i ≤ L)
    (y : Inter x) (i : Fin k) : (y i).val ≤ L-1 := by
  have h := (mem_Ico.mp (y i).2).2
  have := hb i.succ
  omega

private theorem inter_strict {k : ℕ} {x : Fin (k+1) → ℕ} (hx : StrictMono x)
    (y : Inter x) : StrictMono (fun i => (y i).val) := by
  intro i j h
  have hm : i.succ ≤ j.castSucc := h
  exact (mem_Ico.mp (y i).2).2.trans_le
    ((hx.monotone hm).trans (mem_Ico.mp (y j).2).1)

private def reflectInter {k L : ℕ} {x : Fin (k+1) → ℕ} (hb : ∀ i, x i ≤ L)
    (y : Inter x) : Inter (reflect L x) := fun i =>
  ⟨reflect (L-1) (fun j => (y j).val) i, by
    have h₁ := (mem_Ico.mp (y i.rev).2).1
    have h₂ := (mem_Ico.mp (y i.rev).2).2
    have ha := hb i.rev.succ
    rw [mem_Ico]
    simp only [reflect, rev_castSucc, rev_succ]
    omega⟩

private noncomputable def interReflectEquiv {k L : ℕ} {x : Fin (k+1) → ℕ}
    (hb : ∀ i, x i ≤ L) : Inter x ≃ Inter (reflect L x) := by
  refine Equiv.ofBijective (reflectInter hb) ⟨?_, ?_⟩
  · intro y z h
    have hv (i : Fin k) := congrArg (fun w : Inter (reflect L x) => (w i.rev).val) h
    funext i
    apply Subtype.ext
    have he := hv i
    change L-1 - (y i.rev.rev).val = L-1 - (z i.rev.rev).val at he
    have h₁ := inter_bounds hb y i.rev.rev
    have h₂ := inter_bounds hb z i.rev.rev
    have h' : (y i.rev.rev).val = (z i.rev.rev).val := by omega
    have heq := congrArg (fun j => (y j).val = (z j).val) (Fin.rev_rev i)
    exact Eq.mp heq h'
  · intro y
    have hr := reflect_involution hb
    let zv := reflectInter (reflect_bound x) y
    have hz (i : Fin k) : (zv i).val ∈ Ico (x i.castSucc) (x i.succ) := by
      have h := (zv i).2
      have he := mem_Ico.mp h
      rw [mem_Ico]
      exact ⟨(congrFun hr i.castSucc).symm.trans_le he.1,
        he.2.trans_eq (congrFun hr i.succ)⟩
    refine ⟨fun i => ⟨(zv i).val, hz i⟩, ?_⟩
    funext i
    apply Subtype.ext
    change L-1 - (L-1 - (y i.rev.rev).val) = (y i).val
    have h := inter_bounds (reflect_bound x) y i.rev.rev
    have he := congrArg (fun j => (y j).val) (Fin.rev_rev i)
    change (y i.rev.rev).val = (y i).val at he
    omega

/-- Reflection reverses the interlacing intervals and preserves the binomial determinant. -/
private theorem choose_reflect {k L : ℕ} (x : Fin k → ℕ)
    (hx : StrictMono x) (hb : ∀ i, x i ≤ L) :
    (chooseMat (reflect L x)).det = (chooseMat x).det := by
  induction k generalizing L with
  | zero => rw [Matrix.det_fin_zero, Matrix.det_fin_zero]
  | succ k ih =>
    rw [choose_branch _ (reflect_strict hx hb), choose_branch _ hx]
    symm
    apply Fintype.sum_equiv (interReflectEquiv hb)
    intro y
    exact (ih (fun i => (y i).val) (inter_strict hx y) (inter_bounds hb y)).symm


private theorem mem_rectangle {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ rectangle m n ↔ c.1 < m ∧ c.2 < n := by
  simp [rectangle]

private def rectShape (m n : ℕ) : YoungDiagram where
  cells := rectangle m n
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨ha : a ≤ i, hb : b ≤ j⟩ h
    obtain ⟨hi,hj⟩ := mem_rectangle.mp h
    exact mem_rectangle.mpr ⟨ha.trans_lt hi, hb.trans_lt hj⟩

private theorem rectRows (m n : ℕ) : Rows (rectShape m n) m :=
  fun _ hc => (mem_rectangle.mp hc).1

private theorem rectLen {m n : ℕ} (i : Fin m) : (rectShape m n).rowLen i = n := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  exact mem_rectangle.trans (and_iff_right i.isLt)

private theorem subset_rows {m n : ℕ} {s : YoungDiagram} (h : s.cells ⊆ rectangle m n) :
    Rows s m :=
  fun _ hc => (mem_rectangle.mp (h hc)).1

private theorem transpose_subset {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) : s.transpose.cells ⊆ rectangle n m := by
  intro c hc
  exact mem_rectangle.mpr (mem_rectangle.mp (h (YoungDiagram.mem_transpose.mp hc))).symm

private theorem row_bound {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) (i : ℕ) : s.rowLen i ≤ n := by
  apply le_of_not_gt
  intro h'
  exact (lt_irrefl n) (mem_rectangle.mp
    (h (YoungDiagram.mem_iff_lt_rowLen.mpr h' : (i,n) ∈ s))).2

private theorem col_bound {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) (i : ℕ) : s.colLen i ≤ m := by
  rw [← YoungDiagram.rowLen_transpose]
  exact row_bound (transpose_subset h) i

/-- Transpose the skew complement and rotate it by half a turn to obtain a straight diagram. -/
private def dualShape (m n : ℕ) (s : YoungDiagram) : YoungDiagram :=
  ofRows (fun i : Fin n => m - s.colLen i.rev) (by
    intro i j hij
    exact Nat.sub_le_sub_left (s.colLen_anti _ _ (Fin.rev_le_rev.mpr hij)) _)

private theorem dualRows (m n : ℕ) (s : YoungDiagram) : Rows (dualShape m n s) n :=
  rows_ofRows

private theorem dualLen {m n : ℕ} {s : YoungDiagram} (i : Fin n) :
    (dualShape m n s).rowLen i = m - s.colLen i.rev :=
  rowLen_ofRows i

private theorem dualBeta {m n : ℕ} {s : YoungDiagram} (i : Fin n) :
    beta (dualShape m n s) i = (m - s.colLen i) + i.val := by
  rw [beta, dualLen, Fin.rev_rev]

private theorem dualBeta_reflect {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    (beta (dualShape m n s) : Fin n → ℕ) =
      reflect (m+n-1) (beta s.transpose) := by
  funext i
  rw [dualBeta]
  simp only [reflect, beta, Fin.rev_rev, YoungDiagram.rowLen_transpose, Fin.val_rev]
  have := col_bound h i
  have := i.isLt
  omega

private theorem ss_dual {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    ss (dualShape m n s) n = ss s.transpose n := by
  apply Nat.cast_inj (R := ℚ).mp
  rw [ss_formula n _ (dualRows m n s), ss_formula n _ (subset_rows (transpose_subset h)),
    dualBeta_reflect h]
  apply choose_reflect _ (beta_strict _ _)
  intro i
  simp only [beta, YoungDiagram.rowLen_transpose]
  have := col_bound h i.rev
  have := i.isLt
  omega

private theorem ss_rect (m n : ℕ) : ss (rectShape m n) m = 1 := by
  let : Unique (BoundedTableau (rectShape m n) m) :=
    { default := ⟨SemistandardYoungTableau.highestWeight _, by
        intro c hc
        have hcell : c ∈ rectShape m n := hc
        change (if c ∈ rectShape m n then c.1 else 0) < m
        rw [if_pos hcell]
        exact (mem_rectangle.mp hc).1⟩
      uniq := by
        intro t
        apply Subtype.ext
        apply SemistandardYoungTableau.ext
        intro i j
        change t.1 i j = if (i,j) ∈ rectShape m n then i else 0
        split_ifs with hc
        · have hb := (mem_rectangle.mp hc)
          have hu : ∀ a, i ≤ a → a < m → t.1 a j + (m-1-a) < m := by
            intro a hai ham
            induction' ha : m-1-a with d ih generalizing a
            · have hh : t.1 a j < m := t.2 (a,j) (mem_rectangle.mpr ⟨ham,hb.2⟩)
              omega
            · have hnext : a+1 < m := by omega
              have hc' : (a+1,j) ∈ rectShape m n := mem_rectangle.mpr ⟨hnext,hb.2⟩
              have hlt : t.1 a j < t.1 (a+1) j :=
                t.1.col_strict (Nat.lt_succ_self _) hc'
              have hih := ih (a+1) (by omega) hnext (by omega)
              omega
          have hd := entry_ge_row t.1 hc
          have := hu i le_rfl hb.1
          omega
        · exact t.1.zeros hc }
  exact Fintype.card_unique

private def rotateSwap (m n : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (n-1-c.2, m-1-c.1)

private theorem dual_mem {m n : ℕ} {s : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ (dualShape m n s).cells ↔ c ∈ rectangle n m ∧ rotateSwap n m c ∉ s := by
  rcases c with ⟨i,j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  simp only [mem_rectangle, rotateSwap, YoungDiagram.mem_iff_lt_colLen]
  by_cases hi : i < n
  · have hh := dualLen (m := m) (s := s) (⟨i,hi⟩ : Fin n)
    have hrev : (⟨i,hi⟩ : Fin n).rev.val = n-1-i := by
      simp only [Fin.val_rev]
      omega
    rw [hrev] at hh
    rw [hh]
    omega
  · rw [row_zero (dualRows m n s) (Nat.le_of_not_gt hi)]
    omega

private theorem rotate_rect {m n : ℕ} {c : ℕ × ℕ} (h : c ∈ rectangle m n) :
    rotateSwap m n c ∈ rectangle n m := by
  obtain ⟨hi,hj⟩ := mem_rectangle.mp h
  exact mem_rectangle.mpr ⟨by change n-1-c.2 < n; omega, by change m-1-c.1 < m; omega⟩

private theorem rotate_rotate {m n : ℕ} {c : ℕ × ℕ} (h : c ∈ rectangle m n) :
    rotateSwap n m (rotateSwap m n c) = c := by
  obtain ⟨hi,hj⟩ := mem_rectangle.mp h
  apply Prod.ext
  · change m-1-(m-1-c.1) = c.1
    omega
  · change n-1-(n-1-c.2) = c.2
    omega

private def dualCells (m n : ℕ) (s : YoungDiagram) :
    ↥(rectangle m n \ s.cells) ≃ ↥(dualShape m n s).cells where
  toFun c := ⟨rotateSwap m n c.val, by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp c.2
    exact dual_mem.mpr ⟨rotate_rect h₁, by simpa only [rotate_rotate h₁, YoungDiagram.mem_cells] using h₂⟩⟩
  invFun c := ⟨rotateSwap n m c.val, by
    obtain ⟨h₁,h₂⟩ := dual_mem.mp c.2
    exact mem_sdiff.mpr ⟨rotate_rect h₁,h₂⟩⟩
  left_inv c := Subtype.ext (rotate_rotate (mem_sdiff.mp c.2).1)
  right_inv c := Subtype.ext (rotate_rotate (dual_mem.mp c.2).1)


private def Before (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)

private theorem std_iff_before {s : Finset (ℕ × ℕ)} (t : ↥s ≃ Fin s.card) :
    ((∀ a b : ↥s, a.val.1 = b.val.1 → a.val.2 < b.val.2 → t a < t b) ∧
      (∀ a b : ↥s, a.val.2 = b.val.2 → a.val.1 < b.val.1 → t a < t b)) ↔
      ∀ a b : ↥s, Before a.val b.val → t a < t b := by
  constructor
  · intro h a b hab
    rcases hab with ⟨he,hl⟩ | ⟨he,hl⟩
    · exact h.1 a b he hl
    · exact h.2 a b he hl
  · intro h
    exact ⟨fun a b he hl => h a b (Or.inl ⟨he,hl⟩),
      fun a b he hl => h a b (Or.inr ⟨he,hl⟩)⟩

private theorem dual_card (m n : ℕ) (s : YoungDiagram) :
    (rectangle m n \ s.cells).card = (dualShape m n s).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (dualCells m n s)

private theorem rotate_before {m n : ℕ} {a b : ℕ × ℕ}
    (ha : a ∈ rectangle m n) (hb : b ∈ rectangle m n) :
    Before (rotateSwap m n b) (rotateSwap m n a) ↔ Before a b := by
  obtain ⟨ha₁,ha₂⟩ := mem_rectangle.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_rectangle.mp hb
  unfold Before rotateSwap
  dsimp only
  omega

private def dualStd (m n : ℕ) (s : YoungDiagram) :
    StandardTableau (rectangle m n \ s.cells) ≃ StandardTableau (dualShape m n s).cells := by
  let e := dualCells m n s
  let l := Fin.revPerm.trans (finCongr (dual_card m n s))
  unfold StandardTableau
  apply Equiv.subtypeEquiv (Equiv.equivCongr e l)
  intro t
  rw [std_iff_before, std_iff_before]
  have hlabel (a b : Fin (rectangle m n \ s.cells).card) : l b < l a ↔ a < b := by
    change b.rev < a.rev ↔ a < b
    exact Fin.rev_lt_rev
  have he (a b : ↥(rectangle m n \ s.cells)) :
      Before (e b).val (e a).val ↔ Before a.val b.val :=
    rotate_before (mem_sdiff.mp a.2).1 (mem_sdiff.mp b.2).1
  constructor
  · intro h a b hab
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have hh := h b a ((he b a).mp hab)
    change l (t (e.symm (e a))) < l (t (e.symm (e b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (hlabel (t b) (t a)).mpr hh
  · intro h a b hab
    have hh := h (e b) (e a) ((he a b).mpr hab)
    change l (t (e.symm (e b))) < l (t (e.symm (e a))) at hh
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hh
    exact (hlabel (t a) (t b)).mp hh

private theorem beta_disjoint {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) (i : Fin m) (j : Fin n) :
    beta s i ≠ beta (dualShape m n s) j := by
  rw [beta, dualBeta]
  have hi := i.isLt
  have hr : i.rev.val + i.val + 1 = m := by simp only [Fin.val_rev]; omega
  have hc := col_bound h j
  have hm : j.val < s.rowLen i.rev ↔ i.rev.val < s.colLen j :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  by_cases hmem : j.val < s.rowLen i.rev
  · have := hm.mp hmem
    omega
  · have := mt hm.mpr hmem
    omega

private theorem beta_images_disjoint {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    Disjoint (univ.image (beta s : Fin m → ℕ))
      (univ.image (beta (dualShape m n s) : Fin n → ℕ)) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,hj⟩ := mem_image.mp hb
  exact beta_disjoint h i j hj.symm

/-- The shifted row lengths of the two straight diagrams partition the indices from zero to one below the sum of the rectangle dimensions. -/
private theorem beta_union {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    (univ.image (beta s : Fin m → ℕ)) ∪
      (univ.image (beta (dualShape m n s) : Fin n → ℕ)) = range (m+n) := by
  classical
  apply eq_of_subset_of_card_le
  · intro a ha
    rw [mem_union] at ha
    rw [mem_range]
    rcases ha with ha | ha
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      have := row_bound h i.rev
      have := i.isLt
      unfold beta
      omega
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      have := j.isLt
      rw [dualBeta]
      omega
  · rw [card_range, card_union_of_disjoint (beta_images_disjoint h),
      card_image_of_injective _ (beta_strict s m).injective,
      card_image_of_injective _ (beta_strict _ n).injective]
    simp

private theorem factProd_partition {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    factProd (beta s : Fin m → ℕ) * factProd (beta (dualShape m n s) : Fin n → ℕ) =
      factProd (beta (rectShape m n) : Fin m → ℕ) * factProd (fun i : Fin n => i.val) := by
  classical
  calc
    _ = ∏ a ∈ range (m+n), (a.factorial : ℚ) := by
      rw [← beta_union h, prod_union (beta_images_disjoint h),
        prod_image (beta_strict s m).injective.injOn, prod_image (beta_strict _ n).injective.injOn]
      rfl
    _ = _ := by
      rw [add_comm m n, prod_range_add, mul_comm]
      unfold factProd
      simp only [beta, rectLen]
      rw [Fin.prod_univ_eq_prod_range (fun x => ((n+x).factorial : ℚ)),
        Fin.prod_univ_eq_prod_range (fun x => (x.factorial : ℚ))]

private theorem ratio_formula {s : YoungDiagram} {k : ℕ} (hs : Rows s k) :
    (ss s k : ℚ) =
      factProd (beta s : Fin k → ℕ) * (st s.cells : ℚ) /
        ((s.card.factorial : ℚ) * factProd (fun i : Fin k => i.val)) := by
  rw [ss_formula k s hs, choose_fact_det, st_formula k s hs]
  have hf : (s.card.factorial : ℚ) ≠ 0 := by positivity
  have hd := (factProd_pos (fun i : Fin k => i.val)).ne'
  field_simp

private theorem card_rect (m n : ℕ) : (rectShape m n).card = m*n := by
  change (rectangle m n).card = m*n
  simp [rectangle]

private theorem count_identity {m n : ℕ} {s : YoungDiagram}
    (h : s.cells ⊆ rectangle m n) :
    ss s m * (ss s.transpose n * st (rectangle m n)) =
      (m*n).choose s.card * (st s.cells * st (rectangle m n \ s.cells)) := by
  have hc : s.card ≤ m*n := (card_le_card h).trans_eq (card_rect m n)
  have he : (dualShape m n s).card = m*n-s.card := by
    rw [← dual_card, card_sdiff_of_subset h]
    exact congrArg (· - s.card) (card_rect m n)
  have hst : st (rectangle m n \ s.cells) = st (dualShape m n s).cells :=
    Fintype.card_congr (dualStd m n s)
  have hchoose : ((m*n).choose s.card : ℚ) * (s.card.factorial : ℚ) *
      (((m*n-s.card).factorial : ℕ) : ℚ) = ((m*n).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hc
  apply Nat.cast_inj (R := ℚ).mp
  simp only [Nat.cast_mul]
  rw [hst, ← ss_dual h, ratio_formula (subset_rows h), ratio_formula (dualRows m n s), he]
  have hrect := ratio_formula (rectRows m n)
  rw [ss_rect, Nat.cast_one, card_rect] at hrect
  change (1 : ℚ) = _ * (st (rectangle m n) : ℚ) / _ at hrect
  have hm := (factProd_pos (fun i : Fin m => i.val)).ne'
  have hn := (factProd_pos (fun i : Fin n => i.val)).ne'
  have hr := (factProd_pos (beta (rectShape m n) : Fin m → ℕ)).ne'
  have hp : (s.card.factorial : ℚ) ≠ 0 := by positivity
  have hq : ((m*n-s.card).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (by positivity) hm), one_mul] at hrect
  have hrect' : (st (rectangle m n) : ℚ) =
      ((m*n).factorial : ℚ) * factProd (fun i : Fin m => i.val) /
        factProd (beta (rectShape m n) : Fin m → ℕ) := by
    apply (eq_div_iff hr).mpr
    rw [mul_comm, ← hrect]
  rw [hrect', ← hchoose]
  field_simp
  linear_combination
    (((m*n).choose s.card : ℚ) * (st s.cells : ℚ) *
      (st (dualShape m n s).cells : ℚ)) * factProd_partition h

end OMA.Mo270482

open OMA.S_mo_270482 OMA.Mo270482 in
theorem OMA.solution : type_of% @OMA.S_mo_270482.main := by
  intro m n _ _ shape h
  classical
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_prod, Fintype.card_coe, card_powersetCard]
  change ss shape m * (ss shape.transpose n * st (rectangle m n)) =
    (rectangle m n).card.choose shape.card *
      (st shape.cells * st (rectangle m n \ shape.cells))
  rw [show (rectangle m n).card = m*n from card_rect m n]
  exact count_identity h
