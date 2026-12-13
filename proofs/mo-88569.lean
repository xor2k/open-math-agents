import OMAStatements.S_mo_88569
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_88569

namespace OMA.Mo88569

private def Cut (f : Nat → Nat) (p : Nat) : Prop :=
  (∀ i, i < p → p ≤ f i) ∧ f p ≤ p

private theorem durfee_mem {f : Nat → Nat} (hf : Antitone f) (n i : Nat) :
    i < durfeeUpTo f n ↔ i < n ∧ i < f i := by
  induction n with
  | zero => simp [durfeeUpTo]
  | succ n ih =>
    rw [durfeeUpTo]
    split
    · rename_i h
      constructor
      · intro hi
        have hle : i ≤ n := by omega
        have := hf hle
        exact ⟨hi, by omega⟩
      · exact And.left
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨hi, hi'⟩
        exact ⟨by omega, hi'⟩
      · rintro ⟨hi, hi'⟩
        refine ⟨?_, hi'⟩
        by_contra hn
        have he : i = n := by omega
        subst i
        omega

private theorem durfee_diag {f : Nat → Nat} {n : Nat} (hf : IsPartition f n)
    (i : Nat) : i < durfeeUpTo f n ↔ i < f i := by
  rw [durfee_mem (antitone_nat_of_succ_le hf.1)]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  by_contra h
  rw [hf.2 i (by omega)] at hi
  omega

private theorem durfee_bound {f : Nat → Nat} {n : Nat} (hf : Antitone f) :
    durfeeUpTo f n ≤ n := by
  by_contra h
  exact (Nat.lt_irrefl n) ((durfee_mem hf n n).1 (by omega)).1

private theorem durfee_cut {f : Nat → Nat} {n : Nat} (hf : IsPartition f n) :
    Cut f (durfeeUpTo f n) := by
  let p := durfeeUpTo f n
  change Cut f p
  have hm := antitone_nat_of_succ_le hf.1
  constructor
  · intro i hi
    have hl : p - 1 < p := by omega
    have hd := (durfee_diag hf (p - 1)).1 hl
    have := hm (show i ≤ p - 1 by omega)
    omega
  · by_contra h
    exact (Nat.lt_irrefl p) ((durfee_diag hf p).2 (by omega))

private theorem cut_unique {f : Nat → Nat} {p q : Nat} (hp : Cut f p)
    (hq : Cut f q) : p = q := by
  have h₁ := hp.2
  have h₂ := hq.2
  rcases lt_trichotomy p q with h | h | h
  · have := hq.1 p h
    omega
  · exact h
  · have := hp.1 q h
    omega

private theorem cut_tail {f : Nat → Nat} {p i : Nat} (hf : Antitone f)
    (hp : Cut f p) (hi : p ≤ i) : f i ≤ p :=
  (hf hi).trans hp.2

private theorem plus_partition {f : Nat → Nat} {n p : Nat}
    (hf : IsPartition f n) (hp : Cut f p) (hpn : p ≤ n) :
    IsPartition (lamPlusParts f p) (n + 1) := by
  have hm := antitone_nat_of_succ_le hf.1
  constructor
  · intro i
    rcases lt_trichotomy (i + 1) p with h | h | h
    · simpa [lamPlusParts, h, show i < p by omega] using
        Nat.add_le_add_right (hf.1 i) 1
    · have hi : i < p := by omega
      have := hp.1 i hi
      simp only [lamPlusParts, h, hi, if_pos, lt_irrefl, if_false]
      omega
    · by_cases hi : i = p
      · subst i
        have hb := hp.2
        simp [lamPlusParts, show ¬ p + 1 < p by omega]
        omega
      · have hb := hm (show i - 1 ≤ i by omega)
        simpa [lamPlusParts, show ¬ i + 1 < p by omega,
          show i + 1 ≠ p by omega, show ¬ i < p by omega, hi] using hb
  · intro i hi
    simp [lamPlusParts, show ¬ i < p by omega, show i ≠ p by omega,
      hf.2 (i - 1) (by omega)]

private theorem plus_geometry (f : Nat → Nat) (p i j : Nat) :
    InDiag (lamPlusParts f p) i j ↔
      (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
      (i = p ∧ j ≤ p) ∨ (p < i ∧ InDiag f (i - 1) j) := by
  rcases lt_trichotomy i p with h | h | h
  · simp [InDiag, lamPlusParts, h, ne_of_lt h, not_lt_of_gt h]
    omega
  · subst i
    simp [InDiag, lamPlusParts, Nat.lt_succ_iff]
  · simp [InDiag, lamPlusParts, h, ne_of_gt h, not_lt_of_gt h]

private theorem plus_cut {f : Nat → Nat} {p : Nat} (hp : Cut f p) :
    Cut (lamPlusParts f p) (p + 1) := by
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ p by omega) with h | rfl
    · simpa [lamPlusParts, h] using Nat.add_le_add_right (hp.1 i h) 1
    · simp [lamPlusParts]
  · have hb := hp.2
    simpa [lamPlusParts, show ¬ p + 1 < p by omega] using Nat.le_succ_of_le hb

private theorem plus_prefix (f : Nat → Nat) (p n : Nat) (hn : n ≤ p) :
    sumUpTo (lamPlusParts f p) n = sumUpTo f n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih (by omega), lamPlusParts, if_pos (show n < p by omega)]
    omega

private theorem plus_sum (f : Nat → Nat) (p n : Nat) (hn : p ≤ n) :
    sumUpTo (lamPlusParts f p) (n + 1) = sumUpTo f n + 2 * p + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [sumUpTo, plus_prefix f p p (Nat.le_refl p), lamPlusParts,
      lt_irrefl, if_false, if_true]
    omega
  | succ n hn ih =>
    change sumUpTo (lamPlusParts f p) (n + 1) + lamPlusParts f p (n + 1) =
      sumUpTo f n + f n + 2 * p + 1
    rw [ih]
    simp only [lamPlusParts, if_neg (show ¬ n + 1 < p by omega),
      if_neg (show n + 1 ≠ p by omega), Nat.add_sub_cancel]
    omega

private theorem conj_mem {f : Nat → Nat} (hf : Antitone f) (n i j : Nat) :
    i < conjParts f n j ↔ i < n ∧ j < f i := by
  induction n generalizing i with
  | zero => simp [conjParts]
  | succ n ih =>
    rw [conjParts]
    by_cases h : j < f n
    · have he : conjParts f n j = n := by
        apply Nat.le_antisymm
        · by_contra hc
          have := ((ih n).1 (show n < conjParts f n j from by omega)).1
          omega
        · by_contra hc
          have hlt : conjParts f n j < n := by omega
          have hj := lt_of_lt_of_le h (hf (Nat.le_of_lt hlt))
          have := (ih _).2 ⟨hlt, hj⟩
          omega
      simp only [if_pos h, he]
      exact ⟨fun hi => ⟨hi, lt_of_lt_of_le h (hf (by omega))⟩, And.left⟩
    · simp only [if_neg h, Nat.add_zero, ih i]
      constructor
      · rintro ⟨hi, hij⟩
        exact ⟨by omega, hij⟩
      · rintro ⟨hi, hij⟩
        exact ⟨by
          have hne : i ≠ n := fun he => h (he ▸ hij)
          omega, hij⟩

private theorem conj_diag {f : Nat → Nat} {n : Nat} (hf : IsPartition f n)
    (i j : Nat) : InDiag (conjParts f n) j i ↔ InDiag f i j := by
  change i < conjParts f n j ↔ j < f i
  rw [conj_mem (antitone_nat_of_succ_le hf.1)]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hn
  rw [hf.2 i (by omega)] at h
  omega

private theorem conj_partition {f : Nat → Nat} {n : Nat} (hf : IsPartition f n) :
    IsPartition (conjParts f n) (f 0) := by
  constructor
  · intro j
    by_contra h
    let i := conjParts f n j
    have h₁ := (conj_diag hf i (j + 1)).1 (show InDiag (conjParts f n) (j + 1) i from
      Nat.lt_of_not_ge h)
    have h₂ : InDiag f i j := by
      unfold InDiag at *
      omega
    exact (Nat.lt_irrefl i) ((conj_diag hf i j).2 h₂)
  · intro j hj
    by_contra h
    have h₁ : InDiag (conjParts f n) j 0 := by
      unfold InDiag
      omega
    have h₂ : j < f 0 := (conj_diag hf 0 j).1 h₁
    omega

private theorem conj_durfee {f : Nat → Nat} {n : Nat} (hf : IsPartition f n) :
    durfeeUpTo (conjParts f n) (f 0) = durfeeUpTo f n := by
  let a := durfeeUpTo (conjParts f n) (f 0)
  let b := durfeeUpTo f n
  have he (i : Nat) : i < a ↔ i < b :=
    (durfee_diag (conj_partition hf) i).trans
      ((conj_diag hf i i).trans (durfee_diag hf i).symm)
  rcases lt_trichotomy a b with h | h | h
  · exact (Nat.lt_irrefl a ((he a).2 h)).elim
  · exact h
  · exact (Nat.lt_irrefl b ((he b).1 h)).elim

private theorem plus_cells {f : Nat → Nat} {p : Nat} (hf : Antitone f) (hp : Cut f p)
    (i j : Nat) : InDiag (lamPlusParts f p) i j ↔
      (i ≤ p ∧ j ≤ p) ∨ (i < p ∧ p < j ∧ InDiag f i (j - 1)) ∨
      (j < p ∧ p < i ∧ InDiag f (i - 1) j) := by
  unfold InDiag
  rcases lt_trichotomy i p with hi | rfl | hi
  · have := hp.1 i hi
    simp [lamPlusParts, hi, Nat.le_of_lt hi, not_lt_of_gt hi]
    omega
  · simp [lamPlusParts, Nat.lt_succ_iff]
  · have := cut_tail hf hp (i := i - 1) (by omega)
    simp [lamPlusParts, not_lt_of_gt hi, ne_of_gt hi, hi, show ¬ i ≤ p by omega]
    omega

private theorem plus_conj {f : Nat → Nat} {n : Nat} (hf : IsPartition f n) (j : Nat) :
    let p := durfeeUpTo f n
    lamPlusParts (conjParts f n) p j = conjParts (lamPlusParts f p) (n + 1) j := by
  let p := durfeeUpTo f n
  change lamPlusParts (conjParts f n) p j = conjParts (lamPlusParts f p) (n + 1) j
  have hp : Cut f p := durfee_cut hf
  have hcp : Cut (conjParts f n) p := by
    change Cut (conjParts f n) (durfeeUpTo f n)
    rw [← conj_durfee hf]
    exact durfee_cut (conj_partition hf)
  have hpart := plus_partition hf hp (durfee_bound (antitone_nat_of_succ_le hf.1))
  have he (i : Nat) : InDiag (lamPlusParts (conjParts f n) p) j i ↔
      InDiag (conjParts (lamPlusParts f p) (n + 1)) j i := by
    rw [conj_diag hpart,
      plus_cells (antitone_nat_of_succ_le (conj_partition hf).1) hcp,
      plus_cells (antitone_nat_of_succ_le hf.1) hp, conj_diag hf, conj_diag hf]
    constructor
    · rintro (⟨ha, hb⟩ | h | h)
      · exact Or.inl ⟨hb, ha⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (⟨ha, hb⟩ | h | h)
      · exact Or.inl ⟨hb, ha⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  apply Nat.le_antisymm
  · by_contra h
    exact (Nat.lt_irrefl _) ((he _).1 (Nat.lt_of_not_ge h))
  · by_contra h
    exact (Nat.lt_irrefl _) ((he _).2 (Nat.lt_of_not_ge h))

private theorem inner_bounds (f : Nat → Nat) (i : Nat) :
    f i ≤ lamInnerParts f i ∧ lamInnerParts f i ≤ f i + 1 := by
  by_cases h : i = 0
  · subst i
    simp [lamInnerParts]
  · unfold lamInnerParts
    rw [if_neg h]
    split <;> omega

private theorem inner_prev {f : Nat → Nat} (hf : Antitone f) {i : Nat} (hi : 0 < i) :
    lamInnerParts f i ≤ f (i - 1) := by
  have := hf (show i - 1 ≤ i by omega)
  simp only [lamInnerParts, if_neg (show i ≠ 0 by omega)]
  split <;> omega

private theorem inner_partition {f : Nat → Nat} {n : Nat} (hf : IsPartition f n) :
    IsPartition (lamInnerParts f) (n + 1) := by
  constructor
  · intro i
    have h := inner_prev (antitone_nat_of_succ_le hf.1) (i := i + 1) (by omega)
    exact h.trans (inner_bounds f i).1
  · intro i hi
    have h := inner_prev (antitone_nat_of_succ_le hf.1) (i := i) (by omega)
    rw [hf.2 (i - 1) (by omega)] at h
    omega

private theorem inner_le_plus {f : Nat → Nat} {p : Nat} (hf : Antitone f) (hp : Cut f p) :
    SubDiag (lamInnerParts f) (lamPlusParts f p) := by
  intro i
  rcases lt_trichotomy i p with h | rfl | h
  · simpa [lamPlusParts, h] using (inner_bounds f i).2
  · simpa [lamPlusParts] using ((inner_bounds f i).2.trans (Nat.add_le_add_right hp.2 1))
  · simpa [lamPlusParts, not_lt_of_gt h, ne_of_gt h] using inner_prev hf (i := i) (by omega)

private theorem strict_plus {f : Nat → Nat} {p : Nat} (hf : Antitone f) (hp : Cut f p) :
    StrictSubDiag f (lamPlusParts f p) := by
  refine ⟨fun i => (inner_bounds f i).1.trans (inner_le_plus hf hp i), p, ?_⟩
  have h := hp.2
  simp [lamPlusParts]
  omega

private theorem sum_delta {f g : Nat → Nat} (h : SubDiag f g) (n : Nat) :
    sumUpTo f n + sumUpTo (fun i => g i - f i) n = sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo]
    have := h n
    omega

private theorem sum_row_le (d : Nat → Nat) {i n : Nat} (hi : i < n) :
    d i ≤ sumUpTo d n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumUpTo]
    by_cases h : i = n
    · subst i
      omega
    · have := ih (by omega)
      omega

private theorem sum_pair_le (d : Nat → Nat) {i j n : Nat} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) : d i + d j ≤ sumUpTo d n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumUpTo]
    by_cases h : i = n
    · subst i
      have := sum_row_le d (i := j) (n := n) (by omega)
      omega
    · by_cases h' : j = n
      · subst j
        have := sum_row_le d (i := i) (n := n) (by omega)
        omega
      · have := ih (by omega) (by omega)
        omega

private theorem pieri_inner {f g : Nat → Nat} {n : Nat} (hf : IsPartition f n)
    (hg : IsPartition g (n + 1)) (h : SubDiag f g)
    (hs : sumUpTo g (n + 1) = sumUpTo f n + 1) : SubDiag g (lamInnerParts f) := by
  let d := fun i => g i - f i
  have hd : sumUpTo d (n + 1) = 1 := by
    have he := sum_delta h (n + 1)
    rw [sumUpTo, hf.2 n (Nat.le_refl n), Nat.add_zero, hs] at he
    change sumUpTo f n + sumUpTo d (n + 1) = sumUpTo f n + 1 at he
    omega
  intro i
  by_cases hi : g i ≤ f i
  · exact hi.trans (inner_bounds f i).1
  have hin : i < n + 1 := by
    by_contra hb
    rw [hg.2 i (by omega)] at hi
    omega
  have hdi : d i ≤ 1 := by
    simpa [hd] using sum_row_le d hin
  have hgi : g i ≤ f i + 1 := by
    dsimp [d] at hdi
    omega
  by_cases hz : i = 0
  · subst i
    simpa [lamInnerParts] using hgi
  have hpair := sum_pair_le d hin (j := i - 1) (by omega) (by omega)
  rw [hd] at hpair
  dsimp [d] at hpair
  have hprev : g i ≤ g (i - 1) :=
    antitone_nat_of_succ_le hg.1 (by omega)
  have hdrop : f i < f (i - 1) := by omega
  simpa [lamInnerParts, hz, hdrop] using hgi

private theorem single_examples (k : Nat) (hk : 1 ≤ k) :
    durfeeUpTo (singleRow k) 1 = 1 ∧
    (∀ i, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i) ∧
    (∀ i, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i) ∧
    StrictSubDiag (lamInnerParts (singleRow k)) (lamPlusParts (singleRow k) 1) := by
  have hd : durfeeUpTo (singleRow k) 1 = 1 := by
    simp [durfeeUpTo, singleRow, hk]
  have hp (i : Nat) : lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => simp [lamPlusParts, singleRow, twoRow] <;> omega
  have hi (i : Nat) : lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
    match i with
    | 0 => rfl
    | 1 => simp [lamInnerParts, singleRow, twoRow, show 0 < k by omega]
    | i + 2 => simp [lamInnerParts, singleRow, twoRow]
  refine ⟨hd, hp, hi, ⟨?_, 1, ?_⟩⟩
  · intro i
    rw [hi, hp]
    match i with
    | 0 => exact Nat.le_refl _
    | 1 =>
      change 1 ≤ 2
      decide
    | i + 2 => exact Nat.le_refl _
  · rw [hi, hp]
    change 1 < 2
    decide

private theorem example311 : durfeeUpTo ex311 3 = 1 ∧
    ∀ i, lamPlusParts ex311 1 i = fourRow 4 2 1 1 i := by
  refine ⟨by decide, ?_⟩
  intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | i + 4 => simp [lamPlusParts, ex311, fourRow]

private theorem example331 : durfeeUpTo ex331 3 = 2 ∧
    (∀ i, lamPlusParts ex331 2 i = fourRow 4 4 3 1 i) ∧
    (∀ i, lamInnerParts ex331 i = fourRow 4 3 2 1 i) ∧
    StrictSubDiag (lamInnerParts ex331) (lamPlusParts ex331 2) := by
  have hp (i : Nat) : lamPlusParts ex331 2 i = fourRow 4 4 3 1 i := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | i + 4 => simp [lamPlusParts, ex331, fourRow]
  have hi (i : Nat) : lamInnerParts ex331 i = fourRow 4 3 2 1 i := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | i + 4 => simp [lamInnerParts, ex331, fourRow]
  refine ⟨by decide, hp, hi, ⟨?_, 1, ?_⟩⟩
  · intro i
    rw [hi, hp]
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | i + 4 => exact Nat.le_refl _
  · rw [hi, hp]
    decide

end OMA.Mo88569

open OMA.Mo88569

theorem OMA.solution : type_of% @OMA.S_mo_88569.main := by
  refine ⟨?_, ?_, ?_, single_examples, example311, example331⟩
  · intro f n hf
    let p := durfeeUpTo f n
    have hp : Cut f p := durfee_cut hf
    have hpn : p ≤ n := durfee_bound (antitone_nat_of_succ_le hf.1)
    have hpart := plus_partition hf hp hpn
    exact ⟨hp, fun _ hq => cut_unique hq hp, hpart, plus_geometry f p,
      cut_unique (durfee_cut hpart) (plus_cut hp), plus_sum f p n hpn⟩
  · intro f n hf
    exact ⟨conj_partition hf, conj_diag hf, conj_durfee hf, plus_conj hf⟩
  · intro f n hf
    have hm := antitone_nat_of_succ_le hf.1
    have hp := durfee_cut hf
    have hle := inner_le_plus hm hp
    refine ⟨inner_partition hf, strict_plus hm hp, hle, ?_⟩
    intro g hg hsub hsum
    have hi := pieri_inner hf hg hsub.1 hsum
    exact ⟨hi, fun i => (hi i).trans (hle i)⟩
