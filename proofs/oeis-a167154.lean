import OMAStatements.S_oeis_a167154
open OMA.S_oeis_a167154

namespace A167154

def ds (n : ℕ) := (Nat.digits 10 n).sum

def floorSum (n : ℕ) : ℕ :=
  if h : n < 9 then n else 10 * floorSum (n - 9) + 9
termination_by n
decreasing_by omega

lemma digit_step {n : ℕ} (h : 0 < n) :
    ds n = n % 10 + ds (n / 10) := by
  unfold ds
  rw [Nat.digits_eq_cons_digits_div]
  all_goals first | rfl | omega

lemma floor_small {n : ℕ} (h : n < 9) : floorSum n = n := by
  rw [floorSum, dif_pos h]

lemma floor_step {n : ℕ} (h : 9 ≤ n) : floorSum n = 10 * floorSum (n - 9) + 9 := by
  rw [floorSum, dif_neg (by omega : ¬ n < 9)]

lemma floor_next (n : ℕ) : floorSum n + 1 ≤ floorSum (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 8
    · rw [floor_small (by omega : n < 9), floor_small (by omega : n + 1 < 9)]
    by_cases h' : n < 9
    · have he : n = 8 := by omega
      subst n
      rw [floor_small (by decide : 8 < 9), floor_step (by decide : 9 ≤ 8 + 1)]
      norm_num [floor_small (by decide : 9 - 9 < 9)]
    rw [floor_step (by omega : 9 ≤ n), floor_step (by omega : 9 ≤ n + 1)]
    have hi := ih (n - 9) (by omega)
    rw [show n + 1 - 9 = n - 9 + 1 by omega]
    omega

lemma floor_mono : Monotone floorSum :=
  monotone_nat_of_le_succ (fun n => by have h := floor_next n; omega)

lemma floor_ge (n : ℕ) : n ≤ floorSum n := by
  induction n with
  | zero => omega
  | succ n ih => have h := floor_next n; omega

lemma floor_far {n : ℕ} (h : 10 ≤ n) : n + 3 ≤ floorSum n := by
  rw [floor_step (by omega : 9 ≤ n)]
  have hh := floor_ge (n - 9)
  omega

lemma floor_spaced {i j : ℕ} (hi : 10 ≤ i) (hij : i < j) :
    floorSum i + 3 ≤ floorSum j := by
  have hn := floor_next (i - 9)
  have hm := floor_mono (show i + 1 - 9 ≤ j - 9 by omega)
  rw [floor_step (by omega : 9 ≤ i), floor_step (by omega : 9 ≤ j)]
  rw [show i - 9 + 1 = i + 1 - 9 by omega] at hn
  omega

lemma ds_floor (n : ℕ) : ds (floorSum n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · rw [floor_small hn]
      interval_cases n <;> decide
    rw [floor_step (by omega : 9 ≤ n), digit_step (by omega)]
    have hh := ih (n - 9) (by omega)
    rw [show (10 * floorSum (n - 9) + 9) % 10 = 9 by omega,
      show (10 * floorSum (n - 9) + 9) / 10 = floorSum (n - 9) by omega, hh]
    omega

lemma floor_min (x : ℕ) : floorSum (ds x) ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      change floorSum 0 ≤ 0
      rw [floor_small (by decide : 0 < 9)]
    have hh := ih (x / 10) (by omega)
    have hd := digit_step (show 0 < x by omega)
    by_cases hn : ds x < 9
    · rw [floor_small hn]
      have hg := floor_ge (ds (x / 10))
      omega
    rw [floor_step (by omega : 9 ≤ ds x)]
    have hm := floor_mono (show ds x - 9 ≤ ds (x / 10) by omega)
    by_cases he : ds x - 9 = ds (x / 10)
    · rw [he]
      omega
    · have hs := floor_next (ds x - 9)
      have ht := floor_mono (show ds x - 9 + 1 ≤ ds (x / 10) by omega)
      omega

def scan (s : ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).any (fun i => decide (10 ≤ i) && s i && (floorSum i == n))

def mark (n : ℕ) : Bool × Bool :=
  if h : 10 ≤ n then
    let r := scan (fun i => if _hi : i < n then (mark i).1 else false) n
    let p := (mark (n - 1)).2
    if r then (true, p) else (p, !p)
  else (true, false)
termination_by n
decreasing_by all_goals omega

def reservedB (n : ℕ) : Bool := scan (fun i => (mark i).1) n

def Reserved (n : ℕ) : Prop :=
  ∃ i, 10 ≤ i ∧ (mark i).1 = true ∧ floorSum i = n

def Free (n : ℕ) : Prop := (mark n).1 = false

def Pending (n : ℕ) : Prop := (mark n).2 = true

lemma scan_true (s : ℕ → Bool) (n : ℕ) :
    scan s n = true ↔ ∃ i, i < n ∧ 10 ≤ i ∧ s i = true ∧ floorSum i = n := by
  simp [scan, List.any_eq_true, and_assoc]

lemma reserved_true (n : ℕ) : reservedB n = true ↔ Reserved n := by
  rw [reservedB, scan_true]
  constructor
  · rintro ⟨i, _, hi, ha, he⟩
    exact ⟨i, hi, ha, he⟩
  · rintro ⟨i, hi, ha, he⟩
    have hh := floor_far hi
    exact ⟨i, by omega, hi, ha, he⟩

lemma reserved_false {n : ℕ} (h : ¬ Reserved n) : reservedB n = false :=
  Bool.eq_false_iff.mpr (fun he => h ((reserved_true n).mp he))

lemma scan_mark (n : ℕ) :
    scan (fun i => if _hi : i < n then (mark i).1 else false) n = reservedB n := by
  apply Bool.eq_iff_iff.mpr
  rw [reservedB, scan_true, scan_true]
  constructor
  · rintro ⟨i, hi, hh, ha, he⟩
    exact ⟨i, hi, hh, by simpa [hi] using ha, he⟩
  · rintro ⟨i, hi, hh, ha, he⟩
    exact ⟨i, hi, hh, by simpa [hi] using ha, he⟩

lemma mark_small {n : ℕ} (h : n < 10) : mark n = (true, false) := by
  rw [mark, dif_neg (by omega : ¬ 10 ≤ n)]

lemma reserved_ge {n : ℕ} (h : Reserved n) : 13 ≤ n := by
  obtain ⟨i, hi, _, rfl⟩ := h
  have hh := floor_far hi
  omega

lemma mark_reserved {n : ℕ} (h : Reserved n) :
    mark n = (true, (mark (n - 1)).2) := by
  have hg := reserved_ge h
  rw [mark, dif_pos (by omega : 10 ≤ n), scan_mark, (reserved_true n).mpr h]
  rfl

lemma mark_unreserved {n : ℕ} (hn : 10 ≤ n) (h : ¬ Reserved n) :
    mark n = ((mark (n - 1)).2, !(mark (n - 1)).2) := by
  rw [mark, dif_pos hn, scan_mark, reserved_false h]
  rfl

lemma reserved_apart {x y : ℕ} (hx : Reserved x) (hy : Reserved y) (hxy : x < y) :
    x + 3 ≤ y := by
  obtain ⟨i, hi, _, rfl⟩ := hx
  obtain ⟨j, _, _, rfl⟩ := hy
  have hij : i < j := by
    by_contra! h
    have hm := floor_mono h
    omega
  exact floor_spaced hi hij

lemma free_ge {n : ℕ} (h : Free n) : 10 ≤ n := by
  by_contra! hn
  simp [Free, mark_small hn] at h

lemma pending_ge {n : ℕ} (h : Pending n) : 10 ≤ n := by
  by_contra! hn
  simp [Pending, mark_small hn] at h

lemma free_unreserved {n : ℕ} (h : Free n) : ¬ Reserved n := by
  intro hr
  simp [Free, mark_reserved hr] at h

lemma plain_free {n : ℕ} (hn : 10 ≤ n) (hr : ¬ Reserved n) :
    Free n ↔ ¬ Pending (n - 1) := by
  simp [Free, Pending, mark_unreserved hn hr]

lemma plain_pending {n : ℕ} (hn : 10 ≤ n) (hr : ¬ Reserved n) :
    Pending n ↔ Free n := by
  simp [Free, Pending, mark_unreserved hn hr]

lemma reserved_pending {n : ℕ} (hr : Reserved n) :
    Pending n ↔ Pending (n - 1) := by
  simp [Pending, mark_reserved hr]

def nextIndex (n : ℕ) : ℕ :=
  if reservedB (n + 1) then n + 2 else n + 1

lemma next_yes {n : ℕ} (h : Reserved (n + 1)) : nextIndex n = n + 2 := by
  simp [nextIndex, (reserved_true (n + 1)).mpr h]

lemma next_no {n : ℕ} (h : ¬ Reserved (n + 1)) : nextIndex n = n + 1 := by
  simp [nextIndex, reserved_false h]

lemma next_gt (n : ℕ) : n < nextIndex n := by
  unfold nextIndex
  split <;> omega

lemma next_unreserved (n : ℕ) : ¬ Reserved (nextIndex n) := by
  by_cases h : Reserved (n + 1)
  · rw [next_yes h]
    intro hh
    have hgap := reserved_apart h hh (by omega)
    omega
  · rwa [next_no h]

lemma next_active {n : ℕ} (h : Free n) : ¬ Free (nextIndex n) := by
  have hg := free_ge h
  have hp := (plain_pending hg (free_unreserved h)).mpr h
  have ha := plain_free (by have := next_gt n; omega : 10 ≤ nextIndex n) (next_unreserved n)
  by_cases hr : Reserved (n + 1)
  · have hh : Pending (n + 1) := (reserved_pending hr).mpr (by simpa using hp)
    rw [next_yes hr, show n + 2 - 1 = n + 1 by omega] at ha
    intro ht
    exact ha.mp (by simpa [next_yes hr] using ht) hh
  · rw [next_no hr, show n + 1 - 1 = n by omega] at ha
    intro ht
    exact ha.mp (by simpa [next_no hr] using ht) hp

lemma next_inj {i j : ℕ} (hi : Free i) (hj : Free j)
    (he : nextIndex i = nextIndex j) : i = j := by
  have aux : ∀ {i j}, Free j → i < j → nextIndex i ≠ nextIndex j := by
    intro i j hf hij heq
    have hjgt := next_gt j
    by_cases hr : Reserved (i + 1)
    · rw [next_yes hr] at heq
      have hh : j = i + 1 := by omega
      exact free_unreserved hf (hh ▸ hr)
    · rw [next_no hr] at heq
      omega
  rcases lt_trichotomy i j with h | h | h
  · exact (aux hj h he).elim
  · exact h
  · exact (aux hi h he.symm).elim

lemma active_source {n : ℕ} (hn : 10 ≤ n) (ha : ¬ Free n) (hr : ¬ Reserved n) :
    ∃ i, Free i ∧ nextIndex i = n := by
  have hp : Pending (n - 1) := by
    by_contra hh
    exact ha ((plain_free hn hr).mpr hh)
  have hg := pending_ge hp
  by_cases hs : Reserved (n - 1)
  · have hp' : Pending (n - 2) := by
      have hh := (reserved_pending hs).mp hp
      rwa [show n - 1 - 1 = n - 2 by omega] at hh
    have hg' := pending_ge hp'
    have hnr : ¬ Reserved (n - 2) := by
      intro hh
      have hgap := reserved_apart hh hs (by omega)
      omega
    refine ⟨n - 2, (plain_pending hg' hnr).mp hp', ?_⟩
    have hres : Reserved (n - 2 + 1) := by rwa [show n - 2 + 1 = n - 1 by omega]
    rw [next_yes hres]
    omega
  · refine ⟨n - 1, (plain_pending hg hs).mp hp, ?_⟩
    have hnr : ¬ Reserved (n - 1 + 1) := by rwa [show n - 1 + 1 = n by omega]
    rw [next_no hnr]
    omega

def seq (n : ℕ) : ℕ :=
  if n < 10 then n else if (mark n).1 then floorSum n else nextIndex n

lemma seq_small {n : ℕ} (hn : n < 10) : seq n = n := by
  simp [seq, hn]

lemma seq_free {n : ℕ} (h : Free n) : seq n = nextIndex n := by
  have hn := free_ge h
  simp [seq, not_lt.mpr hn, show (mark n).1 = false from h]

lemma active_true {n : ℕ} (h : ¬ Free n) : (mark n).1 = true := by
  cases hh : (mark n).1 <;> simp_all [Free]

lemma seq_active {n : ℕ} (hn : 10 ≤ n) (h : ¬ Free n) : seq n = floorSum n := by
  simp [seq, not_lt.mpr hn, active_true h]

lemma seq_large {n : ℕ} (hn : 10 ≤ n) : n < seq n := by
  by_cases h : Free n
  · rw [seq_free h]
    exact next_gt n
  · rw [seq_active hn h]
    have := floor_far hn
    omega

lemma free_floor_bound {n : ℕ} (h : Free n) : seq n ≤ n + 2 := by
  rw [seq_free h]
  unfold nextIndex
  split <;> omega

lemma seq_source {n : ℕ} (hn : 10 ≤ n) (h : ¬ Free n) :
    ∃ i, 0 < i ∧ i < n ∧ seq i = n := by
  by_cases hr : Reserved n
  · obtain ⟨i, hi, ha, he⟩ := hr
    have hg := floor_far hi
    have hf : ¬ Free i := by simp [Free, ha]
    exact ⟨i, by omega, by omega, (seq_active hi hf).trans he⟩
  · obtain ⟨i, hi, he⟩ := active_source hn h hr
    have hg := free_ge hi
    have ht := next_gt i
    exact ⟨i, by omega, by omega, (seq_free hi).trans he⟩

lemma seq_pos {n : ℕ} (h : 0 < n) : 0 < seq n := by
  by_cases hn : n < 10
  · simpa [seq_small hn] using h
  · have := seq_large (by omega : 10 ≤ n)
    omega

lemma seq_inj : Function.Injective seq := by
  intro i j he
  by_cases hi : i < 10
  · rw [seq_small hi] at he
    by_cases hj : j < 10
    · simpa [seq_small hj] using he
    · have := seq_large (by omega : 10 ≤ j)
      omega
  by_cases hj : j < 10
  · rw [seq_small hj] at he
    have := seq_large (by omega : 10 ≤ i)
    omega
  have hig : 10 ≤ i := by omega
  have hjg : 10 ≤ j := by omega
  by_cases hfi : Free i
  · rw [seq_free hfi] at he
    by_cases hfj : Free j
    · rw [seq_free hfj] at he
      exact next_inj hfi hfj he
    · rw [seq_active hjg hfj] at he
      exact (next_unreserved i ⟨j, hjg, active_true hfj, he.symm⟩).elim
  · rw [seq_active hig hfi] at he
    by_cases hfj : Free j
    · rw [seq_free hfj] at he
      exact (next_unreserved j ⟨i, hig, active_true hfi, he⟩).elim
    · rw [seq_active hjg hfj] at he
      have aux : ∀ {i j}, 10 ≤ i → i < j → floorSum i ≠ floorSum j := by
        intro i j hi hij hh
        have := floor_spaced hi hij
        omega
      rcases lt_trichotomy i j with h | h | h
      · exact (aux hig h he).elim
      · exact h
      · exact (aux hjg h he.symm).elim

lemma seq_image_active (n : ℕ) : ¬ Free (seq n) := by
  by_cases hn : n < 10
  · simp [seq_small hn, Free, mark_small hn]
  · have hg : 10 ≤ n := by omega
    by_cases hf : Free n
    · rw [seq_free hf]
      exact next_active hf
    · rw [seq_active hg hf]
      intro hh
      exact free_unreserved hh ⟨n, hg, active_true hf, rfl⟩

lemma ds_small {n : ℕ} (h : n < 10) : ds n = n := by
  interval_cases n <;> decide

lemma seq_valid : Valid seq := by
  refine ⟨fun n hn => seq_pos hn, seq_inj.injOn, ?_⟩
  intro n hn
  change seq n = ds (seq (seq n))
  by_cases h : seq n < 10
  · rw [seq_small h, ds_small h]
  · rw [seq_active (by omega : 10 ≤ seq n) (seq_image_active n), ds_floor]

lemma omit_iff {n : ℕ} : Omitted seq n ↔ Free n := by
  constructor
  · rintro ⟨hn, ho⟩
    by_contra hf
    by_cases h : n < 10
    · exact ho n hn (seq_small h)
    · obtain ⟨i, hi, _, he⟩ := seq_source (by omega) hf
      exact ho i hi he
  · intro hf
    have hg := free_ge hf
    refine ⟨by omega, fun i _ he => ?_⟩
    exact seq_image_active i (he.symm ▸ hf)

lemma earlier_value {b : ℕ → ℕ} (hb : Valid b) {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (hil : i < n)
    (hag : ∀ k, 0 < k → k < n → b k = seq k) : b n ≠ seq i := by
  intro he
  have heq : i = n := hb.2.1 hi hn ((hag i hi hil).trans he.symm)
  omega

lemma lex_lower {b : ℕ → ℕ} (hb : Valid b) {n : ℕ} (hn : 0 < n)
    (hag : ∀ i, 0 < i → i < n → b i = seq i) : n ≤ b n := by
  by_contra! h
  have hp := hb.1 n hn
  by_cases hs : b n < 10
  · exact earlier_value hb hn hp h hag (seq_small hs).symm
  have hg : 10 ≤ b n := by omega
  by_cases hf : Free (b n)
  · have hd : b n = ds (b (b n)) := hb.2.2 n hn
    have hm := floor_min (b (b n))
    have hfar := floor_far hg
    have hbound := free_floor_bound hf
    rw [← hd, hag (b n) hp h] at hm
    omega
  · obtain ⟨i, hi, hil, he⟩ := seq_source hg hf
    exact earlier_value hb hn hi (by omega) hag he.symm

lemma seq_lex : IsLexEarliest seq := by
  refine ⟨seq_valid, ?_⟩
  intro b hb n hn hag
  have hl := lex_lower hb hn hag
  by_cases hs : n < 10
  · rwa [seq_small hs]
  have hg : 10 ≤ n := by omega
  by_cases hf : Free n
  · rw [seq_free hf]
    have hnne : b n ≠ n := by
      intro he
      have hd : b n = ds (b (b n)) := hb.2.2 n hn
      rw [he, he] at hd
      have hh := floor_min n
      rw [← hd] at hh
      have hh' := floor_far hg
      omega
    by_cases hr : Reserved (n + 1)
    · rw [next_yes hr]
      obtain ⟨i, hi, ha, he⟩ := hr
      have hfar := floor_far hi
      have hfi : ¬ Free i := by simp [Free, ha]
      have hne := earlier_value hb hn (by omega : 0 < i) (by omega : i < n) hag
      rw [seq_active hi hfi, he] at hne
      omega
    · rw [next_no hr]
      omega
  · rw [seq_active hg hf]
    obtain ⟨i, hi, hil, he⟩ := seq_source hg hf
    have hd : b i = ds (b (b i)) := hb.2.2 i hi
    have hei := (hag i hi hil).trans he
    rw [hei] at hd
    simpa [← hd] using floor_min (b n)

lemma free_after {x : ℕ} (hx : Free x) : Free (x + 2) ∨ Free (x + 3) := by
  have hg := free_ge hx
  have hp : ¬ Pending (nextIndex x) := by
    intro ht
    have hgt := next_gt x
    exact next_active hx ((plain_pending (by omega) (next_unreserved x)).mp ht)
  by_cases hr : Reserved (x + 1)
  · rw [next_yes hr] at hp
    have hnr : ¬ Reserved (x + 3) := by
      intro hh
      have hh' := reserved_apart hr hh (by omega)
      omega
    right
    apply (plain_free (by omega) hnr).mpr
    rwa [show x + 3 - 1 = x + 2 by omega]
  · rw [next_no hr] at hp
    by_cases hr' : Reserved (x + 2)
    · have hp' : ¬ Pending (x + 2) := by
        intro ht
        have hh := (reserved_pending hr').mp ht
        rw [show x + 2 - 1 = x + 1 by omega] at hh
        exact hp hh
      have hnr : ¬ Reserved (x + 3) := by
        intro ht
        have hh := reserved_apart hr' ht (by omega)
        omega
      right
      apply (plain_free (by omega) hnr).mpr
      rwa [show x + 3 - 1 = x + 2 by omega]
    · left
      apply (plain_free (by omega) hr').mpr
      rwa [show x + 2 - 1 = x + 1 by omega]

lemma free_no_succ {x : ℕ} (hx : Free x) : ¬ Free (x + 1) := by
  by_cases hr : Reserved (x + 1)
  · intro hh
    exact free_unreserved hh hr
  · have hh := next_active hx
    rwa [next_no hr] at hh

end A167154

open A167154

theorem OMA.solution : type_of% @OMA.S_oeis_a167154.main := by
  refine ⟨seq, seq_lex, ?_⟩
  intro x y hxy hx hy hmiddle hpar
  have hf := omit_iff.mp hx
  have hfy := omit_iff.mp hy
  have hns := free_no_succ hf
  have hlow : x + 2 ≤ y := by
    by_contra! hh
    have he : y = x + 1 := by omega
    exact hns (he ▸ hfy)
  have hhigh : y ≤ x + 3 := by
    by_contra! hh
    rcases free_after hf with ha | ha
    · exact hmiddle (x + 2) (by omega) (by omega) (omit_iff.mpr ha)
    · exact hmiddle (x + 3) (by omega) (by omega) (omit_iff.mpr ha)
  omega
