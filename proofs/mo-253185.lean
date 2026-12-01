import OMAStatements.S_mo_253185
import Mathlib

open OMA.S_mo_253185
open scoped BigOperators

private def readDigits {ι : Type} : List (ι → Fin 2) → ι → ℕ
  | [] => fun _ => 0
  | b :: bs => fun i => 2 * readDigits bs i + (b i).val

private lemma decode_eq_readDigits {n : ℕ} (bs : List (Column n)) :
    decode bs = readDigits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [decode, readDigits, ih]

private lemma readDigits_lt {ι : Type} (bs : List (ι → Fin 2)) (i : ι) :
    readDigits bs i < 2 ^ bs.length := by
  induction bs with
  | nil => simp [readDigits]
  | cons b bs ih =>
    have hbit := (b i).isLt
    simp only [readDigits, List.length_cons, pow_succ]
    omega

private lemma encode_bounded {ι : Type} (k : ℕ) (d : ι → ℕ) (hd : ∀ i, d i < 2 ^ k) :
    ∃ bs : List (ι → Fin 2), bs.length = k ∧ readDigits bs = d := by
  induction k generalizing d with
  | zero =>
    refine ⟨[], rfl, funext fun i => ?_⟩
    have hi := hd i
    simp only [pow_zero] at hi
    simp only [readDigits]
    omega
  | succ k ih =>
    obtain ⟨bs, hlen, hbs⟩ := ih (fun i => d i / 2) (fun i => by
      have hi := hd i
      rw [pow_succ] at hi
      omega)
    refine ⟨(fun i => ⟨d i % 2, Nat.mod_lt _ (by decide)⟩) :: bs, by simp [hlen], ?_⟩
    funext i
    simp only [readDigits, hbs]
    omega

private def clip (B x : ℤ) : ℤ := max (-B) (min B x)

private lemma clip_of_low {B x : ℤ} (h : x ≤ -B) : clip B x = -B :=
  max_eq_left ((min_le_right B x).trans h)

private lemma clip_of_high {B x : ℤ} (hB : 0 ≤ B) (h : B ≤ x) : clip B x = B := by
  simp only [clip, min_eq_left h, max_eq_right (show -B ≤ B by omega)]

private lemma clip_of_between {B x : ℤ} (hl : -B ≤ x) (hu : x ≤ B) :
    clip B x = x := by
  simp only [clip, min_eq_right hu, max_eq_right hl]

-- Once a prefix reaches either bound, the next digit cannot move it toward zero.
private lemma clip_step {B x c : ℤ} (hB : 0 ≤ B) (hl : -B ≤ c) (hu : c ≤ B) :
    clip B (2 * clip B x + c) = clip B (2 * x + c) := by
  by_cases hx : x ≤ -B
  · rw [clip_of_low hx, clip_of_low (show 2 * (-B) + c ≤ -B by omega),
      clip_of_low (show 2 * x + c ≤ -B by omega)]
  by_cases hx' : B ≤ x
  · rw [clip_of_high hB hx', clip_of_high hB (show B ≤ 2 * B + c by omega),
      clip_of_high hB (show B ≤ 2 * x + c by omega)]
  rw [clip_of_between (show -B ≤ x by omega) (show x ≤ B by omega)]

private lemma clip_comparisons {B x : ℤ} (hB : 0 < B) :
    (clip B x = 0 ↔ x = 0) ∧ (clip B x ≤ 0 ↔ x ≤ 0) := by
  by_cases hx : x ≤ -B
  · rw [clip_of_low hx]
    omega
  by_cases hx' : B ≤ x
  · rw [clip_of_high hB.le hx']
    omega
  simp only [clip_of_between (show -B ≤ x by omega) (show x ≤ B by omega), iff_self,
    and_self]

private def clipped {B : ℤ} (hB : 0 ≤ B) (x : ℤ) : Set.Icc (-B) B :=
  ⟨clip B x, le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

private abbrev PairedColumn (n : ℕ) := Column n × (Edge n → Fin 2)

private def digitBound (n : ℕ) : ℤ := (Fintype.card (Edge n) : ℤ) + 1

private lemma digitBound_pos (n : ℕ) : 0 < digitBound n := by
  unfold digitBound
  omega

private def difference {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (d : Fin n → ℕ) (w : Edge n → ℕ) : ℤ :=
  (profile w p i : ℤ) - d i

private def digitDifference {n : ℕ} (b : PairedColumn n) (p : Equiv.Perm (Fin n))
    (i : Fin n) : ℤ :=
  difference p i (fun j => (b.1 j).val) (fun e => (b.2 e).val)

private lemma digitDifference_bounded {n : ℕ} (b : PairedColumn n) (p : Equiv.Perm (Fin n))
    (i : Fin n) : -digitBound n ≤ digitDifference b p i ∧
      digitDifference b p i ≤ digitBound n := by
  have hsum : profile (fun e => (b.2 e).val) p i ≤ Fintype.card (Edge n) := by
    unfold profile
    calc
      _ ≤ ∑ _ : Edge n, (1 : ℕ) := Finset.sum_le_sum (by
        intro e _
        split
        · exact Nat.le_of_lt_succ (b.2 e).isLt
        · exact Nat.zero_le _)
      _ = _ := by simp
  have hbit := (b.1 i).isLt
  unfold digitDifference difference digitBound
  dsimp only
  omega

private lemma profile_step {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (w v : Edge n → ℕ) :
    profile (fun e => 2 * w e + v e) p i = 2 * profile w p i + profile v p i := by
  unfold profile
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all

private lemma difference_step {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (d : Fin n → ℕ) (w : Edge n → ℕ) (b : PairedColumn n) :
    difference p i (fun j => 2 * d j + (b.1 j).val) (fun e => 2 * w e + (b.2 e).val) =
      2 * difference p i d w + digitDifference b p i := by
  unfold digitDifference difference
  rw [profile_step]
  push_cast
  ring

private abbrev ComparisonState (n : ℕ) :=
  Equiv.Perm (Fin n) → Fin n → Set.Icc (-(digitBound n)) (digitBound n)

private def comparisonStart (n : ℕ) : ComparisonState n :=
  fun _ _ => clipped (digitBound_pos n).le 0

private def comparisonStep {n : ℕ} (b : PairedColumn n) (s : ComparisonState n) :
    ComparisonState n :=
  fun p i => clipped (digitBound_pos n).le (2 * (s p i).val + digitDifference b p i)

private lemma comparison_fold {n : ℕ} (cs : List (PairedColumn n))
    (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ((cs.foldr comparisonStep (comparisonStart n)) p i).val =
      clip (digitBound n) (difference p i (readDigits (cs.map Prod.fst))
        (readDigits (cs.map Prod.snd))) := by
  induction cs with
  | nil => simp [comparisonStart, clipped, difference, profile, readDigits]
  | cons b cs ih =>
    simp only [List.foldr_cons, comparisonStep, clipped, List.map_cons, readDigits,
      difference_step]
    rw [ih]
    obtain ⟨hl, hu⟩ := digitDifference_bounded b p i
    exact clip_step (digitBound_pos n).le hl hu

private def acceptsProfile {n : ℕ} (s : ComparisonState n) : Prop :=
  (∃ p, ∀ i, (s p i).val = 0) ∧
  ∀ q i, (∀ j, j < i → (s q j).val = 0) → (s q i).val ≤ 0

private def realizes {n : ℕ} (d : Fin n → ℕ) (w : Edge n → ℕ) : Prop :=
  (∃ p, profile w p = d) ∧ ∀ q, lexLE (profile w q) d

private lemma accepts_paired {n : ℕ} (cs : List (PairedColumn n)) :
    acceptsProfile (cs.foldr comparisonStep (comparisonStart n)) ↔
      realizes (decode (cs.map Prod.fst)) (readDigits (cs.map Prod.snd)) := by
  let d := readDigits (cs.map Prod.fst)
  let w := readDigits (cs.map Prod.snd)
  let s := cs.foldr comparisonStep (comparisonStart n)
  have heq (p : Equiv.Perm (Fin n)) (i : Fin n) :
      (s p i).val = 0 ↔ profile w p i = d i := by
    change ((cs.foldr comparisonStep (comparisonStart n)) p i).val = 0 ↔ _
    rw [comparison_fold, (clip_comparisons (digitBound_pos n)).1]
    simp only [difference, sub_eq_zero, Int.ofNat_inj, d, w]
  have hle (p : Equiv.Perm (Fin n)) (i : Fin n) :
      (s p i).val ≤ 0 ↔ profile w p i ≤ d i := by
    change ((cs.foldr comparisonStep (comparisonStart n)) p i).val ≤ 0 ↔ _
    rw [comparison_fold, (clip_comparisons (digitBound_pos n)).2]
    simp only [difference, sub_nonpos, Int.ofNat_le, d, w]
  rw [decode_eq_readDigits]
  change acceptsProfile s ↔ realizes d w
  simp only [acceptsProfile, realizes, lexLE, funext_iff, heq, hle]

private def projectStep {n : ℕ} (b : Column n) (states : Set (ComparisonState n)) :
    Set (ComparisonState n) :=
  {s | ∃ c : Edge n → Fin 2, ∃ t ∈ states, comparisonStep (b, c) t = s}

-- The subset state consists of the states reached by all compatible hidden columns.
private lemma mem_projected {n : ℕ} (bs : List (Column n)) (s : ComparisonState n) :
    s ∈ bs.foldr projectStep {comparisonStart n} ↔
      ∃ cs : List (PairedColumn n), cs.map Prod.fst = bs ∧
        cs.foldr comparisonStep (comparisonStart n) = s := by
  induction bs generalizing s with
  | nil =>
    simp only [List.foldr_nil, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨[], rfl, h.symm⟩
    · rintro ⟨cs, hmap, hs⟩
      have hnil := List.map_eq_nil_iff.mp hmap
      subst cs
      exact hs.symm
  | cons b bs ih =>
    change (∃ c : Edge n → Fin 2, ∃ t ∈ bs.foldr projectStep {comparisonStart n},
        comparisonStep (b, c) t = s) ↔ _
    constructor
    · rintro ⟨c, t, ht, rfl⟩
      obtain ⟨cs, hcs, rfl⟩ := (ih t).mp ht
      exact ⟨(b, c) :: cs, by simp only [List.map_cons, hcs], rfl⟩
    · rintro ⟨cs, hmap, rfl⟩
      cases cs with
      | nil => simp at hmap
      | cons bc cs =>
        obtain ⟨hfst, htail⟩ := List.cons.inj hmap
        refine ⟨bc.2, cs.foldr comparisonStep (comparisonStart n),
          (ih _).mpr ⟨cs, htail, rfl⟩, ?_⟩
        rw [← hfst]
        rfl

private noncomputable def digitTest (n : ℕ) : DigitTest n := by
  classical
  exact {
    State := Set (ComparisonState n)
    finite_state := inferInstance
    start := {comparisonStart n}
    step := projectStep
    accept := fun states => decide (∃ s ∈ states, acceptsProfile s) }

-- Each edge contributes to some coordinate of every deletion profile.
private lemma weight_le_profile {n : ℕ} (w : Edge n → ℕ) (p : Equiv.Perm (Fin n))
    (e : Edge n) : w e ≤ profile w p (min (p e.val.1) (p e.val.2)) := by
  unfold profile
  have h :=
    Finset.single_le_sum
      (f := fun a : Edge n =>
        if min (p a.val.1) (p a.val.2) = min (p e.val.1) (p e.val.2) then w a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  rw [if_pos rfl] at h
  exact h

private lemma digitTest_correct {n : ℕ} (bs : List (Column n)) :
    Graphic (decode bs) ↔
      (digitTest n).accept (bs.foldr (digitTest n).step (digitTest n).start) = true := by
  classical
  change Graphic (decode bs) ↔
    decide (∃ s ∈ bs.foldr projectStep {comparisonStart n}, acceptsProfile s) = true
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw⟩
    have hbound (e : Edge n) : w e < 2 ^ bs.length := by
      obtain ⟨p, hp⟩ := hw.1
      have h := weight_le_profile w p e
      rw [hp, decode_eq_readDigits] at h
      exact h.trans_lt (readDigits_lt bs _)
    obtain ⟨cs, hlen, hc⟩ := encode_bounded bs.length w hbound
    have hfst := List.map_fst_zip (l₁ := bs) (l₂ := cs) hlen.ge
    have hsnd := List.map_snd_zip (l₁ := bs) (l₂ := cs) hlen.le
    refine ⟨_, (mem_projected bs _).mpr ⟨bs.zip cs, hfst, rfl⟩,
      (accepts_paired (bs.zip cs)).mpr ?_⟩
    rw [hfst, hsnd, hc]
    exact hw
  · rintro ⟨s, hs, ha⟩
    obtain ⟨cs, hfst, rfl⟩ := (mem_projected bs s).mp hs
    have hw := (accepts_paired cs).mp ha
    rw [hfst] at hw
    exact ⟨_, hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_253185.main := by
  intro n
  refine ⟨digitTest n, ?_, digitTest_correct⟩
  intro d
  let k := ∑ i, d i
  have hbound (i : Fin n) : d i < 2 ^ k :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      Nat.lt_two_pow_self
  obtain ⟨bs, _, hbs⟩ := encode_bounded k d hbound
  exact ⟨bs, (decode_eq_readDigits bs).trans hbs⟩
