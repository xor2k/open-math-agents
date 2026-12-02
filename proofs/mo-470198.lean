import OMAStatements.S_mo_470198

namespace OMA.Mo470198Proof

open OMA.S_mo_470198

@[local simp] private theorem join_len (a b : Instance) : (join a b).len = a.len + b.len :=
  rfl

@[local simp] private theorem pad_len (l : ℕ) : (pad l).len = l := rfl
@[local simp] private theorem ends_len (l : ℕ) : (ends l).len = 2 * l + 2 := rfl
@[local simp] private theorem guard_len (l : ℕ) (m : Letter) : (guard l m).len = l := rfl

@[local simp] private theorem data_len (l : ℕ) (s : List Bool) :
    (data l s).len = l + (s.length + l) := rfl

private theorem data_initial (l : ℕ) (s : List Bool) (i : ℕ) :
    (data l s).initial i = 4 := by
  simp [data, join, pad, block]

private theorem data_target (l : ℕ) (s : List Bool) (i : ℕ) :
    (data l s).target i =
      if l ≤ i ∧ i < l + s.length then bit (s.getD (i - l) false) else 2 := by
  by_cases h : i < l
  · have hn : ¬ (l ≤ i ∧ i < l + s.length) := by omega
    simp [data, join, pad, block, h, hn]
  · have he : (i - l < s.length) ↔ (l ≤ i ∧ i < l + s.length) := by omega
    simp [data, join, pad, block, h, he]

private theorem concat_cons (a : Instance) (bs : List Instance) :
    concat (a :: bs) = join a (concat bs) := rfl

private theorem concat_len (xs : List Instance) :
    (concat xs).len = (xs.map Instance.len).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [concat_cons, ih]

private theorem marker_lengths (l : ℕ) (ss : List (List Bool)) (m : Letter) :
    (((gadgets l ss).map (surrounded l m)).map Instance.len).sum =
      7 * l + 2 + (ss.map fun s => 4 * l + s.length).sum := by
  have hd (s : List Bool) : l + ((data l s).len + l) = 4 * l + s.length := by
    simp only [data_len]
    omega
  simp only [gadgets, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, hd,
    surrounded, join_len, guard_len, pad_len, ends_len]
  omega

private theorem reduction_len (L : ℕ) (ss : List (List Bool)) :
    (reduction L ss).len =
      5 * (7 * (L + 2) + 2 + (ss.map fun s => 4 * (L + 2) + s.length).sum) := by
  rw [reduction, concat_len]
  simp only [pieces, markers, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_nil, List.sum_append, List.sum_nil, marker_lengths]
  omega

private theorem paint_hit {l : ℕ} {t f x : Tape} {a : Stamp} {ps : List Stamp}
    {i : ℕ} (h : covers l a i) :
    paint l t f x (a :: ps) i = choose t f a.2 (i - a.1) := by
  simp only [covers] at h
  rw [paint, if_pos h]

private theorem paint_miss {l : ℕ} {t f x : Tape} {a : Stamp} {ps : List Stamp}
    {i : ℕ} (h : ¬ covers l a i) :
    paint l t f x (a :: ps) i = paint l t f x ps i := by
  simp only [covers] at h
  rw [paint, if_neg h]

private theorem paint_eq_initial {l : ℕ} {t f x : Tape} {ps : List Stamp} {i : ℕ}
    (h : ∀ a ∈ ps, ¬ covers l a i) : paint l t f x ps i = x i := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [paint_miss (h a (by simp))]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem paint_at {l : ℕ} {t f x : Tape} {ps : List Stamp} {i : ℕ}
    (h : paint l t f x ps i ≠ x i) :
    ∃ a ∈ ps, covers l a i ∧ paint l t f x ps i = choose t f a.2 (i - a.1) := by
  induction ps with
  | nil => exact False.elim (h rfl)
  | cons a ps ih =>
    by_cases ha : covers l a i
    · exact ⟨a, by simp, ha, paint_hit ha⟩
    · rw [paint_miss ha] at h ⊢
      obtain ⟨b, hb, hcover, heq⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hcover, heq⟩

/-- The first stamp in the list meeting a set of cells determines every cell
of that set it covers. -/
private theorem first_stamp {l : ℕ} {t f x : Tape} {ps : List Stamp} {R : ℕ → Prop}
    (h : ∃ a ∈ ps, ∃ i, R i ∧ covers l a i) :
    ∃ a ∈ ps, (∃ i, R i ∧ covers l a i) ∧
      ∀ i, R i → covers l a i → paint l t f x ps i = choose t f a.2 (i - a.1) := by
  classical
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    by_cases ha : ∃ i, R i ∧ covers l a i
    · exact ⟨a, by simp, ha, fun _ _ hc => paint_hit hc⟩
    · obtain ⟨b, hb, hhit⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (ha hhit)
      · obtain ⟨c, hc, hmeet, htop⟩ := ih ⟨b, hb, hhit⟩
        refine ⟨c, List.mem_cons_of_mem _ hc, hmeet, fun i hi hci => ?_⟩
        rw [paint_miss (fun hbi => ha ⟨i, hi, hbi⟩)]
        exact htop i hi hci

private def shift (k : ℕ) (p : Stamp) : Stamp := (k + p.1, p.2)

private theorem paint_shift {l k i : ℕ} {t f x y : Tape} {ps : List Stamp}
    (hxy : x (k + i) = y i) :
    paint l t f x (ps.map (shift k)) (k + i) = paint l t f y ps i := by
  induction ps with
  | nil => exact hxy
  | cons a ps ih =>
    have he : covers l (shift k a) (k + i) ↔ covers l a i := by
      simp [covers, shift, Nat.add_assoc]
    simp only [List.map_cons]
    by_cases ha : covers l a i
    · rw [paint_hit (he.mpr ha), paint_hit ha]
      simp only [shift]
      congr 1
      omega
    · rw [paint_miss (mt he.mp ha), paint_miss ha, ih]

private theorem paint_append_right {l : ℕ} {t f x : Tape} {ps qs : List Stamp} {i : ℕ}
    (h : ∀ a ∈ ps, ¬ covers l a i) :
    paint l t f x (ps ++ qs) i = paint l t f x qs i := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [List.cons_append, paint_miss (h a (by simp))]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem paint_append_left {l : ℕ} {t f x y : Tape} {ps qs : List Stamp} {i : ℕ}
    (h : paint l t f x qs i = y i) :
    paint l t f x (ps ++ qs) i = paint l t f y ps i := by
  induction ps with
  | nil => exact h
  | cons a ps ih =>
    rw [List.cons_append]
    by_cases ha : covers l a i
    · rw [paint_hit ha, paint_hit ha]
    · rw [paint_miss ha, paint_miss ha, ih]

private theorem works_join {a b : Instance} {l : ℕ} {t f : Tape}
    (ha : Works a l t f) (hb : Works b l t f) : Works (join a b) l t f := by
  obtain ⟨ps, hps, hp⟩ := ha
  obtain ⟨qs, hqs, hq⟩ := hb
  refine ⟨ps ++ qs.map (shift a.len), ?_, ?_⟩
  · intro p hmem
    rcases List.mem_append.mp hmem with hp' | hmem'
    · have h := hps p hp'
      simp only [join_len]
      omega
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hmem'
      have h := hqs q hq'
      simp only [join_len, shift]
      omega
  · intro i hi
    by_cases hai : i < a.len
    · have hnone : ∀ p ∈ qs.map (shift a.len), ¬ covers l p i := by
        intro p hp' hc
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp'
        have h := hc.1
        simp only [shift] at h
        omega
      have he : paint l t f (join a b).initial (qs.map (shift a.len)) i = a.initial i := by
        rw [paint_eq_initial hnone]
        simp [join, hai]
      rw [paint_append_left he, hp i hai]
      simp [join, hai]
    · have hright : i - a.len < b.len := by
        simp only [join_len] at hi
        omega
      have hnone : ∀ p ∈ ps, ¬ covers l p i := by
        intro p hp' hc
        have h := hps p hp'
        have h' := hc.2
        omega
      have hei : a.len + (i - a.len) = i := by omega
      have he : (join a b).initial (a.len + (i - a.len)) = b.initial (i - a.len) := by
        simp [hei, join, hai]
      calc
        paint l t f (join a b).initial (ps ++ qs.map (shift a.len)) i =
            paint l t f (join a b).initial (qs.map (shift a.len)) i := paint_append_right hnone
        _ = paint l t f (join a b).initial (qs.map (shift a.len)) (a.len + (i - a.len)) := by
          rw [hei]
        _ = paint l t f b.initial qs (i - a.len) := paint_shift he
        _ = b.target (i - a.len) := hq _ hright
        _ = (join a b).target i := by simp [join, hai]

private theorem works_guard (l : ℕ) (m : Letter) (t f : Tape) :
    Works (guard l m) l t f :=
  ⟨[], by simp, fun _ _ => rfl⟩

private theorem works_concat {xs : List Instance} {l : ℕ} {t f : Tape}
    (h : ∀ p ∈ xs, Works p l t f) : Works (concat xs) l t f := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ _ => rfl⟩
  | cons a xs ih =>
    rw [concat_cons]
    exact works_join (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private def paddingTemplate : Tape := fun _ => 2

private def wordTemplate (l : ℕ) (w : ℕ → Bool) : Tape :=
  fun i => if i = 0 ∨ i = l - 1 then 3 else bit (w (i - 1))

private theorem works_pad (l : ℕ) (t : Tape) : Works (pad l) l t paddingTemplate := by
  refine ⟨[(0, false)], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    simp
  · intro i hi
    have hc : covers l (0, false) i := ⟨Nat.zero_le _, by simpa using hi⟩
    rw [paint_hit hc]
    rfl

private theorem works_ends {l : ℕ} (hl : 2 ≤ l) (w : ℕ → Bool) :
    Works (ends l) l (wordTemplate l w) paddingTemplate := by
  refine ⟨[(1, false), (l + 1, false), (0, true), (l + 2, true)], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp only [ends_len] <;> omega
  · intro i hi
    simp only [ends_len] at hi
    change _ = if i = 0 ∨ i = 2 * l + 1 then 3 else 2
    by_cases h0 : i = 0
    · subst i
      simp [paint, choose, wordTemplate, show 0 < l by omega]
    by_cases hlast : i = 2 * l + 1
    · have h₁ : ¬ covers l (1, false) i := by
        simp only [covers]
        omega
      have h₂ : ¬ covers l (l + 1, false) i := by
        simp only [covers]
        omega
      have h₃ : ¬ covers l (0, true) i := by
        simp only [covers]
        omega
      have h₄ : covers l (l + 2, true) i := by
        simp only [covers]
        omega
      rw [paint_miss h₁, paint_miss h₂, paint_miss h₃, paint_hit h₄]
      have hoff : i - (l + 2) = l - 1 := by omega
      change wordTemplate l w (i - (l + 2)) = _
      rw [hoff]
      simp [wordTemplate, hlast]
    · have htarget : ¬ (i = 0 ∨ i = 2 * l + 1) := by omega
      rw [if_neg htarget]
      by_cases hleft : i < l + 1
      · have hc : covers l (1, false) i := by
          simp only [covers]
          omega
        rw [paint_hit hc]
        rfl
      · have hmiss : ¬ covers l (1, false) i := by
          simp only [covers]
          omega
        have hc : covers l (l + 1, false) i := by
          simp only [covers]
          omega
        rw [paint_miss hmiss, paint_hit hc]
        rfl

private theorem works_data {l : ℕ} {w : ℕ → Bool} {s : List Bool} {j : ℕ}
    (hj : j + s.length + 2 ≤ l)
    (hw : ∀ i < s.length, w (j + i) = s.getD i false) :
    Works (data l s) l (wordTemplate l w) paddingTemplate := by
  refine ⟨[(0, false), (l + s.length, false), (l - (j + 1), true)], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [data_len] <;> omega
  · intro i hi
    simp only [data_len] at hi
    rw [data_target]
    by_cases hleft : i < l
    · have hc : covers l (0, false) i := by
        simp only [covers]
        omega
      rw [paint_hit hc, if_neg (by omega)]
      rfl
    have hmiss : ¬ covers l (0, false) i := by
      simp only [covers]
      omega
    rw [paint_miss hmiss]
    by_cases hright : l + s.length ≤ i
    · have hc : covers l (l + s.length, false) i := by
        simp only [covers]
        omega
      rw [paint_hit hc, if_neg (by omega)]
      rfl
    · have hmiss' : ¬ covers l (l + s.length, false) i := by
        simp only [covers]
        omega
      have hc : covers l (l - (j + 1), true) i := by
        simp only [covers]
        omega
      have hinterior : ¬ (i - (l - (j + 1)) = 0 ∨ i - (l - (j + 1)) = l - 1) := by omega
      have hoff : i - (l - (j + 1)) - 1 = j + (i - l) := by omega
      rw [paint_miss hmiss', paint_hit hc, if_pos (by omega)]
      simp [choose, wordTemplate, hinterior, hoff, hw (i - l) (by omega)]

private theorem transformable_of_superstring {L : ℕ} {ss : List (List Bool)}
    (h : Superstring L ss) : Transformable (reduction L ss) (L + 2) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨wordTemplate (L + 2) w, paddingTemplate, works_concat ?_⟩
  intro p hp
  obtain ⟨m, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine works_join (works_guard _ _ _ _) (works_join ?_ (works_guard _ _ _ _))
  simp only [gadgets, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | rfl | ⟨s, hs, rfl⟩
  · exact works_pad _ _
  · exact works_ends (by omega) _
  · obtain ⟨j, hj, hjw⟩ := hw s hs
    exact works_data (by omega) hjw

private def GoodMarker (l : ℕ) (t f : Tape) (m : Letter) : Prop :=
  ∀ b : Bool, choose t f b 0 ≠ m ∧ choose t f b (l - 1) ≠ m

private theorem exists_goodMarker (l : ℕ) (t f : Tape) :
    ∃ m ∈ markers, GoodMarker l t f m := by
  let used : Finset Letter := {t 0, t (l - 1), f 0, f (l - 1)}
  have h₁ := Finset.card_insert_le (t 0) ({t (l - 1), f 0, f (l - 1)} : Finset Letter)
  have h₂ := Finset.card_insert_le (t (l - 1)) ({f 0, f (l - 1)} : Finset Letter)
  have h₃ := Finset.card_insert_le (f 0) ({f (l - 1)} : Finset Letter)
  simp only [Finset.card_singleton] at h₃
  have hused : used.card ≤ 4 := by
    dsimp [used]
    omega
  have hmarkers : markers.toFinset.card = 5 := by decide
  obtain ⟨m, hm, hn⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (show used.card < markers.toFinset.card by omega)
  simp only [used, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  refine ⟨m, List.mem_toFinset.mp hm, fun b => ?_⟩
  cases b
  · exact ⟨Ne.symm hn.2.2.1, Ne.symm hn.2.2.2⟩
  · exact ⟨Ne.symm hn.1, Ne.symm hn.2.1⟩

/-- A guard of one template length must expose an endpoint of the last stamp
that touches it. -/
private theorem guard_clear {l g : ℕ} {t f x : Tape} {m : Letter} {ps : List Stamp}
    (hl : 0 < l) (hm : GoodMarker l t f m)
    (hpaint : ∀ i, g ≤ i → i < g + l → paint l t f x ps i = m) :
    ∀ a ∈ ps, ∀ i, g ≤ i → i < g + l → ¬ covers l a i := by
  intro a ha i hgi hig hc
  obtain ⟨b, _, ⟨j, ⟨hgj, hjg⟩, hbc⟩, hfirst⟩ :=
    first_stamp (R := fun j => g ≤ j ∧ j < g + l) ⟨a, ha, i, ⟨hgi, hig⟩, hc⟩
      (t := t) (f := f) (x := x)
  obtain ⟨hlo, hhi⟩ := hbc
  by_cases hb : g ≤ b.1
  · have hbg : b.1 < g + l := by omega
    have he := hfirst b.1 ⟨hb, hbg⟩ ⟨le_rfl, by omega⟩
    rw [hpaint _ hb hbg, Nat.sub_self] at he
    exact (hm b.2).1 he.symm
  · let e := b.1 + (l - 1)
    have hge : g ≤ e := by dsimp [e]; omega
    have heg : e < g + l := by dsimp [e]; omega
    have hcover : covers l b e := by simp only [covers, e]; omega
    have he := hfirst e ⟨hge, heg⟩ hcover
    have hoff : e - b.1 = l - 1 := by dsimp [e]; omega
    rw [hpaint _ hge heg, hoff] at he
    exact (hm b.2).2 he.symm

private structure Slice (a b : Instance) (k : ℕ) : Prop where
  bound : k + a.len ≤ b.len
  cells : ∀ i < a.len, b.initial (k + i) = a.initial i ∧ b.target (k + i) = a.target i

private theorem Slice.trans {a b c : Instance} {j k : ℕ}
    (hab : Slice a b j) (hbc : Slice b c k) : Slice a c (k + j) := by
  have hb₁ := hab.bound
  have hb₂ := hbc.bound
  refine ⟨by omega, fun i hi => ?_⟩
  obtain ⟨hinit, htarget⟩ := hab.cells i hi
  simpa only [Nat.add_assoc, hinit, htarget] using hbc.cells (j + i) (by omega)

private theorem slice_join_left (a b : Instance) : Slice a (join a b) 0 := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp [join, hi]

private theorem slice_join_right (a b : Instance) : Slice b (join a b) a.len := by
  refine ⟨by simp, fun i _ => ?_⟩
  have h : ¬ a.len + i < a.len := by omega
  have he : a.len + i - a.len = i := by omega
  simp [join, h, he]

private theorem slice_mem_concat {a : Instance} {xs : List Instance} (ha : a ∈ xs) :
    ∃ k, Slice a (concat xs) k := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [concat_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨0, slice_join_left _ _⟩
    · obtain ⟨k, hk⟩ := ih ha
      exact ⟨b.len + k, hk.trans (slice_join_right _ _)⟩

private def localPlan (l k n : ℕ) (ps : List Stamp) : List Stamp :=
  (ps.filter fun p => decide (k ≤ p.1 ∧ p.1 + l ≤ k + n)).map fun p => (p.1 - k, p.2)

private theorem paint_localPlan {l k n i : ℕ} {t f x y : Tape} {ps : List Stamp}
    (hxy : x (k + i) = y i)
    (hinside : ∀ a ∈ ps, covers l a (k + i) → k ≤ a.1 ∧ a.1 + l ≤ k + n) :
    paint l t f x ps (k + i) = paint l t f y (localPlan l k n ps) i := by
  induction ps with
  | nil => exact hxy
  | cons a ps ih =>
    have htail := fun b hb => hinside b (List.mem_cons_of_mem _ hb)
    by_cases h : k ≤ a.1 ∧ a.1 + l ≤ k + n
    · have hcons : localPlan l k n (a :: ps) = (a.1 - k, a.2) :: localPlan l k n ps := by
        simp [localPlan, h]
      have hlo := h.1
      have he : covers l (a.1 - k, a.2) i ↔ covers l a (k + i) := by
        simp only [covers]
        omega
      rw [hcons]
      by_cases hc : covers l a (k + i)
      · rw [paint_hit hc, paint_hit (he.mpr hc)]
        congr 1
        change k + i - a.1 = i - (a.1 - k)
        omega
      · rw [paint_miss hc, paint_miss (mt he.mp hc)]
        exact ih htail
    · have hcons : localPlan l k n (a :: ps) = localPlan l k n ps := by
        simp [localPlan, h]
      rw [hcons, paint_miss (fun hc => h (hinside a (by simp) hc))]
      exact ih htail

private theorem works_of_guarded_slice {l k : ℕ} {t f : Tape} {m : Letter} {p q : Instance}
    (hl : 0 < l) (hm : GoodMarker l t f m) (hs : Slice (surrounded l m p) q k)
    (h : Works q l t f) : Works p l t f := by
  obtain ⟨ps, _, hpaint⟩ := h
  change Slice (join (guard l m) (join p (guard l m))) q k at hs
  have htail := slice_join_right (guard l m) (join p (guard l m))
  have hleft : Slice (guard l m) q k := by
    simpa only [Nat.add_zero] using (slice_join_left _ _).trans hs
  have hmid : Slice p q (k + l) := by
    simpa only [guard_len, Nat.add_zero] using ((slice_join_left _ _).trans htail).trans hs
  have hright : Slice (guard l m) q (k + (l + p.len)) := by
    simpa only [guard_len] using ((slice_join_right _ _).trans htail).trans hs
  have hclear (g : ℕ) (hg : Slice (guard l m) q g) :
      ∀ a ∈ ps, ∀ i, g ≤ i → i < g + l → ¬ covers l a i := by
    apply guard_clear hl hm
    intro i hlo hhi
    have hbound := hg.bound
    simp only [guard_len] at hbound
    have ht := (hg.cells (i - g) (show i - g < l by omega)).2
    rw [show g + (i - g) = i by omega] at ht
    exact (hpaint i (by omega)).trans ht
  refine ⟨localPlan l (k + l) p.len ps, ?_, ?_⟩
  · intro a ha
    unfold localPlan at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    change b.1 - (k + l) + l ≤ p.len
    omega
  · intro i hi
    have hinside : ∀ a ∈ ps, covers l a (k + l + i) →
        k + l ≤ a.1 ∧ a.1 + l ≤ k + l + p.len := by
      intro a ha hc
      obtain ⟨hlo, hhi⟩ := hc
      constructor
      · by_contra! hstart
        exact hclear k hleft a ha (k + l - 1) (by omega) (by omega) ⟨by omega, by omega⟩
      · by_contra! hend
        exact hclear _ hright a ha (k + (l + p.len)) (by omega) (by omega) ⟨by omega, by omega⟩
    obtain ⟨hinit, htarget⟩ := hmid.cells i hi
    rw [← paint_localPlan hinit hinside]
    have hbound := hmid.bound
    exact (hpaint _ (by omega)).trans htarget

private theorem forced_pad {l : ℕ} {t f : Tape} (hl : 0 < l) (h : Works (pad l) l t f) :
    ∃ b : Bool, ∀ i < l, choose t f b i = 2 := by
  obtain ⟨ps, hbound, hpaint⟩ := h
  cases ps with
  | nil => exact ((by decide : (4 : Letter) ≠ 2) (hpaint 0 hl)).elim
  | cons a ps =>
    have hb := hbound a (List.mem_cons_self)
    simp only [pad_len] at hb
    have hstart : a.1 = 0 := by omega
    refine ⟨a.2, fun i hi => ?_⟩
    have hc : covers l a i := ⟨by omega, by omega⟩
    have he := hpaint i hi
    rw [paint_hit hc, hstart, Nat.sub_zero] at he
    exact he

private theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem forced_ends {l : ℕ} {t f : Tape} {b : Bool} (hl : 0 < l)
    (hpad : ∀ i < l, choose t f b i = 2) (h : Works (ends l) l t f) :
    choose t f (!b) 0 = 3 ∧ choose t f (!b) (l - 1) = 3 := by
  obtain ⟨ps, hbound, hpaint⟩ := h
  have select (i : ℕ) (hi : i < (ends l).len) (htarget : (ends l).target i = 3) :
      ∃ a ∈ ps, covers l a i ∧ choose t f (!b) (i - a.1) = 3 := by
    have he := (hpaint i hi).trans htarget
    have hne : paint l t f (ends l).initial ps i ≠ (ends l).initial i := by
      rw [he]
      exact (by decide : (3 : Letter) ≠ 4)
    obtain ⟨a, ha, hc, hstamp⟩ := paint_at hne
    have hw := hstamp.symm.trans he
    have hidx : i - a.1 < l := by
      have := hc.2
      omega
    have hne' : a.2 ≠ b := by
      intro hsame
      rw [hsame, hpad _ hidx] at hw
      exact (by decide : (2 : Letter) ≠ 3) hw
    exact ⟨a, ha, hc, (eq_not_of_ne hne') ▸ hw⟩
  constructor
  · obtain ⟨a, _, _, he⟩ := select 0 (by simp) (by simp [ends, block])
    simpa only [Nat.zero_sub] using he
  · let e := 2 * l + 1
    obtain ⟨a, ha, hc, he⟩ := select e (by simp [e]) (by simp [e, ends, block])
    have hfit := hbound a ha
    simp only [ends_len] at hfit
    have hoff : e - a.1 = l - 1 := by
      have := hc.2
      dsimp [e] at *
      omega
    simpa only [hoff] using he

private theorem bit_ne {n : Letter} (h0 : n ≠ 0) (h1 : n ≠ 1) (b : Bool) : bit b ≠ n := by
  cases b
  · exact Ne.symm h0
  · exact Ne.symm h1

private theorem decode_bit (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> decide

/-- Only one template can contribute a bit, and its endpoints force the last
stamp touching the bit run to contain that entire run in its interior. -/
private theorem read_data {l : ℕ} {s : List Bool} {t f : Tape} {b : Bool} (hl : 2 ≤ l)
    (hpad : ∀ i < l, choose t f b i = 2)
    (hfirst : choose t f (!b) 0 = 3) (hlast : choose t f (!b) (l - 1) = 3)
    (h : Works (data l s) l t f) :
    ∃ j, j + s.length ≤ l - 2 ∧
      ∀ i < s.length, decide (choose t f (!b) (j + i + 1) = 1) = s.getD i false := by
  by_cases hs : s.length = 0
  · exact ⟨0, by omega, fun i hi => by omega⟩
  obtain ⟨ps, _, hpaint⟩ := h
  have htarget (i : ℕ) (hi : l ≤ i ∧ i < l + s.length) :
      paint l t f (data l s).initial ps i = bit (s.getD (i - l) false) := by
    have hlt : i < (data l s).len := by
      simp only [data_len]
      omega
    simpa only [data_target, if_pos hi] using hpaint i hlt
  have hone : paint l t f (data l s).initial ps l ≠ (data l s).initial l := by
    rw [htarget l ⟨le_rfl, by omega⟩, data_initial]
    exact bit_ne (by decide) (by decide) _
  obtain ⟨a, ha, hc, _⟩ := paint_at hone
  obtain ⟨q, _, ⟨k, hk, hcover⟩, htop⟩ :=
    first_stamp (R := fun i => l ≤ i ∧ i < l + s.length)
      ⟨a, ha, l, ⟨le_rfl, by omega⟩, hc⟩ (t := t) (f := f) (x := (data l s).initial)
  have hletter (i : ℕ) (hi : l ≤ i ∧ i < l + s.length) (hci : covers l q i) :
      choose t f q.2 (i - q.1) = bit (s.getD (i - l) false) :=
    (htop i hi hci).symm.trans (htarget i hi)
  have hn : q.2 ≠ b := by
    intro heq
    have hidx : k - q.1 < l := by
      have := hcover.2
      omega
    have he := hletter k hk hcover
    rw [heq, hpad _ hidx] at he
    exact bit_ne (by decide) (by decide) _ he.symm
  have hbool := eq_not_of_ne hn
  obtain ⟨hkl, hlk⟩ := hk
  obtain ⟨hqk, hkq⟩ := hcover
  have hstart : q.1 < l := by
    by_contra! hstart
    have he := hletter q.1 ⟨hstart, by omega⟩ ⟨le_rfl, by omega⟩
    rw [hbool, Nat.sub_self, hfirst] at he
    exact bit_ne (by decide) (by decide) _ he.symm
  let e := q.1 + l - 1
  have hend : l + s.length ≤ e := by
    by_contra! hend
    have hke : k ≤ e := by dsimp [e]; omega
    have hce : covers l q e := by simp only [covers, e]; omega
    have he := hletter e ⟨by omega, hend⟩ hce
    have hoff : e - q.1 = l - 1 := by dsimp [e]; omega
    rw [hbool, hoff, hlast] at he
    exact bit_ne (by decide) (by decide) _ he.symm
  dsimp [e] at hend
  refine ⟨l - q.1 - 1, by omega, fun i hi => ?_⟩
  have hoff : l + i - q.1 = l - q.1 - 1 + i + 1 := by omega
  have hci : covers l q (l + i) := ⟨by omega, by omega⟩
  have he := hletter (l + i) ⟨by omega, by omega⟩ hci
  rw [hbool, hoff, show l + i - l = i by omega] at he
  rw [he, decode_bit]

private theorem superstring_of_transformable {L : ℕ} {ss : List (List Bool)}
    (h : Transformable (reduction L ss) (L + 2)) : Superstring L ss := by
  obtain ⟨t, f, hw⟩ := h
  let l := L + 2
  have hl : 2 ≤ l := by dsimp [l]; omega
  obtain ⟨m, hm, hgood⟩ := exists_goodMarker l t f
  have hworks (p : Instance) (hp : p ∈ gadgets l ss) : Works p l t f := by
    have hmem : surrounded l m p ∈ pieces l ss :=
      List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    obtain ⟨k, hk⟩ := slice_mem_concat hmem
    exact works_of_guarded_slice (by omega) hgood hk hw
  obtain ⟨b, hb⟩ := forced_pad (by omega) (hworks (pad l) (by simp [gadgets]))
  obtain ⟨hfirst, hlast⟩ := forced_ends (by omega) hb (hworks (ends l) (by simp [gadgets]))
  refine ⟨fun i => decide (choose t f (!b) (i + 1) = 1), fun s hs => ?_⟩
  have hdata : data l s ∈ gadgets l ss :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  have hd := hworks _ hdata
  obtain ⟨j, hj, hjw⟩ := read_data hl hb hfirst hlast hd
  exact ⟨j, by dsimp [l] at hj; omega, hjw⟩

end OMA.Mo470198Proof

open OMA.Mo470198Proof in
theorem OMA.solution : type_of% @OMA.S_mo_470198.main := by
  intro L ss
  exact ⟨reduction_len L ss, ⟨transformable_of_superstring, superstring_of_transformable⟩⟩
