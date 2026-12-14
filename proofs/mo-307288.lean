import OMAStatements.S_mo_307288

open OMA.S_mo_307288

namespace OMA.S_mo_307288.Helper

lemma min_unique {M : NTM} {u : List Bool} {s t : Nat}
    (hs : MinAcceptTime M u s) (ht : MinAcceptTime M u t) : s = t := by
  rcases Nat.lt_trichotomy s t with h | h | h
  · exact False.elim (Bool.eq_false_iff.mp (ht.2 s h) hs.1)
  · exact h
  · exact False.elim (Bool.eq_false_iff.mp (hs.2 t h) ht.1)

lemma search_none {p : Nat → Bool} {n : Nat}
    (h : (List.range n).find? p = none) (s : Nat) (hs : s < n) : p s = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h s (List.mem_range.mpr hs))

lemma search_some {p : Nat → Bool} {n t : Nat}
    (h : (List.range n).find? p = some t) :
    t < n ∧ p t = true ∧ ∀ s < t, p s = false := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.find?_append] at h
    cases hf : (List.range n).find? p with
    | some a =>
      simp only [hf, Option.some_or, Option.some.injEq] at h
      subst a
      exact ⟨Nat.lt_succ_of_lt (ih hf).1, (ih hf).2⟩
    | none =>
      simp only [hf, Option.none_or, List.find?_cons] at h
      split at h
      · next hp =>
        have he := Option.some.inj h
        subst t
        exact ⟨Nat.lt_succ_self n, hp, search_none hf⟩
      · simp at h

lemma first_some {M : NTM} {u : List Bool} {k t : Nat}
    (h : firstAcceptBelow M u k = some t) : t ≤ k ∧ MinAcceptTime M u t := by
  obtain ⟨ht, hm⟩ := search_some h
  exact ⟨Nat.lt_succ_iff.mp ht, hm⟩

lemma first_of_min {M : NTM} {u : List Bool} {k t : Nat}
    (hm : MinAcceptTime M u t) (ht : t ≤ k) : firstAcceptBelow M u k = some t := by
  cases h : firstAcceptBelow M u k with
  | none =>
    exact False.elim (Bool.eq_false_iff.mp (search_none h t (Nat.lt_succ_iff.mpr ht)) hm.1)
  | some s => rw [min_unique (first_some h).2 hm]

lemma exists_min {M : NTM} {u : List Bool} (h : Accepts M u) :
    ∃ t, MinAcceptTime M u t := by
  obtain ⟨k, hk⟩ := h
  cases hf : firstAcceptBelow M u k with
  | none =>
    exact False.elim (Bool.eq_false_iff.mp (search_none hf k (Nat.lt_succ_self k)) hk)
  | some t => exact ⟨t, (first_some hf).2⟩

lemma mem_words (n : Nat) (u : List Bool) :
    u ∈ allWordsUpTo n ↔ u.length ≤ n := by
  induction n generalizing u with
  | zero => simp [allWordsUpTo]
  | succ n ih =>
    simp only [allWordsUpTo, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, ih]
    constructor
    · rintro (h | ⟨w, hw, rfl | rfl⟩)
      · exact Nat.le_succ_of_le h
      · exact Nat.succ_le_succ hw
      · exact Nat.succ_le_succ hw
    · intro hu
      cases u with
      | nil => exact Or.inl (Nat.zero_le n)
      | cons b bs =>
        refine Or.inr ⟨bs, Nat.succ_le_succ_iff.mp hu, ?_⟩
        cases b <;> simp

lemma fold_bound (M : NTM) (k B : Nat) (l : List (List Bool)) (a : Nat) :
    l.foldl (fun acc u => match firstAcceptBelow M u k with
      | none => acc
      | some t => max acc t) a ≤ B ↔
    a ≤ B ∧ ∀ u ∈ l, ∀ t, firstAcceptBelow M u k = some t → t ≤ B := by
  induction l generalizing a with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih, List.forall_mem_cons]
    cases h : firstAcceptBelow M u k <;> simp [Nat.max_le, and_assoc]

lemma approx_bound (M : NTM) (k n B : Nat) :
    approxTimeFn M k n ≤ B ↔
      ∀ u : List Bool, ∀ t, u.length ≤ n → MinAcceptTime M u t → t ≤ k → t ≤ B := by
  refine Iff.trans (fold_bound M k B (allWordsUpTo n) 0) ?_
  constructor
  · intro h u t hu hm ht
    exact h.2 u ((mem_words n u).mpr hu) t (first_of_min hm ht)
  · refine fun h => ⟨Nat.zero_le _, ?_⟩
    intro u hu t ht
    exact h u t ((mem_words n u).mp hu) (first_some ht).2 (first_some ht).1

lemma approx_mono (M : NTM) (k₁ k₂ n₁ n₂ : Nat) (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    approxTimeFn M k₁ n₁ ≤ approxTimeFn M k₂ n₂ := by
  apply (approx_bound M k₁ n₁ _).mpr
  intro u t hu hm ht
  exact (approx_bound M k₂ n₂ _).mp (Nat.le_refl _) u t
    (Nat.le_trans hu hn) hm (Nat.le_trans ht hk)

lemma finite_bound (M : NTM) (l : List (List Bool)) :
    ∃ B : Nat, ∀ u ∈ l, ∀ t, MinAcceptTime M u t → t ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons u us ih =>
    obtain ⟨B, hb⟩ := ih
    by_cases h : Accepts M u
    · obtain ⟨s, hs⟩ := exists_min h
      refine ⟨max s B, ?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun t ht => by rw [min_unique ht hs]; exact Nat.le_max_left _ _,
        fun v hv t ht => Nat.le_trans (hb v hv t ht) (Nat.le_max_right _ _)⟩
    · refine ⟨B, ?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun t ht => False.elim (h ⟨t, ht.1⟩), hb⟩

lemma bounded (M : NTM) (n B : Nat)
    (hb : ∀ u : List Bool, ∀ t, u.length ≤ n → MinAcceptTime M u t → t ≤ B) :
    TimeFnRel M n (approxTimeFn M B n) := by
  let y := approxTimeFn M B n
  have upper : ∀ u : List Bool, ∀ t, u.length ≤ n → MinAcceptTime M u t → t ≤ y :=
    fun u t hu hm => (approx_bound M B n y).mp (Nat.le_refl _) u t hu hm (hb u t hu hm)
  refine ⟨?_, upper⟩
  by_cases hw : ∃ u : List Bool, u.length ≤ n ∧ MinAcceptTime M u y
  · exact Or.inr hw
  have hy : y ≤ y - 1 := by
    apply (approx_bound M B n _).mpr
    intro u t hu hm _
    have hle := upper u t hu hm
    have hne : t ≠ y := fun e => hw ⟨u, hu, e ▸ hm⟩
    omega
  have hz : y = 0 := by omega
  refine Or.inl ⟨hz, ?_⟩
  intro u hu ha
  obtain ⟨t, ht⟩ := exists_min ha
  have hle := upper u t hu ht
  have e : t = y := by omega
  exact hw ⟨u, hu, e ▸ ht⟩

lemma existence (M : NTM) (n : Nat) : ∃ y, TimeFnRel M n y := by
  obtain ⟨B, hb⟩ := finite_bound M (allWordsUpTo n)
  exact ⟨_, bounded M n B (fun u t hu => hb u ((mem_words n u).mpr hu) t)⟩

lemma mono (M : NTM) (m n a b : Nat) (hmn : m ≤ n)
    (ha : TimeFnRel M m a) (hb : TimeFnRel M n b) : a ≤ b := by
  rcases ha.1 with ⟨rfl, _⟩ | ⟨u, hu, ht⟩
  · exact Nat.zero_le _
  · exact hb.2 u a (Nat.le_trans hu hmn) ht

lemma unique (M : NTM) (n a b : Nat) (ha : TimeFnRel M n a) (hb : TimeFnRel M n b) :
    a = b :=
  Nat.le_antisymm (mono M n n a b (Nat.le_refl _) ha hb)
    (mono M n n b a (Nat.le_refl _) hb ha)

lemma limit (M : NTM) (n y : Nat) :
    TimeFnRel M n y ↔ ∃ K : Nat, ∀ k : Nat, K ≤ k → approxTimeFn M k n = y := by
  constructor
  · intro h
    exact ⟨y, fun k hk => unique M n _ y
      (bounded M n k (fun u t hu hm => Nat.le_trans (h.2 u t hu hm) hk)) h⟩
  · rintro ⟨K, hK⟩
    obtain ⟨z, hz⟩ := existence M n
    rw [← hK (max K z) (Nat.le_max_left _ _)]
    exact bounded M n _ (fun u t hu hm =>
      Nat.le_trans (hz.2 u t hu hm) (Nat.le_max_right _ _))

lemma flat_bound {α β : Type} (l : List α) (f : α → List β) (b : Nat)
    (hb : ∀ x, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hb a
    omega

lemma branching (M : NTM) (b : Nat)
    (hb : ∀ q : Fin M.numStates, ∀ s : Option Bool, (M.trans q s).length ≤ b)
    (u : List Bool) (t : Nat) : (reach M u t).length ≤ b ^ t := by
  induction t with
  | zero => simp [reach]
  | succ t ih =>
    rw [reach, Nat.pow_succ]
    refine Nat.le_trans (flat_bound _ _ b ?_) (Nat.mul_le_mul_right b ih)
    intro cfg
    simpa [stepCfg] using hb cfg.state cfg.head

def clock (c : Nat) : NTM where
  numStates := c + 2
  start := ⟨0, by omega⟩
  accept := ⟨c + 1, by omega⟩
  trans q s :=
    match s with
    | some _ => [(⟨0, by omega⟩, none, Dir.right)]
    | none =>
      if h : q.val < c + 1 then [(⟨q.val + 1, by omega⟩, none, Dir.right)]
      else []

def scan (c : Nat) (l : List (Option Bool)) (u : List Bool) : Cfg (clock c).numStates :=
  match u with
  | [] => ⟨(clock c).start, l, none, []⟩
  | b :: bs => ⟨(clock c).start, l, some b, bs.map some⟩

lemma scan_step (c : Nat) (l : List (Option Bool)) (b : Bool) (bs : List Bool) :
    stepCfg (clock c) (scan c l (b :: bs)) = [scan c (none :: l) bs] := by
  cases bs <;> rfl

lemma scanning (c : Nat) (u : List Bool) (t : Nat) (ht : t ≤ u.length) :
    ∃ l, reach (clock c) u t = [scan c l (u.drop t)] := by
  induction t with
  | zero => exact ⟨[], by cases u <;> rfl⟩
  | succ t ih =>
    obtain ⟨l, hl⟩ := ih (Nat.le_of_succ_le ht)
    refine ⟨none :: l, ?_⟩
    rw [reach, hl, ← List.drop_drop]
    cases hd : u.drop t with
    | nil =>
      have := List.drop_eq_nil_iff.mp hd
      omega
    | cons b bs =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scan_step]
      rfl

def blank (c : Nat) (l : List (Option Bool)) (k : Nat) (hk : k ≤ c + 1) :
    Cfg (clock c).numStates := ⟨⟨k, Nat.lt_succ_of_le hk⟩, l, none, []⟩

lemma counting (c : Nat) (u : List Bool) (k : Nat) (hk : k ≤ c + 1) :
    ∃ l, reach (clock c) u (u.length + k) = [blank c l k hk] := by
  induction k with
  | zero =>
    obtain ⟨l, hl⟩ := scanning c u u.length (Nat.le_refl _)
    rw [List.drop_length] at hl
    exact ⟨l, hl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨none :: l, ?_⟩
    have hlt : k < c + 1 := hk
    rw [Nat.add_succ, reach, hl]
    simp [stepCfg, blank, clock, hlt]

lemma clock_min (c : Nat) (u : List Bool) :
    MinAcceptTime (clock c) u (u.length + c + 1) := by
  rw [Nat.add_assoc]
  constructor
  · obtain ⟨l, hl⟩ := counting c u (c + 1) (Nat.le_refl _)
    rw [AcceptsIn, hl]
    simp [blank, clock]
  · intro s hs
    by_cases h : s ≤ u.length
    · obtain ⟨l, hl⟩ := scanning c u s h
      rw [AcceptsIn, hl]
      cases u.drop s <;> simp [scan, clock]
    · have hk : s - u.length < c + 1 := by omega
      obtain ⟨l, hl⟩ := counting c u (s - u.length) (Nat.le_of_lt hk)
      rw [Nat.add_sub_of_le (by omega : u.length ≤ s)] at hl
      rw [AcceptsIn, hl]
      simp [blank, clock, Nat.ne_of_lt hk]

lemma realize (c : Nat) : ∃ M : NTM, ∀ n : Nat, TimeFnRel M n (n + c + 1) := by
  refine ⟨clock c, fun n => ⟨Or.inr ⟨List.replicate n false, by simp, ?_⟩, ?_⟩⟩
  · simpa using clock_min c (List.replicate n false)
  · intro u t hu ht
    rw [min_unique ht (clock_min c u)]
    omega

end OMA.S_mo_307288.Helper

open OMA.S_mo_307288.Helper

theorem OMA.solution : type_of% @OMA.S_mo_307288.main :=
  ⟨existence, unique, mono, approx_mono, limit, bounded, branching, realize⟩
