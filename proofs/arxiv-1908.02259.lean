import OMAStatements.S_arxiv_1908_02259

open OMA.S_arxiv_1908_02259

namespace OMA.Arxiv190802259Proof

abbrev Walk (a : ℕ) (t : List ℕ) : Prop :=
  (a :: t).getLast? = some 0 ∧
    (a :: t).IsChain (fun x y => y = x + 1 ∨ x = y + 1)

abbrev Profile (a : ℕ) (u : List ℕ) : Prop :=
  (a :: u).IsChain (fun x y => y ≤ x + 1) ∧ ∀ x ∈ u, 0 < x

lemma chain_parts {r : ℕ → ℕ → Prop} {a b : ℕ} {t : List ℕ} :
    (a :: b :: t).IsChain r ↔ r a b ∧ (b :: t).IsChain r := by
  first
  | exact List.isChain_cons_cons
  | exact List.isChain_cons₂

lemma walk_cons {a b : ℕ} {t : List ℕ} :
    Walk a (b :: t) ↔ (b = a + 1 ∨ a = b + 1) ∧ Walk b t := by
  change ((a :: b :: t).getLast? = some 0 ∧
    (a :: b :: t).IsChain (fun x y => y = x + 1 ∨ x = y + 1)) ↔ _
  rw [List.getLast?_cons_cons]
  constructor
  · intro h
    have hs := chain_parts.mp h.2
    exact ⟨hs.1, h.1, hs.2⟩
  · intro h
    exact ⟨h.2.1, chain_parts.mpr ⟨h.1, h.2.2⟩⟩

lemma profile_nil (a : ℕ) : Profile a [] :=
  ⟨List.isChain_singleton a, by simp⟩

lemma profile_cons {a b : ℕ} {u : List ℕ} :
    Profile a (b :: u) ↔ b ≤ a + 1 ∧ 0 < b ∧ Profile b u := by
  constructor
  · intro h
    have hs := chain_parts.mp h.1
    exact ⟨hs.1, h.2 b (by simp), hs.2,
      fun x hx => h.2 x (List.mem_cons.mpr (Or.inr hx))⟩
  · rintro ⟨hb, hp, ht⟩
    refine ⟨chain_parts.mpr ⟨hb, ht.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact ht.2 x hx

lemma profile_of_le {a b : ℕ} {u : List ℕ} (hab : a ≤ b)
    (h : Profile a u) : Profile b u := by
  cases u with
  | nil => exact profile_nil b
  | cons c u =>
      obtain ⟨hc, hp, ht⟩ := profile_cons.mp h
      exact profile_cons.mpr ⟨by omega, hp, ht⟩

lemma up_singleton (a : ℕ) : upHeights [a] = [] := by
  simp [upHeights]

lemma up_step {a b : ℕ} {t : List ℕ} (h : b = a + 1) :
    upHeights (a :: b :: t) = b :: upHeights (b :: t) := by
  simp only [upHeights, if_pos h]

lemma down_step {a b : ℕ} {t : List ℕ} (h : a = b + 1) :
    upHeights (a :: b :: t) = upHeights (b :: t) := by
  have hn : b ≠ a + 1 := by omega
  simp only [upHeights, if_neg hn]

lemma walk_projection (t : List ℕ) : ∀ a, Walk a t →
    Profile a (upHeights (a :: t)) ∧
      t.length = 2 * (upHeights (a :: t)).length + a := by
  induction t with
  | nil =>
      intro a h
      have ha : a = 0 := Option.some.inj h.1
      rw [up_singleton, ha]
      exact ⟨profile_nil 0, rfl⟩
  | cons b t ih =>
      intro a h
      obtain ⟨hstep, ht⟩ := walk_cons.mp h
      obtain ⟨hp, hl⟩ := ih b ht
      rcases hstep with hu | hd
      · rw [up_step hu]
        refine ⟨profile_cons.mpr ⟨by omega, by omega, hp⟩, ?_⟩
        simp only [List.length_cons]
        omega
      · rw [down_step hd]
        refine ⟨profile_of_le (by omega) hp, ?_⟩
        simp only [List.length_cons]
        omega

lemma walk_length_eq {a : ℕ} {t s : List ℕ}
    (ht : Walk a t) (hs : Walk a s)
    (he : upHeights (a :: t) = upHeights (a :: s)) : t.length = s.length := by
  rw [(walk_projection t a ht).2, (walk_projection s a hs).2, he]

lemma walk_unique (t : List ℕ) :
    ∀ (a : ℕ) (s : List ℕ), Walk a t → Walk a s →
      upHeights (a :: t) = upHeights (a :: s) → t = s := by
  induction t with
  | nil =>
      intro a s ht hs he
      have hl := walk_length_eq ht hs he
      cases s with
      | nil => rfl
      | cons c s =>
          simp only [List.length_nil, List.length_cons] at hl
          omega
  | cons b t ih =>
      intro a s ht hs he
      cases s with
      | nil =>
          have hl := walk_length_eq ht hs he
          simp only [List.length_nil, List.length_cons] at hl
          omega
      | cons c s =>
          obtain ⟨hstep, ht'⟩ := walk_cons.mp ht
          obtain ⟨hstep', hs'⟩ := walk_cons.mp hs
          rcases hstep with hu | hd
          · rcases hstep' with hu' | hd'
            · rw [up_step hu, up_step hu'] at he
              have hbc : b = c := by omega
              rw [← hbc] at hs' he ⊢
              exact congrArg (List.cons b) (ih b s ht' hs' (congrArg List.tail he))
            · rw [up_step hu, down_step hd'] at he
              have hp := (walk_projection s c hs').1
              rw [← he] at hp
              have hb := (profile_cons.mp hp).1
              omega
          · rcases hstep' with hu' | hd'
            · rw [down_step hd, up_step hu'] at he
              have hp := (walk_projection t b ht').1
              rw [he] at hp
              have hc := (profile_cons.mp hp).1
              omega
            · rw [down_step hd, down_step hd'] at he
              have hbc : b = c := by omega
              rw [← hbc] at hs' he ⊢
              exact congrArg (List.cons b) (ih b s ht' hs' he)

lemma realize (u : List ℕ) : ∀ a, Profile a u →
    ∃ t, Walk a t ∧ upHeights (a :: t) = u := by
  induction u with
  | nil =>
      intro a
      induction a with
      | zero =>
          intro _
          exact ⟨[], ⟨rfl, List.isChain_singleton 0⟩, up_singleton 0⟩
      | succ a ih =>
          intro _
          obtain ⟨t, ht, he⟩ := ih (profile_nil a)
          have hd : Nat.succ a = a + 1 := rfl
          refine ⟨a :: t, walk_cons.mpr ⟨Or.inr hd, ht⟩, ?_⟩
          rw [down_step hd, he]
  | cons b u ih =>
      intro a
      induction a with
      | zero =>
          intro h
          obtain ⟨hb, hp, ht⟩ := profile_cons.mp h
          have hu : b = 0 + 1 := by omega
          obtain ⟨t, hw, he⟩ := ih b ht
          refine ⟨b :: t, walk_cons.mpr ⟨Or.inl hu, hw⟩, ?_⟩
          rw [up_step hu, he]
      | succ a ihA =>
          intro h
          obtain ⟨hb, hp, ht⟩ := profile_cons.mp h
          by_cases hu : b = Nat.succ a + 1
          · obtain ⟨t, hw, he⟩ := ih b ht
            refine ⟨b :: t, walk_cons.mpr ⟨Or.inl hu, hw⟩, ?_⟩
            rw [up_step hu, he]
          · have hnext : Profile a (b :: u) :=
              profile_cons.mpr ⟨by omega, hp, ht⟩
            obtain ⟨t, hw, he⟩ := ihA hnext
            have hd : Nat.succ a = a + 1 := rfl
            refine ⟨a :: t, walk_cons.mpr ⟨Or.inr hd, hw⟩, ?_⟩
            rw [down_step hd, he]

lemma starts_at_zero {l : List ℕ} (h : l.head? = some 0) :
    ∃ t, l = 0 :: t := by
  cases l with
  | nil => simp at h
  | cons a t =>
      have ha : a = 0 := Option.some.inj h
      exact ⟨t, congrArg (fun x => x :: t) ha⟩

lemma dyck_cons {n : ℕ} {t : List ℕ} :
    0 :: t ∈ Dyck n ↔ t.length = 2 * n ∧ Walk 0 t := by
  change (t.length + 1 = 2 * n + 1 ∧
    (some (0 : ℕ) = some 0) ∧ Walk 0 t) ↔ _
  constructor
  · rintro ⟨hl, _, ht⟩
    exact ⟨by omega, ht⟩
  · rintro ⟨hl, ht⟩
    exact ⟨by omega, rfl, ht⟩

lemma height_cons {n : ℕ} {u : List ℕ} :
    0 :: u ∈ HSet n ↔ u.length = n ∧ Profile 0 u := by
  change (u.length + 1 = n + 1 ∧
    (some (0 : ℕ) = some 0) ∧ Profile 0 u) ↔ _
  constructor
  · rintro ⟨hl, _, hu⟩
    exact ⟨by omega, hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by omega, rfl, hu⟩

lemma dyck_parts {n : ℕ} {s : List ℕ} (h : s ∈ Dyck n) :
    ∃ t, s = 0 :: t ∧ t.length = 2 * n ∧ Walk 0 t := by
  have hh : s.head? = some 0 := by
    change s.length = 2 * n + 1 ∧ s.head? = some 0 ∧
      s.getLast? = some 0 ∧ s.IsChain (fun x y => y = x + 1 ∨ x = y + 1) at h
    exact h.2.1
  obtain ⟨t, rfl⟩ := starts_at_zero hh
  exact ⟨t, rfl, dyck_cons.mp h⟩

lemma height_parts {n : ℕ} {h : List ℕ} (hh : h ∈ HSet n) :
    ∃ u, h = 0 :: u ∧ u.length = n ∧ Profile 0 u := by
  have hhead : h.head? = some 0 := by
    change h.length = n + 1 ∧ h.head? = some 0 ∧
      h.IsChain (fun x y => y ≤ x + 1) ∧ ∀ x ∈ h.tail, 0 < x at hh
    exact hh.2.1
  obtain ⟨u, rfl⟩ := starts_at_zero hhead
  exact ⟨u, rfl, height_cons.mp hh⟩

end OMA.Arxiv190802259Proof

open OMA.Arxiv190802259Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨t, rfl, hlen, ht⟩ := dyck_parts hS
    obtain ⟨hp, hl⟩ := walk_projection t 0 ht
    exact height_cons.mpr ⟨by omega, hp⟩
  · intro S hS T hT he
    change 0 :: upHeights S = 0 :: upHeights T at he
    obtain ⟨t, rfl, _, ht⟩ := dyck_parts hS
    obtain ⟨s, rfl, _, hs⟩ := dyck_parts hT
    exact congrArg (List.cons 0) (walk_unique t 0 s ht hs (congrArg List.tail he))
  · intro H hH
    obtain ⟨u, rfl, hlen, hp⟩ := height_parts hH
    obtain ⟨t, ht, he⟩ := realize u 0 hp
    have hl := (walk_projection t 0 ht).2
    rw [he, hlen] at hl
    change ∃ S ∈ Dyck n, 0 :: upHeights S = 0 :: u
    exact ⟨0 :: t, dyck_cons.mpr ⟨by omega, ht⟩, congrArg (List.cons 0) he⟩
