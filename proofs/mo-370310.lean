import OMAStatements.S_mo_370310

namespace OMA.P370310
open OMA.S_mo_370310

theorem mem_zip_tail {α : Type*} {l : List α} {x y : α} (h : (x, y) ∈ l.zip l.tail) :
    ∃ n, ∃ h1 : n + 1 < l.length, l[n] = x ∧ l[n + 1] = y := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, List.length_tail] at hi
  refine ⟨i, by omega, ?_⟩
  rw [List.getElem_zip] at he
  simp only [Prod.mk.injEq, List.getElem_tail] at he
  exact he

theorem zip_tail_mem {α : Type*} (l : List α) (n : ℕ) (h : n + 1 < l.length) :
    (l[n], l[n + 1]) ∈ l.zip l.tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨n, by simp; omega, ?_⟩
  rw [List.getElem_zip]
  simp

theorem mem_of_zip_tail {α : Type*} {l : List α} {x y : α} (h : (x, y) ∈ l.zip l.tail) :
    x ∈ l ∧ y ∈ l := by
  obtain ⟨n, h1, rfl, rfl⟩ := mem_zip_tail h
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem hasEdge_mem {α : Type*} {l : List α} {x y : α} (h : HasEdge l x y) : x ∈ l ∧ y ∈ l := by
  rcases h.2 with h | h
  · exact mem_of_zip_tail h
  · exact (mem_of_zip_tail h).symm

theorem crossing {α : Type*} (L : α → Prop) : ∀ l : List α, l ≠ [] →
    (∀ a, l.head? = some a → L a) → (∀ b, l.getLast? = some b → ¬ L b) →
    ∃ x y, (x, y) ∈ l.zip l.tail ∧ L x ∧ ¬ L y := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hh hl
    cases t with
    | nil =>
      exact absurd (hh a rfl) (hl a rfl)
    | cons b t' =>
      by_cases hb : L b
      · obtain ⟨x, y, hxy, hx, hy⟩ := ih (by simp) (by simp; exact hb)
          (by intro c hc; apply hl; simpa [List.getLast?_cons_cons] using hc)
        refine ⟨x, y, ?_, hx, hy⟩
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        right; simpa using hxy
      · exact ⟨a, b, by simp, hh a rfl, hb⟩

theorem nodup_succ_unique {α : Type*} {l : List α} (hl : l.Nodup) (t : ℕ) (ht : t < l.length)
    {y : α} (h : (l[t], y) ∈ l.zip l.tail) : ∃ h' : t + 1 < l.length, y = l[t + 1] := by
  obtain ⟨n, h1, hx, hy⟩ := mem_zip_tail h
  have : n = t := (List.Nodup.getElem_inj_iff hl).mp hx
  subst this
  exact ⟨h1, hy.symm⟩

theorem nodup_pred_unique {α : Type*} {l : List α} (hl : l.Nodup) (t : ℕ) (ht : t < l.length)
    {y : α} (h : (y, l[t]) ∈ l.zip l.tail) : ∃ s, ∃ hs : s + 1 = t, y = l[s] := by
  obtain ⟨n, h1, hx, hy⟩ := mem_zip_tail h
  have : n + 1 = t := (List.Nodup.getElem_inj_iff hl).mp hy
  exact ⟨n, this, hx.symm⟩

theorem first_edge {v c : ℕ} (F : Formula v c) (period : Bool) (p : List (Vertex v c))
    (hp : Valid F period p) : ∃ y, (Vertex.start, y) ∈ p.zip p.tail := by
  obtain ⟨hnd, hh, hl, _⟩ := hp
  cases p with
  | nil => simp at hh
  | cons a t =>
    simp at hh; subst hh
    cases t with
    | nil => simp at hl
    | cons b t' => exact ⟨b, by simp⟩

theorem start_not_var {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    Vertex.start ∉ variableChain F i b := by
  simp [variableChain]

theorem part1 {v c : ℕ} (F : Formula v c) : ¬ ∃ p, ∀ period : Bool, Valid F period p := by
  rintro ⟨p, hp⟩
  obtain ⟨y, hy⟩ := first_edge F true p (hp true)
  have h1 := (hp true).2.2.2 _ hy
  have h2 := (hp false).2.2.2 _ hy
  simp only [available, if_true] at h1
  simp only [available, Bool.false_eq_true, if_false] at h2
  have e1 : y = Vertex.clause 0 := by
    rcases h1 with h | h | ⟨j, k, h⟩
    · rcases h with ⟨hne, h | h⟩ <;> simp at h
      exact h
    · have := (hasEdge_mem h).1; simp at this
    · have := (hasEdge_mem h).1; simp [clauseChain] at this
  have e2 : y = Vertex.variable 0 := by
    rcases h2 with h | h | ⟨i, b, h⟩
    · rcases h with ⟨hne, h | h⟩ <;> simp at h
      exact h
    · have := (hasEdge_mem h).1; simp at this
    · exact absurd (hasEdge_mem h).1 (start_not_var F i b)
  rw [e1] at e2
  cases e2

def occs {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) : List (Vertex v c) :=
  (List.finRange c).flatMap (fun j =>
    ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))

theorem chain_eq {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    variableChain F i b = Vertex.variable i.castSucc :: (occs F i b ++ [Vertex.variable i.succ]) := by
  simp [variableChain, occs]

theorem mem_occs {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (x : Vertex v c) :
    x ∈ occs F i b ↔ ∃ j k, x = Vertex.occurrence j k ∧ F j k = (i, b) := by
  simp [occs]
  constructor
  · rintro ⟨j, k, h1, h2⟩; exact ⟨j, k, h2.symm, h1⟩
  · rintro ⟨j, k, h1, h2⟩; exact ⟨j, k, h2, h1.symm⟩

theorem occs_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) : (occs F i b).Nodup := by
  unfold occs
  rw [List.nodup_flatMap]
  constructor
  · intro j _
    apply List.Nodup.map (fun a b h => by cases h; rfl)
    exact (List.nodup_finRange 3).filter _
  · apply List.Pairwise.imp_of_mem _ (List.nodup_finRange c)
    intro a b' _ _ hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    simp at hx hx'
    obtain ⟨k, _, rfl⟩ := hx
    obtain ⟨k', _, h⟩ := hx'
    cases h
    exact hab rfl

theorem chain_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).Nodup := by
  rw [chain_eq]
  apply List.nodup_cons.mpr
  constructor
  · simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · intro h; obtain ⟨j, k, h, _⟩ := (mem_occs F i b _).mp h; cases h
    · intro h
      have := Vertex.variable.inj h
      exact absurd this Fin.castSucc_lt_succ.ne
  · apply List.Nodup.append (occs_nodup F i b) (List.nodup_singleton _)
    rw [List.disjoint_singleton]
    intro h; obtain ⟨j, k, h, _⟩ := (mem_occs F i b _).mp h; cases h

theorem interior {v c : ℕ} (F : Formula v c) (period : Bool) (P : List (Vertex v c))
    (hP : Valid F period P) (o : Vertex v c) (ho : o ∈ P) (h1 : o ≠ Vertex.start)
    (h2 : o ≠ Vertex.finish) :
    ∃ a b, (a, o) ∈ P.zip P.tail ∧ (o, b) ∈ P.zip P.tail ∧ a ≠ b := by
  obtain ⟨hnd, hh, hl, _⟩ := hP
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ho
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply h1
    rw [List.head?_eq_getElem?] at hh
    simp [List.getElem?_eq_getElem hn] at hh
    exact hh
  have hnl : n + 1 < P.length := by
    by_contra hc
    have : n = P.length - 1 := by omega
    apply h2
    rw [List.getLast?_eq_getElem?] at hl
    simp only [← this, List.getElem?_eq_getElem hn, Option.some.injEq] at hl
    exact hl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨P[m], P[m + 1 + 1], zip_tail_mem P m hn, zip_tail_mem P (m + 1) hnl, ?_⟩
  intro h
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  omega

theorem clause_cover {v c : ℕ} (F : Formula v c) (Q : List (Vertex v c)) (hQ : Valid F true Q)
    (j : Fin c) : ∃ k, Vertex.occurrence j k ∈ Q := by
  let L : Vertex v c → Prop := fun x => x = Vertex.start ∨
    (∃ j' : Fin (c + 1), x = Vertex.clause j' ∧ j' ≤ j.castSucc) ∨
    (∃ j' k, x = Vertex.occurrence j' k ∧ j' < j)
  obtain ⟨hnd, hh, hl, hav⟩ := hQ
  obtain ⟨x, y, hxy, hx, hy⟩ := crossing L Q (by rintro rfl; simp at hh)
    (by intro a ha; rw [hh] at ha; cases ha; left; rfl)
    (by intro b hb; rw [hl] at hb; cases hb; simp [L])
  have hav' := hav _ hxy
  simp only [available, if_true] at hav'
  rcases hav' with ⟨hne, h | h⟩ | ⟨hne, h | h⟩ | ⟨j', k, hne, h | h⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy; try omega
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy
  · simp [clauseChain] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hj : j' = j := by
        simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy
        apply Fin.ext; omega
      subst hj; exact ⟨k, (mem_of_zip_tail hxy).2⟩
    · exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy; omega
  · simp [clauseChain] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy; omega
    · exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx hy; omega

theorem hasEdge_symm {α : Type*} {l : List α} {x y : α} (h : HasEdge l x y) : HasEdge l y x :=
  ⟨h.1.symm, h.2.symm⟩

theorem avail_symm {v c : ℕ} (F : Formula v c) (period : Bool) {x y : Vertex v c}
    (h : available F period x y) : available F period y x := by
  unfold available at *
  split_ifs at * with hp
  · rcases h with h | h | ⟨j, k, h⟩
    · exact Or.inl (hasEdge_symm h)
    · exact Or.inr (Or.inl (hasEdge_symm h))
    · exact Or.inr (Or.inr ⟨j, k, hasEdge_symm h⟩)
  · rcases h with h | h | ⟨j, k, h⟩
    · exact Or.inl (hasEdge_symm h)
    · exact Or.inr (Or.inl (hasEdge_symm h))
    · exact Or.inr (Or.inr ⟨j, k, hasEdge_symm h⟩)

theorem chain_get_class {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (m : ℕ)
    (hm : m < (variableChain F i b).length) (h1 : 1 ≤ m) :
    (∃ j k, (variableChain F i b)[m] = Vertex.occurrence j k ∧ F j k = (i, b)) ∨
      (variableChain F i b)[m] = Vertex.variable i.succ := by
  have hmem : (variableChain F i b)[m] ∈ occs F i b ++ [Vertex.variable i.succ] := by
    have e := chain_eq F i b
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : (variableChain F i b)[m' + 1] = (occs F i b ++ [Vertex.variable i.succ])[m']'(by
        have := congrArg List.length e; simp at this hm ⊢; omega) := by
      simp only [e, List.getElem_cons_succ]
    rw [this]; exact List.getElem_mem _
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h | h
  · left; exact (mem_occs F i b _).mp h
  · right; exact h

theorem chain_get_zero {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool)
    (h0 : 0 < (variableChain F i b).length) :
    (variableChain F i b)[0] = Vertex.variable i.castSucc := by
  simp [chain_eq]

theorem neighbor {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (t : ℕ)
    (ht : t < (variableChain F i b).length) (j : Fin c) (k : Fin 3)
    (ho : (variableChain F i b)[t] = Vertex.occurrence j k) (y : Vertex v c)
    (hy : available F false (Vertex.occurrence j k) y) :
    (∃ h' : t + 1 < (variableChain F i b).length, y = (variableChain F i b)[t + 1]) ∨
      (∃ s, ∃ hs : s + 1 = t, y = (variableChain F i b)[s]) := by
  have hFjk : F j k = (i, b) := by
    have : Vertex.occurrence j k ∈ variableChain F i b := ho ▸ List.getElem_mem _
    rw [chain_eq] at this
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at this
    rcases this with h | h | h
    · cases h
    · obtain ⟨j', k', h, h'⟩ := (mem_occs F i b _).mp h
      cases h; exact h'
    · cases h
  simp only [available, Bool.false_eq_true, if_false] at hy
  rcases hy with h | h | ⟨i2, b2, h⟩
  · have := (hasEdge_mem h).1; simp at this
  · have := (hasEdge_mem h).1; simp at this
  · have hmem := (hasEdge_mem h).1
    rw [chain_eq] at hmem
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    have hib : (i2, b2) = (i, b) := by
      rcases hmem with h' | h' | h'
      · cases h'
      · obtain ⟨j', k', h', h''⟩ := (mem_occs F i2 b2 _).mp h'
        cases h'; rw [← h'', hFjk]
      · cases h'
    simp only [Prod.mk.injEq] at hib
    obtain ⟨rfl, rfl⟩ := hib
    rw [← ho] at h
    rcases h.2 with h' | h'
    · left; exact nodup_succ_unique (chain_nodup F i2 b2) t ht h'
    · right; exact nodup_pred_unique (chain_nodup F i2 b2) t ht h'

theorem var_chain {v c : ℕ} (F : Formula v c) (P : List (Vertex v c)) (hP : Valid F false P)
    (i : Fin v) : ∃ b, ∀ j k, F j k = (i, b) → Vertex.occurrence j k ∈ P := by
  let L : Vertex v c → Prop := fun x => x = Vertex.start ∨
    (∃ i' : Fin (v + 1), x = Vertex.variable i' ∧ i' ≤ i.castSucc) ∨
    (∃ j k, x = Vertex.occurrence j k ∧ (F j k).1 < i)
  have hP' := hP
  obtain ⟨hnd, hh, hl, hav⟩ := hP
  obtain ⟨x, y, hxy, hx, hy⟩ := crossing L P (by rintro rfl; simp at hh)
    (by intro a ha; rw [hh] at ha; cases ha; left; rfl)
    (by intro b hb; rw [hl] at hb; cases hb; simp [L])
  have hav' := hav _ hxy
  simp only [available, Bool.false_eq_true, if_false] at hav'
  -- classification of L on chain elements
  have hclass : ∀ (i' : Fin v) (b' : Bool) (m : ℕ) (hm : m < (variableChain F i' b').length),
      1 ≤ m → (L (variableChain F i' b')[m] ↔ i' < i) := by
    intro i' b' m hm h1
    rcases chain_get_class F i' b' m hm h1 with ⟨j, k, he, hF⟩ | he
    · rw [he]; simp [L, hF]
    · rw [he]; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def]
  have hclass0 : ∀ (i' : Fin v) (b' : Bool) (hm : 0 < (variableChain F i' b').length),
      (L (variableChain F i' b')[0] ↔ i' ≤ i) := by
    intro i' b' hm
    rw [chain_get_zero]
    simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def]
  obtain ⟨b, hl1, hb1⟩ : ∃ b, ∃ hl1 : 1 < (variableChain F i b).length,
      (variableChain F i b)[1] ∈ P := by
    rcases hav' with ⟨hne, h | h⟩ | ⟨hne, h | h⟩ | ⟨i', b', hne, h | h⟩
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exfalso; exact hy (Or.inr (Or.inl ⟨0, rfl, Fin.zero_le _⟩))
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exfalso; exact hy (Or.inl rfl)
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exfalso; simp [L, -Fin.val_fin_le, -Fin.val_fin_lt, Fin.le_def, Fin.lt_def] at hx; omega
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      exfalso; simp [L] at hx
    · obtain ⟨n, hn, rfl, rfl⟩ := mem_zip_tail h
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have e1 := (hclass0 i' b' (by omega)).mp hx
        have e2 := (hclass i' b' 1 hn le_rfl).not.mp hy
        have : i' = i := le_antisymm e1 (not_lt.mp e2)
        subst this
        exact ⟨b', hn, (mem_of_zip_tail hxy).2⟩
      · exfalso
        exact hy ((hclass i' b' (n + 1) hn (by omega)).mpr ((hclass i' b' n (by omega) h0).mp hx))
    · obtain ⟨n, hn, rfl, rfl⟩ := mem_zip_tail h
      exfalso
      have e1 := (hclass i' b' (n + 1) hn (by omega)).mp hx
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact hy ((hclass0 i' b' (by omega)).mpr e1.le)
      · exact hy ((hclass i' b' n (by omega) h0).mpr e1)
  refine ⟨b, ?_⟩
  have hprop : ∀ t, 1 ≤ t → ∀ ht : t < (variableChain F i b).length, (variableChain F i b)[t] ∈ P := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base => intro _; exact hb1
    | succ t ht1 ih =>
      intro ht
      have hlt : (variableChain F i b)[t] ∈ P := ih (by omega)
      rcases chain_get_class F i b t (by omega) ht1 with ⟨j, k, he, hF⟩ | he
      · rw [he] at hlt
        obtain ⟨a, b'', ha, hb'', hab⟩ := interior F false P hP' _ hlt (by simp) (by simp)
        have na := neighbor F i b t (by omega) j k he a (avail_symm F false (hav _ ha))
        have nb := neighbor F i b t (by omega) j k he b'' (hav _ hb'')
        have haP := (mem_of_zip_tail ha).1
        have hbP := (mem_of_zip_tail hb'').2
        rcases na with ⟨_, rfl⟩ | ⟨s, hs, rfl⟩
        · exact haP
        · rcases nb with ⟨_, rfl⟩ | ⟨s', hs', rfl⟩
          · exact hbP
          · exfalso; apply hab
            have : s = s' := by omega
            subst this; rfl
      · exfalso
        have hlast : (variableChain F i b)[(variableChain F i b).length - 1] = Vertex.variable i.succ := by
          simp [chain_eq]
        have := (List.Nodup.getElem_inj_iff (chain_nodup F i b)).mp (he.trans hlast.symm)
        omega
  intro j k hF
  have hmem : Vertex.occurrence j k ∈ variableChain F i b := by
    rw [chain_eq]
    simp only [List.mem_cons, List.mem_append, List.mem_singleton]
    right; left; exact (mem_occs F i b _).mpr ⟨j, k, rfl, hF⟩
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem hmem
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [chain_get_zero] at he
    cases he
  · rw [← he]; exact hprop t h0 ht


theorem chain_iff_zip {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, List.IsChain R l ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.isChain_cons_cons, chain_iff_zip R (b :: l)]
    simp

theorem chain_self {α : Type*} (l : List α) (hl : l.Nodup) :
    List.IsChain (fun x y => HasEdge l x y) l := by
  rw [chain_iff_zip]
  intro e he
  refine ⟨?_, Or.inl he⟩
  obtain ⟨n, h1, hx, hy⟩ := mem_zip_tail he
  rw [← hx, ← hy]
  intro h
  have := (List.Nodup.getElem_inj_iff hl).mp h
  omega

theorem build {V : Type*} (R : V → V → Prop) (s fin : V) (N : ℕ) (node : ℕ → V)
    (seg : ℕ → List V) (lev : V → ℕ)
    (h0 : R s (node 0)) (hlast : R (node N) fin)
    (hch : ∀ i < N, List.IsChain R (node i :: seg i ++ [node (i+1)]))
    (hnd : ∀ i < N, (node i :: seg i).Nodup)
    (hlev : ∀ i < N, ∀ x ∈ node i :: seg i, lev x = i + 1)
    (hs : lev s = 0) (hN : lev (node N) = N + 1) (hfin : lev fin = N + 2) :
    (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin]).Nodup ∧
    (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin]).head? = some s ∧
    (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin]).getLast? = some fin ∧
    ∀ e ∈ (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin]).zip
      (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin]).tail, R e.1 e.2 := by
  have hmem : ∀ x ∈ (List.range N).flatMap (fun i => node i :: seg i), 1 ≤ lev x ∧ lev x ≤ N := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [List.mem_range] at hi
    have := hlev i hi x hx
    omega
  refine ⟨?_, by simp, (by
    show ((s :: (List.range N).flatMap (fun i => node i :: seg i)) ++ [node N, fin]).getLast? = _
    rw [List.getLast?_append]; simp), ?_⟩
  · have hfl : ((List.range N).flatMap (fun i => node i :: seg i)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun i hi => hnd i (List.mem_range.mp hi), ?_⟩
      apply List.Pairwise.imp_of_mem _ (List.nodup_range)
      intro a b ha hb hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      have e1 := hlev a (List.mem_range.mp ha) x hx
      have e2 := hlev b (List.mem_range.mp hb) x hx'
      exact hab (by omega)
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => by have := hmem _ h; omega, fun h => ?_, fun h => ?_⟩
      · have := congrArg lev h; omega
      · have := congrArg lev h; omega
    · apply List.Nodup.append hfl
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true]
        refine ⟨fun h => ?_, not_false⟩
        have := congrArg lev h; omega
      · rw [List.disjoint_right]
        intro x hx hx'
        have := hmem _ hx'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
  · rw [← chain_iff_zip]
    have key : ∀ n ≤ N, List.IsChain R
        (s :: (List.range n).flatMap (fun i => node i :: seg i) ++ [node n]) := by
      intro n hn
      induction n with
      | zero => simp [List.isChain_cons_cons, h0]
      | succ n ih =>
        have ih := ih (by omega)
        have e : s :: (List.range (n+1)).flatMap (fun i => node i :: seg i) ++ [node (n+1)] =
            (s :: (List.range n).flatMap (fun i => node i :: seg i)) ++
              (node n :: seg n ++ [node (n+1)]) := by
          simp [List.range_succ, List.flatMap_append]
        rw [e]
        have ih' : List.IsChain R ((s :: (List.range n).flatMap (fun i => node i :: seg i)) ++
          [node n]) := ih
        rw [List.isChain_append] at ih'
        show List.IsChain R ((s :: (List.range n).flatMap (fun i => node i :: seg i)) ++ _)
        apply List.IsChain.append ih'.1 (hch n (by omega))
        intro x hx y hy
        simp at hy
        subst hy
        exact ih'.2.2 x hx _ (by simp)
    have k := key N le_rfl
    have e : s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N, fin] =
        (s :: (List.range N).flatMap (fun i => node i :: seg i) ++ [node N]) ++ [fin] := by simp
    rw [e]
    apply List.IsChain.append k (List.isChain_singleton _)
    intro x hx y hy
    have hx' : x = node N := by
      have : ((s :: (List.range N).flatMap (fun i => node i :: seg i)) ++ [node N]).getLast? =
        some x := hx
      rw [List.getLast?_append] at this; simpa [eq_comm] using this
    simp at hy
    subst hy hx'
    exact hlast

def pnode (v c : ℕ) (n : ℕ) : Vertex v c := if h : n < v + 1 then .variable ⟨n, h⟩ else .start
def pseg {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (n : ℕ) : List (Vertex v c) :=
  if h : n < v then occs F ⟨n, h⟩ (!a ⟨n, h⟩) else []
def plev {v c : ℕ} (F : Formula v c) : Vertex v c → ℕ
  | .start => 0
  | .finish => v + 2
  | .variable i => i.val + 1
  | .clause _ => 0
  | .occurrence j k => (F j k).1.val + 1
def pPath {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) : List (Vertex v c) :=
  Vertex.start :: (List.range v).flatMap (fun i => pnode v c i :: pseg F a i) ++
    [pnode v c v, Vertex.finish]

theorem pchain_eq {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (i : ℕ) (hi : i < v) :
    pnode v c i :: pseg F a i ++ [pnode v c (i + 1)] = variableChain F ⟨i, hi⟩ (!a ⟨i, hi⟩) := by
  rw [chain_eq]
  simp [pnode, pseg, hi, Fin.castSucc, Fin.succ, show i < v + 1 by omega]

theorem pValid {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) : Valid F false (pPath F a) := by
  unfold Valid pPath
  apply build (available F false) Vertex.start Vertex.finish v (pnode v c) (pseg F a) (plev F)
  · left; refine ⟨by simp [pnode], Or.inl ?_⟩; simp [pnode]; try rfl
  · right; left; refine ⟨by simp [pnode], Or.inl ?_⟩; simp [pnode]; try rfl
  · intro i hi
    rw [pchain_eq F a i hi]
    apply List.IsChain.imp _ (chain_self _ (chain_nodup F _ _))
    intro x y h
    right; right; exact ⟨_, _, h⟩
  · intro i hi
    have := chain_nodup F ⟨i, hi⟩ (!a ⟨i, hi⟩)
    rw [← pchain_eq F a i hi] at this
    exact this.of_append_left
  · intro i hi x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [pnode, plev, show i < v + 1 by omega]
    · simp only [pseg, hi, dite_true] at hx
      obtain ⟨j, k, rfl, hF⟩ := (mem_occs F _ _ _).mp hx
      simp [plev, hF]
  · rfl
  · simp [pnode, plev]
  · rfl

theorem pmem {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (x : Vertex v c) (hx : x ∈ pPath F a) :
    x = .start ∨ x = .finish ∨ (∃ i, x = .variable i) ∨
      ∃ j k, x = .occurrence j k ∧ (F j k).2 = !a (F j k).1 := by
  simp only [pPath, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | ⟨i, hi, rfl | hx⟩) | rfl | rfl
  · left; rfl
  · unfold pnode; split_ifs <;> simp
  · simp only [pseg, hi, dite_true] at hx
    obtain ⟨j, k, rfl, hF⟩ := (mem_occs F _ _ _).mp hx
    right; right; right; exact ⟨j, k, rfl, by rw [hF]⟩
  · unfold pnode; split_ifs <;> simp
  · right; left; rfl

def qnode (v c : ℕ) (n : ℕ) : Vertex v c := if h : n < c + 1 then .clause ⟨n, h⟩ else .start
def qseg {v c : ℕ} (kk : Fin c → Fin 3) (n : ℕ) : List (Vertex v c) :=
  if h : n < c then [.occurrence ⟨n, h⟩ (kk ⟨n, h⟩)] else []
def qlev {v c : ℕ} : Vertex v c → ℕ
  | .start => 0
  | .finish => c + 2
  | .variable _ => 0
  | .clause j => j.val + 1
  | .occurrence j _ => j.val + 1
def qPath {v c : ℕ} (kk : Fin c → Fin 3) : List (Vertex v c) :=
  Vertex.start :: (List.range c).flatMap (fun i => qnode v c i :: qseg kk i) ++
    [qnode v c c, Vertex.finish]

theorem qchain_eq {v c : ℕ} (kk : Fin c → Fin 3) (i : ℕ) (hi : i < c) :
    qnode v c i :: qseg kk i ++ [qnode v c (i + 1)] = clauseChain ⟨i, hi⟩ (kk ⟨i, hi⟩) := by
  simp [clauseChain, qnode, qseg, hi, Fin.castSucc, Fin.succ, show i < c + 1 by omega]

theorem clauseChain_nodup {v c : ℕ} (j : Fin c) (k : Fin 3) :
    (clauseChain j k : List (Vertex v c)).Nodup := by
  simp [clauseChain, Fin.ext_iff]

theorem qValid {v c : ℕ} (F : Formula v c) (kk : Fin c → Fin 3) :
    Valid F true (qPath kk : List (Vertex v c)) := by
  unfold Valid qPath
  apply build (available F true) Vertex.start Vertex.finish c (qnode v c) (qseg kk) qlev
  · left; refine ⟨by simp [qnode], Or.inl ?_⟩; simp [qnode]; try rfl
  · right; left; refine ⟨by simp [qnode], Or.inl ?_⟩; simp [qnode]; try rfl
  · intro i hi
    rw [qchain_eq kk i hi]
    apply List.IsChain.imp _ (chain_self _ (clauseChain_nodup _ _))
    intro x y h
    right; right; exact ⟨_, _, h⟩
  · intro i hi
    have := clauseChain_nodup (v := v) ⟨i, hi⟩ (kk ⟨i, hi⟩)
    rw [← qchain_eq kk i hi] at this
    exact this.of_append_left
  · intro i hi x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [qnode, qlev, show i < c + 1 by omega]
    · simp only [qseg, hi, dite_true, List.mem_singleton] at hx
      subst hx; simp [qlev]
  · rfl
  · simp [qnode, qlev]
  · rfl

theorem qmem {v c : ℕ} (kk : Fin c → Fin 3) (x : Vertex v c) (hx : x ∈ qPath kk) :
    x = .start ∨ x = .finish ∨ (∃ j, x = .clause j) ∨ ∃ j, x = .occurrence j (kk j) := by
  simp only [qPath, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | ⟨i, hi, rfl | hx⟩) | rfl | rfl
  · left; rfl
  · unfold qnode; split_ifs <;> simp
  · simp only [qseg, hi, dite_true, List.mem_singleton] at hx
    subst hx
    right; right; right; exact ⟨_, rfl⟩
  · unfold qnode; split_ifs <;> simp
  · right; left; rfl

theorem backward {v c : ℕ} (F : Formula v c) (P Q : List (Vertex v c))
    (hP : Valid F false P) (hQ : Valid F true Q) (hd : DisjointInside P Q) : Satisfiable F := by
  choose b hb using var_chain F P hP
  refine ⟨fun i => !b i, fun j => ?_⟩
  obtain ⟨k, hk⟩ := clause_cover F Q hQ j
  refine ⟨k, ?_⟩
  by_contra hne
  have : F j k = ((F j k).1, b (F j k).1) := by
    ext
    · rfl
    · simp only
      cases h1 : (F j k).2 <;> cases h2 : b (F j k).1 <;> simp_all
  have hm := hb _ j k this
  rcases hd _ hm hk with h | h <;> cases h

theorem part2 {v c : ℕ} (F : Formula v c) : (Satisfiable F ↔
    ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q) := by
  constructor
  · rintro ⟨a, ha⟩
    choose kk hkk using ha
    refine ⟨pPath F a, qPath kk, ?_, ?_⟩
    · intro x hx hx'
      rcases pmem F a x hx with h | h | ⟨i, rfl⟩ | ⟨j, k, rfl, hF⟩
      · left; exact h
      · right; exact h
      · rcases qmem kk _ hx' with h | h | ⟨j, h⟩ | ⟨j, h⟩ <;> cases h
      · rcases qmem kk _ hx' with h | h | ⟨j', h⟩ | ⟨j', h⟩ <;> cases h
        exfalso
        have := hkk j
        rw [hF] at this
        cases h1 : a (F j (kk j)).1 <;> simp_all
    · intro period
      cases period
      · left; exact pValid F a
      · right; exact qValid F kk
  · rintro ⟨p, q, hd, h⟩
    have hd' : DisjointInside q p := fun x hx hx' => hd x hx' hx
    rcases h false with h0 | h0 <;> rcases h true with h1 | h1
    · exact absurd ⟨p, fun b => by cases b; exact h0; exact h1⟩ (part1 F)
    · exact backward F p q h0 h1 hd
    · exact backward F q p h0 h1 hd'
    · exact absurd ⟨q, fun b => by cases b; exact h0; exact h1⟩ (part1 F)

end OMA.P370310

theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro v c F
  exact ⟨OMA.P370310.part1 F, OMA.P370310.part2 F⟩
