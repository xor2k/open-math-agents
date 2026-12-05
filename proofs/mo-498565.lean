import OMAStatements.S_mo_498565
open OMA.S_mo_498565

def rowCount {β : Type} [DecidableEq β] :
    (k : ℕ) → (Fin k → β → Bool) → Finset β → ℕ
  | 0, _, _ => 1
  | k+1, p, s => ∑ a ∈ s, if p 0 a then rowCount k (fun i => p i.succ) (s.erase a) else 0

abbrev Rows {β : Type} (k : ℕ) (p : Fin k → β → Bool) (s : Finset β) :=
  { f : Fin k → β // Function.Injective f ∧ ∀ i, f i ∈ s ∧ p i (f i) = true }

def rowsSucc {β : Type} [DecidableEq β] (k : ℕ) (p : Fin (k+1) → β → Bool)
    (s : Finset β) :
    Rows (k+1) p s ≃
      Σ a : {a : β // a ∈ s.filter (fun a => p 0 a = true)},
        Rows k (fun i => p i.succ) (s.erase a.val) where
  toFun f :=
    ⟨⟨f.val 0, Finset.mem_filter.mpr (f.property.2 0)⟩,
      ⟨fun i => f.val i.succ, fun i j h => Fin.succ_injective _ (f.property.1 h), fun i => by
        obtain ⟨hm, hp⟩ := f.property.2 i.succ
        exact ⟨Finset.mem_erase.mpr
          ⟨fun h => Fin.succ_ne_zero i (f.property.1 h), hm⟩, hp⟩⟩⟩
  invFun v := by
    refine ⟨Fin.cons v.1.val v.2.val, ?_, ?_⟩
    · apply Fin.cons_injective_iff.mpr
      refine ⟨?_, v.2.property.1⟩
      rintro ⟨j, hj⟩
      exact (Finset.mem_erase.mp (v.2.property.2 j).1).1 hj
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Finset.mem_filter.mp v.1.property
      · simpa using And.intro (Finset.mem_of_mem_erase (v.2.property.2 j).1)
          (v.2.property.2 j).2
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv v := by
    rcases v with ⟨⟨a, ha⟩, ⟨f, hf⟩⟩
    rfl

theorem rowCount_eq_card {β : Type} [DecidableEq β] [Fintype β]
    (k : ℕ) (p : Fin k → β → Bool) (s : Finset β) :
    rowCount k p s = Fintype.card (Rows k p s) := by
  classical
  induction k generalizing s with
  | zero =>
    rw [rowCount]
    symm
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨Fin.elim0, ?_, ?_⟩, ?_⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro f
      apply Subtype.ext
      funext i
      exact i.elim0
  | succ k ih =>
    rw [Fintype.card_congr (rowsSucc k p s), Fintype.card_sigma, rowCount]
    simp_rw [← ih]
    rw [← Finset.sum_filter]
    exact (Finset.sum_finset_coe _ _).symm

theorem extCount_eq_rows {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extCount n σ = rowCount n (fun i a => decide (a ≠ i ∧ a ≠ σ i)) Finset.univ := by
  classical
  rw [rowCount_eq_card]
  let s := Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i, τ i ≠ i ∧ τ i ≠ σ i)
  have he : {τ // τ ∈ s} ≃ Rows n (fun i a => decide (a ≠ i ∧ a ≠ σ i)) Finset.univ := {
    toFun := fun τ => ⟨τ.val, τ.val.injective, fun i => by
      exact ⟨Finset.mem_univ _, decide_eq_true ((Finset.mem_filter.mp τ.property).2 i)⟩⟩
    invFun := fun f => ⟨Equiv.ofBijective f.val ⟨f.property.1,
      Finite.injective_iff_surjective.mp f.property.1⟩, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      exact of_decide_eq_true (f.property.2 i).2⟩
    left_inv := fun τ => Subtype.ext (Equiv.ext fun i => rfl)
    right_inv := fun f => rfl }
  exact (Fintype.card_coe s).symm.trans (Fintype.card_congr he)

theorem eq_count_of_conj {n : ℕ} {σ ρ : Equiv.Perm (Fin n)} (h : IsConj σ ρ) :
    extCount n σ = extCount n ρ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  subst ρ
  unfold extCount
  apply Finset.card_equiv (Equiv.permCongr c)
  intro τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht i
    simpa [Equiv.permCongr, Equiv.Perm.mul_apply] using
      And.intro (c.injective.ne (ht (c.symm i)).1) (c.injective.ne (ht (c.symm i)).2)
  · intro ht i
    have hh := ht (c i)
    simp [Equiv.permCongr, Equiv.Perm.mul_apply] at hh
    exact hh

def cycleLists : ℕ → ℕ → List (Multiset ℕ)
  | 0, n => if n = 0 then [0] else []
  | k+1, n => if n = 0 then [0] else
      (List.range (n+1)).flatMap fun a =>
        if 2 ≤ a then (cycleLists k (n-a)).map (fun m => a ::ₘ m) else []

theorem mem_cycleLists (k : ℕ) (m : Multiset ℕ) (hc : m.card ≤ k)
    (hm : ∀ a ∈ m, 2 ≤ a) : m ∈ cycleLists k m.sum := by
  induction k generalizing m with
  | zero =>
    have h : m = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [h, cycleLists]
  | succ k ih =>
    induction m using Multiset.induction_on with
    | empty => simp [cycleLists]
    | cons a m _ =>
      have ha := hm a (by simp)
      have hh : m.card ≤ k := by simpa using hc
      have hb : ∀ b ∈ m, 2 ≤ b := fun b h => hm b (by simp [h])
      rw [Multiset.sum_cons, cycleLists, if_neg (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      rw [if_pos ha, show a + m.sum - a = m.sum by omega]
      exact List.mem_map.mpr ⟨m, ih m hh hb, rfl⟩

theorem cycleLists_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ i) :
    σ.cycleType ∈ cycleLists n n := by
  have hs : σ.support = Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support, h i]
  have hsum : σ.cycleType.sum = n := by
    simp [Equiv.Perm.sum_cycleType, hs]
  have hm : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha =>
    Equiv.Perm.one_lt_of_mem_cycleType ha
  have hc : ∀ m : Multiset ℕ, (∀ a ∈ m, 2 ≤ a) → m.card ≤ m.sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro hmin
      have ha := hmin a (by simp)
      have hh := ih (fun b hb => hmin b (by simp [hb]))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      omega
  have hcard := hc _ hm
  rw [hsum] at hcard
  have hh := mem_cycleLists n σ.cycleType hcard hm
  simpa only [hsum] using hh

theorem cycle_cases8 : ∀ m ∈ cycleLists 8 8, m = {2, 2, 2, 2} ∨ m = {8} ∨ m = {5, 3} ∨ m = {4, 2, 2} ∨ m = {3, 3, 2} ∨ m = {6, 2} ∨ m = {4, 4} := by decide
theorem cycle_cases7 : ∀ m ∈ cycleLists 7 7, m = {4, 3} ∨ m = {7} ∨ m = {5, 2} ∨ m = {3, 2, 2} := by decide

def rep0 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  invFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  left_inv := by decide
  right_inv := by decide

def rep1 : Equiv.Perm (Fin 8) where
  toFun := ![1, 2, 3, 4, 5, 6, 7, 0]
  invFun := ![7, 0, 1, 2, 3, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep2 : Equiv.Perm (Fin 8) where
  toFun := ![1, 2, 3, 4, 0, 6, 7, 5]
  invFun := ![4, 0, 1, 2, 3, 7, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep3 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 5, 6, 7, 4]
  invFun := ![1, 0, 3, 2, 7, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep4 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 4, 2, 6, 7, 5]
  invFun := ![1, 0, 4, 2, 3, 7, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep5 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 4, 5, 6, 7, 2]
  invFun := ![1, 0, 7, 2, 3, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep6 : Equiv.Perm (Fin 8) where
  toFun := ![1, 2, 3, 0, 5, 6, 7, 4]
  invFun := ![3, 0, 1, 2, 7, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

def rep7 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 0, 5, 6, 4]
  invFun := ![3, 0, 1, 2, 6, 4, 5]
  left_inv := by decide
  right_inv := by decide

def rep8 : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 3, 4, 5, 6, 0]
  invFun := ![6, 0, 1, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

def rep9 : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 3, 4, 5, 6, 2]
  invFun := ![1, 0, 6, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

def rep10 : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 3, 2, 5, 6, 4]
  invFun := ![1, 0, 3, 2, 6, 4, 5]
  left_inv := by decide
  right_inv := by decide

theorem cyc0 : rep0.cycleType = {2, 2, 2, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt0 : extCount 8 rep0 = 4752 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc1 : rep1.cycleType = {8} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt1 : extCount 8 rep1 = 4738 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc2 : rep2.cycleType = {5, 3} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt2 : extCount 8 rep2 = 4738 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc3 : rep3.cycleType = {4, 2, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt3 : extCount 8 rep3 = 4744 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc4 : rep4.cycleType = {3, 3, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt4 : extCount 8 rep4 = 4740 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc5 : rep5.cycleType = {6, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt5 : extCount 8 rep5 = 4740 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc6 : rep6.cycleType = {4, 4} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt6 : extCount 8 rep6 = 4740 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc7 : rep7.cycleType = {4, 3} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt7 : extCount 7 rep7 = 578 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc8 : rep8.cycleType = {7} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt8 : extCount 7 rep8 = 579 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc9 : rep9.cycleType = {5, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt9 : extCount 7 rep9 = 580 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem cyc10 : rep10.cycleType = {3, 2, 2} := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem cnt10 : extCount 7 rep10 = 580 := by
  rw [extCount_eq_rows]
  decide +kernel

theorem eq_count_of_cycles {n : ℕ} {σ ρ : Equiv.Perm (Fin n)}
    (h : σ.cycleType = ρ.cycleType) : extCount n σ = extCount n ρ :=
  eq_count_of_conj (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)

theorem bounds8 (σ : Equiv.Perm (Fin 8)) (hs : ∀ i, σ i ≠ i) :
    4738 ≤ extCount 8 σ ∧ extCount 8 σ ≤ 4752 := by
  rcases cycle_cases8 _ (cycleLists_of_perm σ hs) with h | h | h | h | h | h | h
  · rw [eq_count_of_cycles (h.trans cyc0.symm), cnt0]
    decide
  · rw [eq_count_of_cycles (h.trans cyc1.symm), cnt1]
    decide
  · rw [eq_count_of_cycles (h.trans cyc2.symm), cnt2]
    decide
  · rw [eq_count_of_cycles (h.trans cyc3.symm), cnt3]
    decide
  · rw [eq_count_of_cycles (h.trans cyc4.symm), cnt4]
    decide
  · rw [eq_count_of_cycles (h.trans cyc5.symm), cnt5]
    decide
  · rw [eq_count_of_cycles (h.trans cyc6.symm), cnt6]
    decide

theorem bounds7 (σ : Equiv.Perm (Fin 7)) (hs : ∀ i, σ i ≠ i) :
    578 ≤ extCount 7 σ := by
  rcases cycle_cases7 _ (cycleLists_of_perm σ hs) with h | h | h | h
  · rw [eq_count_of_cycles (h.trans cyc7.symm), cnt7]
  · rw [eq_count_of_cycles (h.trans cyc8.symm), cnt8]
    decide
  · rw [eq_count_of_cycles (h.trans cyc9.symm), cnt9]
    decide
  · rw [eq_count_of_cycles (h.trans cyc10.symm), cnt10]
    decide

theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  refine ⟨⟨⟨rep0, by decide, cnt0⟩, ?_⟩, ⟨⟨rep1, by decide, cnt1⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro m ⟨σ, hs, rfl⟩
    exact (bounds8 σ hs).2
  · rintro m ⟨σ, hs, rfl⟩
    exact (bounds8 σ hs).1
  · intro σ _ h
    exact (eq_count_of_cycles (h.trans cyc0.symm)).trans cnt0
  · intro σ _ h
    rcases h with h | h
    · exact (eq_count_of_cycles (h.trans cyc1.symm)).trans cnt1
    · exact (eq_count_of_cycles (h.trans cyc2.symm)).trans cnt2
  · intro σ τ _ _ hs ht
    have hs' := (eq_count_of_cycles (hs.trans cyc7.symm)).trans cnt7
    have ht' := (eq_count_of_cycles (ht.trans cyc8.symm)).trans cnt8
    rw [hs', ht']
    exact ⟨bounds7, by decide⟩
