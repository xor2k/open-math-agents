import OMAStatements.S_mo_143389

namespace OMA.S_mo_143389

private theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ((Finset.range (t + 1)).filter p).card =
      ((Finset.range t).filter p).card + if p t then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem uses_succ {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (a b : V) :
    uses w (t + 1) a b = uses w t a b +
      if s(w t, w (t + 1)) = s(a, b) then 1 else 0 :=
  card_filter_range_succ _ _

private theorem uses_mono {V : Type} [DecidableEq V] (w : ℕ → V) (a b : V) :
    Monotone (fun t => uses w t a b) := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))

private theorem uses_lt_of_step {V : Type} [DecidableEq V] (w : ℕ → V) (a b : V)
    {i j : ℕ} (hij : i < j) (hi : s(w i, w (i + 1)) = s(a, b)) :
    uses w i a b < uses w j a b := by
  have h := uses_mono w a b (Nat.succ_le_of_lt hij)
  change uses w (i + 1) a b ≤ uses w j a b at h
  rw [uses_succ, if_pos hi] at h
  omega

private def visits {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (a : V) : ℕ :=
  ((Finset.range T).filter (fun t => w t = a)).card

private theorem visits_succ {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (a : V) :
    visits w (t + 1) a = visits w t a + if w t = a then 1 else 0 :=
  card_filter_range_succ _ _

-- Each traversal of the edge accounts for an arrival at or a departure from b.
private theorem uses_le_visits {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (a b : V) :
    uses w T a b ≤ 2 * visits w T b + if w T = b then 1 else 0 := by
  induction T with
  | zero => simp [uses, visits]
  | succ t ih =>
    rw [uses_succ, visits_succ]
    by_cases h : s(w t, w (t + 1)) = s(a, b)
    · rw [if_pos h]
      rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨hb, _⟩
      all_goals
        simp only [hb, if_true] at ih ⊢
        split_ifs at ih ⊢ <;> omega
    · simp only [h, if_false]
      split_ifs at ih ⊢ <;> omega

private def prevIs {V : Type} (w : ℕ → V) (b : V) : ℕ → Prop
  | 0 => False
  | t + 1 => w t = b

-- A departure either follows an arrival from b or has a bounded pre-departure use count.
private theorem visits_le_of_adj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : ℕ → V} (hw : IsGreedyWalk G w) (T : ℕ) {a b : V} (hab : G.Adj a b) :
    visits w T a ≤ Fintype.card V * (uses w T a b + 1) + uses w T a b := by
  classical
  let times := (Finset.range T).filter (fun t => w t = a)
  let arrivals := times.filter (prevIs w b)
  let others := times.filter (fun t => ¬ prevIs w b t)
  have harrivals : arrivals.card ≤ uses w T a b := by
    unfold uses
    apply Finset.card_le_card_of_injOn Nat.pred
    · intro i hi
      change i ∈ arrivals at hi
      obtain ⟨hi, hprev⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiT, hia⟩ := Finset.mem_filter.mp hi
      cases i with
      | zero => exact False.elim hprev
      | succ i =>
        change w i = b at hprev
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.lt_of_succ_lt (Finset.mem_range.mp hiT)
        · change s(w i, w (i + 1)) = s(a, b)
          change w (i + 1) = a at hia
          rw [hprev, hia, Sym2.eq_swap]
    · intro i hi j hj hij
      change i ∈ arrivals at hi
      change j ∈ arrivals at hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      cases i with
      | zero => exact False.elim hi'
      | succ i =>
        cases j with
        | zero => exact False.elim hj'
        | succ j => exact congrArg Nat.succ hij
  have hothers : others.card ≤ Fintype.card V * (uses w T a b + 1) := by
    rw [← Finset.card_range (uses w T a b + 1), ← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun i => (w (i + 1), uses w i a (w (i + 1))))
    · intro i hi
      change i ∈ others at hi
      obtain ⟨hi, hprev⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiT, hia⟩ := Finset.mem_filter.mp hi
      refine Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_range.mpr ?_)
      apply Nat.lt_succ_of_le
      refine le_trans ?_ (uses_mono w a b (Finset.mem_range.mp hiT).le)
      cases i with
      | zero => simp [uses]
      | succ i =>
        change w i ≠ b at hprev
        have hAdj : G.Adj (w (i + 1)) b := by simpa only [hia] using hab
        simpa only [hia] using (hw.2.2 i b hAdj hprev.symm).2
    · intro i hi j hj heq
      change i ∈ others at hi
      change j ∈ others at hj
      have hia : w i = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hja : w j = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hdest : w (i + 1) = w (j + 1) := congrArg Prod.fst heq
      have hcount : uses w i a (w (i + 1)) = uses w j a (w (j + 1)) :=
        congrArg Prod.snd heq
      rw [hdest] at hcount
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((uses_lt_of_step w a (w (j + 1)) hij (by rw [hia, hdest])).ne hcount).elim
      · exact hij
      · exact ((uses_lt_of_step w a (w (j + 1)) hij (by rw [hja])).ne hcount.symm).elim
  calc
    visits w T a = arrivals.card + others.card :=
      (Finset.card_filter_add_card_filter_not (s := times) (prevIs w b)).symm
    _ ≤ _ := by omega

private theorem visits_bound_along_walk {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : ℕ → V} (hw : IsGreedyWalk G w) (T : ℕ)
    {a b : V} (p : G.Walk a b) :
    visits w T a + 1 ≤ (2 * (Fintype.card V + 1)) ^ p.length * (visits w T b + 1) := by
  let C := 2 * (Fintype.card V + 1)
  change visits w T a + 1 ≤ C ^ p.length * (visits w T b + 1)
  induction p with
  | nil => simp
  | @cons a c b hac q ih =>
    have huses : uses w T a c + 1 ≤ 2 * (visits w T c + 1) := by
      have h := uses_le_visits w T a c
      split_ifs at h <;> omega
    calc
      visits w T a + 1 ≤ (Fintype.card V + 1) * (uses w T a c + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (visits_le_of_adj hw T hac) 1
      _ ≤ (Fintype.card V + 1) * (2 * (visits w T c + 1)) :=
        Nat.mul_le_mul_left _ huses
      _ = C * (visits w T c + 1) := by dsimp [C]; ring
      _ ≤ C * (C ^ q.length * (visits w T b + 1)) := Nat.mul_le_mul_left C ih
      _ = C ^ (SimpleGraph.Walk.cons hac q).length * (visits w T b + 1) := by
        rw [SimpleGraph.Walk.length_cons, pow_succ']
        exact (mul_assoc C (C ^ q.length) (visits w T b + 1)).symm

end OMA.S_mo_143389

open OMA.S_mo_143389

theorem OMA.solution : type_of% @OMA.S_mo_143389.main := by
  refine ⟨fun n => n * (2 * (n + 1)) ^ n + 1, ?_⟩
  intro V _ _ G hG w hw v
  let N := Fintype.card V
  let C := 2 * (N + 1)
  let T := N * C ^ N + 1
  change ∃ t ≤ T, w t = v
  by_contra h
  have hzero : visits w T v = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨htT, htv⟩ := Finset.mem_filter.mp ht
    exact h ⟨t, (Finset.mem_range.mp htT).le, htv⟩
  have hbound (a : V) : visits w T a ≤ C ^ N := by
    obtain ⟨p, hp⟩ := hG.exists_isPath a v
    have hpath := visits_bound_along_walk hw T p
    rw [hzero, zero_add, mul_one] at hpath
    have hp' : C ^ p.length ≤ C ^ N :=
      Nat.pow_le_pow_right (by dsimp [C]; omega) hp.length_lt.le
    exact (Nat.le_succ _).trans (hpath.trans hp')
  have hsum : ∑ a : V, visits w T a = T := by
    simpa [visits] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.range T) (Finset.univ : Finset V) w)
  have htotal : T ≤ N * C ^ N := calc
    T = ∑ a : V, visits w T a := hsum.symm
    _ ≤ ∑ _a : V, C ^ N := Finset.sum_le_sum (fun a _ => hbound a)
    _ = N * C ^ N := by simp [N]
  exact (Nat.not_succ_le_self _) htotal
