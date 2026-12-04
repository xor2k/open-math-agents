import OMAStatements.S_mo_278259

open OMA.S_mo_278259

private def approx (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => f 0
  | k + 1, n => if n = k + 1 then f (k + 1) else approx f k n

private lemma approx_primrec (f : ℕ → ℕ) (k : ℕ) : Primrec (approx f k) := by
  induction k with
  | zero =>
    exact Primrec.const _
  | succ k ih =>
    apply Primrec.ite _ (Primrec.const _) ih
    exact Primrec.eq.comp Primrec.id (Primrec.const _)

private lemma code_of_primrec (g : ℕ → ℕ) (hg : Primrec g) :
    ∃ c : Nat.Partrec.Code, ∀ n, Nat.Partrec.Code.eval c n = Part.some (g n) := by
  have h : Nat.Partrec (fun n => Part.some (g n)) := Nat.Partrec.of_primrec (Primrec.nat_iff.mp hg)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp h
  exact ⟨c, congrFun hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_278259.main := by
  intro U hU f
  classical
  have hex (i : ℕ) := code_of_primrec (approx f i) (approx_primrec f i)
  choose e he using hex
  refine ⟨e, fun n => ?_⟩
  apply U.mem_of_superset (hU (Set.Ici n) ?_) ?_
  · simp
  · intro i hi
    change Nat.Partrec.Code.eval (e i) n = _
    rw [he]
    congr 1
    change n ≤ i at hi
    induction i with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      rfl
    | succ i ih =>
      by_cases hn : n = i + 1
      · simp [approx, hn]
      · simp [approx, hn, ih (by omega)]
