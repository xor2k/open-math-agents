import OMAReductions.R_oeis_a393024_R1
import Mathlib

open OMA.S_oeis_a393024

theorem OMA.solution : OMA.R_oeis_a393024_R1.H2 := by
  intro r b hb hr ⟨u, l, hbnd, horder, hsum⟩
  -- Each prefix summand is bounded by the residual, so its base is below b.
  have hbase (p : ℕ × ℕ) (hp : p ∈ l) : p.1 < b := by
    by_contra! h
    have hle : p.1 ^ p.2 ≤ (l.map (fun q => q.1 ^ q.2)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    have hpow : b ^ 3 ≤ p.1 ^ p.2 :=
      (Nat.pow_le_pow_left h 3).trans
        (Nat.pow_le_pow_right (by omega) (hbnd p hp).2)
    omega
  let powers := l ++ [(b, 2)]
  have hpowers : powers.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
    refine List.pairwise_append.mpr ⟨horder, by simp, ?_⟩
    intro p hp q hq
    have hq' : q = (b, 2) := List.mem_singleton.mp hq
    subst q
    exact ⟨hbase p hp, (hbnd p hp).2⟩
  have hbounds (p : ℕ × ℕ) (hp : p ∈ powers) : 1 < p.1 ∧ 1 < p.2 := by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h₁, h₂⟩ := hbnd p hp
      omega
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨hb, Nat.lt_succ_self 1⟩
  let t := powers.length
  have ht : 0 < t := by simp [t, powers]
  let s : Fin t → ℕ := fun i => (powers.get i).1
  let x : Fin t → ℕ := fun i => (powers.get i).2
  have hs (i : Fin t) : 1 < s i := (hbounds _ (List.get_mem powers i)).1
  have hx (i : Fin t) : 1 < x i := (hbounds _ (List.get_mem powers i)).2
  have hsMono : StrictMono s := fun i j hij =>
    (List.pairwise_iff_get.mp hpowers i j hij).1
  have hxAnti : StrictAnti x := fun i j hij =>
    (List.pairwise_iff_get.mp hpowers i j hij).2
  have htotal : ∑ i, s i ^ x i = (l.map (fun p => p.1 ^ p.2)).sum + b ^ 2 := by
    rw [← List.sum_ofFn]
    change (List.ofFn fun i : Fin powers.length => (powers.get i).1 ^ (powers.get i).2).sum = _
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map powers (fun p => p.1 ^ p.2)]
    simp [powers]
  by_cases hu : u.val = 0
  · refine ⟨t, ht, s, x, fun i => Nat.zero_lt_of_lt (hs i), hsMono, hxAnti, hx, ?_, ?_⟩
    · intro h
      exact ((hs ⟨0, ht⟩).ne' h).elim
    · omega
  · -- The exponent of a leading 1 is the successor of the next exponent.
    let first := x ⟨0, ht⟩ + 1
    have hfirst (i : Fin t) : x i < first := by
      have hi : (⟨0, ht⟩ : Fin t) ≤ i := Nat.zero_le _
      exact Nat.lt_succ_of_le (hxAnti.antitone hi)
    have hMono : StrictMono (Fin.cons 1 s) := Fin.strictMono_cons.mpr ⟨hs, hsMono⟩
    have hAnti : StrictAnti (Fin.cons first x) :=
      @Fin.strictMono_cons ℕᵒᵈ _ _ x first |>.mpr ⟨hfirst, hxAnti⟩
    refine ⟨t + 1, by omega, Fin.cons 1 s, Fin.cons first x, ?_, hMono, hAnti, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa using (Nat.zero_lt_of_lt (hs j))
    · intro i
      refine Fin.cases (by simpa [first] using Nat.lt_succ_of_lt (hx ⟨0, ht⟩))
        (fun j => by simpa using hx j) i
    · intro _ y _ hy
      have h := hy (by omega)
      change Fin.cons (α := fun _ => ℕ) first x (⟨0, ht⟩ : Fin t).succ < y at h
      rw [Fin.cons_succ] at h
      exact Nat.succ_le_of_lt h
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_pow, htotal]
      have := u.isLt
      omega
