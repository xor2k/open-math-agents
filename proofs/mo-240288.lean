import OMAStatements.S_mo_240288

open GenContFract

namespace OMA

/-- The continuants have integer coordinates.
adapted from `integerContinuants` in proofs/mo-455686.lean. -/
private theorem integerContinuants (ξ : ℝ) (m : ℕ) :
    ∃ w : GenContFract.Pair ℤ,
      (GenContFract.of ξ).contsAux m = w.map (fun z : ℤ => (z : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊ξ⌋, 1⟩, by simp [contsAux, Pair.map]⟩
    · obtain ⟨w, hw⟩ := ih (m + 1) (by omega)
      cases hgp : (GenContFract.of ξ).s.get? m with
      | none =>
        exact ⟨w, (contsAux_stable_of_terminated (m + 1).le_succ hgp).trans hw⟩
      | some gp =>
        obtain ⟨v, hv⟩ := ih m (by omega)
        obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hgp
        refine ⟨⟨z * w.a + v.a, z * w.b + v.b⟩, ?_⟩
        rw [contsAux_recurrence hgp hv hw, ha, hz]
        cases v
        cases w
        simp [Pair.map]

private theorem integerConvergent (ξ : ℝ) (m : ℕ) :
    ∃ j k : ℤ, (GenContFract.of ξ).nums m = (j : ℝ) ∧
      (GenContFract.of ξ).dens m = (k : ℝ) := by
  obtain ⟨⟨j, k⟩, h⟩ := integerContinuants ξ (m + 1)
  refine ⟨j, k, ?_, ?_⟩
  · rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h]
    rfl
  · rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h]
    rfl

/-- Take the first convergent at which the expansion terminates or the next denominator
exceeds the bound. The Fibonacci lower bound ensures such a convergent exists. -/
private theorem boundedConvergent (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ m, 0 < (GenContFract.of ξ).dens m ∧ (GenContFract.of ξ).dens m ≤ (n : ℝ) ∧
      ((GenContFract.of ξ).TerminatedAt m ∨ (n : ℝ) < (GenContFract.of ξ).dens (m + 1)) := by
  classical
  let g := GenContFract.of ξ
  have hex : ∃ m, g.TerminatedAt m ∨ (n : ℝ) < g.dens (m + 1) := by
    refine ⟨n + 3, ?_⟩
    by_cases h : g.TerminatedAt (n + 3)
    · exact Or.inl h
    · right
      have hf : (n + 5 : ℕ) ≤ Nat.fib (n + 5) := Nat.le_fib_self (by omega)
      have hnd : (n : ℝ) < (Nat.fib (n + 5) : ℝ) :=
        Nat.cast_lt.mpr (lt_of_lt_of_le (by omega) hf)
      apply hnd.trans_le
      exact succ_nth_fib_le_of_nth_den (n := n + 4) (Or.inr h)
  have hbase : g.dens 0 = 1 := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
    simp [contsAux]
  have hmono : Monotone g.dens :=
    monotone_nat_of_le_succ (fun m => of_den_mono (v := ξ) (n := m))
  have hpos : 0 < g.dens (Nat.find hex) :=
    zero_lt_one.trans_le (hbase ▸ hmono (Nat.zero_le _))
  refine ⟨Nat.find hex, hpos, ?_, Nat.find_spec hex⟩
  cases hm : Nat.find hex with
  | zero =>
    rw [hbase]
    exact_mod_cast hn
  | succ m =>
    have hmmin := Nat.find_min hex (show m < Nat.find hex by omega)
    exact le_of_not_gt (fun h => hmmin (Or.inr h))

end OMA

/-- Dirichlet's approximation theorem from the continued fraction error bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_240288.main := by
  intro ξ n hn
  let g := GenContFract.of ξ
  obtain ⟨m, hmpos, hmn, hnext⟩ := boundedConvergent ξ n hn
  obtain ⟨j, k, hj, hk⟩ := integerConvergent ξ m
  rw [hk] at hmpos hmn
  refine ⟨j, k, by exact_mod_cast hmpos, by exact_mod_cast hmn, ?_⟩
  have hconv : g.convs m = (j : ℝ) / (k : ℝ) := by
    rw [conv_eq_num_div_den, hj, hk]
  by_cases hterm : g.TerminatedAt m
  · have he : ξ = (j : ℝ) / (k : ℝ) :=
      (of_correctness_of_terminatedAt hterm).trans hconv
    have hz : (k : ℝ) * ξ - j = 0 := by rw [he]; field_simp; ring
    rw [hz, abs_zero]
    positivity
  · have hlt := hnext.resolve_left hterm
    obtain ⟨_, l, _, hl⟩ := integerConvergent ξ (m + 1)
    have hlower : (n : ℝ) + 1 ≤ (l : ℝ) := by
      rw [hl] at hlt
      have hltInt : (n : ℤ) < l := by exact_mod_cast hlt
      exact_mod_cast (show (n : ℤ) + 1 ≤ l by omega)
    have herr := abs_sub_convs_le hterm
    rw [hconv, hk, hl] at herr
    have he : (k : ℝ) * ξ - j = (k : ℝ) * (ξ - (j : ℝ) / (k : ℝ)) := by
      field_simp
    rw [he, abs_mul, abs_of_pos hmpos]
    calc
      (k : ℝ) * |ξ - (j : ℝ) / (k : ℝ)| ≤ (k : ℝ) * (1 / ((k : ℝ) * (l : ℝ))) :=
        mul_le_mul_of_nonneg_left herr hmpos.le
      _ = 1 / (l : ℝ) := by
        have hlpos : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hlower
        field_simp
      _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hlower
