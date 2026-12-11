import OMAStatements.S_mo_249626
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

namespace OMA.S_mo_249626_Proof

open OMA.S_mo_249626

private lemma quad_cons (p : ℕ × ℕ) (cs : List (ℕ × ℕ)) :
    sumQuad (p :: cs) = p.1 * p.2 ^ 2 + sumQuad cs := by
  simp [sumQuad]

private lemma quad_le_linear (n : ℕ) (cs : List (ℕ × ℕ))
    (h : ∀ p ∈ cs, p.2 ≤ n) : sumQuad cs ≤ n * sumLinear cs := by
  induction cs with
  | nil => simp [sumQuad, sumLinear]
  | cons p cs ih =>
    rw [quad_cons]
    have hp := Nat.mul_le_mul_left (p.1 * p.2) (h p (by simp))
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [sumLinear, List.map_cons, List.sum_cons] at ht ⊢
    nlinarith only [hp, ht]

private lemma center_quad_le {p : ℕ × ℕ} {cs : List (ℕ × ℕ)} (hp : p ∈ cs) :
    p.1 * p.2 ^ 2 ≤ sumQuad cs := by
  induction cs with
  | nil => simp at hp
  | cons q cs ih =>
    rw [quad_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.le_add_right _ _
    · exact (ih hm).trans (Nat.le_add_left _ _)

private lemma center_degree {d n : ℕ} {cs : List (ℕ × ℕ)}
    (hv : validCenters cs) (hq : sumQuad cs ≤ d * n ^ 2)
    {p : ℕ × ℕ} (hp : p ∈ cs) (hnp : n < p.2) : p.1 < d := by
  by_contra h
  have hs : n ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hnp (by decide)
  have hc := Nat.mul_lt_mul_of_pos_left hs (hv p hp)
  have hd := Nat.mul_le_mul_right (n ^ 2) (Nat.le_of_not_gt h)
  exact (not_lt_of_ge ((center_quad_le hp).trans hq)) (hd.trans_lt hc)

private lemma maximal {d n a b : ℕ} {cs : List (ℕ × ℕ)}
    (hn : 1 ≤ n) (hv : validCenters cs) (hab : a < b)
    (hq : sumQuad cs + a = d * n ^ 2) (hl : sumLinear cs + b = d * n) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  have hx : ∃ p ∈ cs, n < p.2 := by
    by_contra h
    have hu := quad_le_linear n cs (fun p hp => Nat.le_of_not_gt (fun hm => h ⟨p, hp, hm⟩))
    have hb : b ≤ n * b := by simpa using Nat.mul_le_mul_right b hn
    have hl' := congrArg (fun x : ℕ => n * x) hl
    nlinarith only [hu, hb, hab, hl', hq]
  obtain ⟨p, hp, hm⟩ := hx
  exact ⟨p, hp, hm, center_degree hv (by omega) hp hm⟩

private lemma maximal_p2 (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d :=
  maximal h.1 h.2.1 (by decide : 1 < 3) h.2.2.1 h.2.2.2

private lemma maximal_conic (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesConic d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d :=
  maximal h.1 h.2.1 (by decide : 0 < 2) (by simpa using h.2.2.1) h.2.2.2

private lemma p2_degree {d n : ℕ} {cs : List (ℕ × ℕ)} (h : satisfiesP2 d n cs)
    {p : ℕ × ℕ} (hp : p ∈ cs) (hm : n < p.2) : p.1 < d :=
  center_degree h.2.1 (Nat.le.intro h.2.2.1) hp hm

private lemma count_quad_le (n : ℕ) (cs : List (ℕ × ℕ)) (hv : validCenters cs) :
    (cs.filter (fun p => decide (n < p.2))).length * n ^ 2 ≤ sumQuad cs := by
  induction cs with
  | nil => simp [sumQuad]
  | cons p cs ih =>
    have ht := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    rw [quad_cons]
    by_cases hm : n < p.2
    · simp only [List.filter_cons, hm, decide_true, if_true, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hp := Nat.mul_le_mul (hv p (by simp)) (Nat.pow_le_pow_left (Nat.le_of_lt hm) 2)
      simp only [Nat.one_mul] at hp
      omega
    · simp only [List.filter_cons, hm, decide_false, if_false, Bool.false_eq_true]
      omega

private lemma replace_valid {e ν μ : ℕ} {cs : List (ℕ × ℕ)}
    (hv : validCenters cs) (he : 1 ≤ e) : validCenters (replaceFirst e ν μ cs) := by
  induction cs with
  | nil => simp [replaceFirst, validCenters]
  | cons p cs ih =>
    have ht : validCenters cs := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    intro q hq
    simp only [replaceFirst] at hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact ht q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hv q (by simp)
      · exact ih ht q hq

private lemma replace_sum (f : ℕ × ℕ → ℕ) {e ν μ : ℕ} {cs : List (ℕ × ℕ)}
    (hp : (e, ν) ∈ cs) :
    ((replaceFirst e ν μ cs).map f).sum + f (e, ν) = (cs.map f).sum + f (e, μ) := by
  induction cs with
  | nil => simp at hp
  | cons p cs ih =>
    by_cases he : p = (e, ν)
    · subst p
      simp only [replaceFirst, if_true, List.map_cons, List.sum_cons]
      omega
    · have ht : (e, ν) ∈ cs := (List.mem_cons.mp hp).resolve_left (Ne.symm he)
      simp only [replaceFirst, if_neg he, List.map_cons, List.sum_cons]
      have := ih ht
      omega

private lemma replace_p2 {d n m e ν μ : ℕ} {cs : List (ℕ × ℕ)}
    (h : satisfiesP2 d n cs) (hp : (e, ν) ∈ cs) (hm : 1 ≤ m)
    (hq : d * m ^ 2 + e * ν ^ 2 = d * n ^ 2 + e * μ ^ 2)
    (hl : d * m + e * ν = d * n + e * μ) :
    satisfiesP2 d m (replaceFirst e ν μ cs) := by
  refine ⟨hm, replace_valid h.2.1 (h.2.1 _ hp), ?_, ?_⟩
  · have hr := replace_sum (fun p => p.1 * p.2 ^ 2) (μ := μ) hp
    change sumQuad (replaceFirst e ν μ cs) + e * ν ^ 2 = sumQuad cs + e * μ ^ 2 at hr
    have ho := h.2.2.1
    omega
  · have hr := replace_sum (fun p => p.1 * p.2) (μ := μ) hp
    change sumLinear (replaceFirst e ν μ cs) + e * ν = sumLinear cs + e * μ at hr
    have ho := h.2.2.2
    omega

private lemma descent {d : ℕ} {mobile : ℕ → List (ℕ × ℕ) → Prop}
    (step : ∀ n cs, mobile n cs → satisfiesP2 d n cs →
      ∃ m < n, ∃ ds, mobile m ds ∧ satisfiesP2 d m ds)
    (n : ℕ) (cs : List (ℕ × ℕ)) (hm : mobile n cs) (hs : satisfiesP2 d n cs) : False := by
  induction n using Nat.strong_induction_on generalizing cs with
  | h n ih =>
    obtain ⟨m, hmn, ds, hdm, hds⟩ := step n cs hm hs
    exact ih m hmn ds hdm hds

private lemma foldl_sum {α : Type*} (cs : List α) (f : α → ℤ) (a : ℤ) :
    cs.foldl (fun x i => x + f i) a = a + (cs.map f).sum := by
  induction cs generalizing a with
  | nil => simp
  | cons p cs ih => simp [ih, add_assoc]

private lemma pair_sum {r : ℕ} (v w : ℤ × (Fin r → ℤ)) :
    dpPair v w = v.1 * w.1 - ∑ i, v.2 i * w.2 i := by
  simp only [dpPair, foldl_sum, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

private lemma pair_exceptional {r : ℕ} (v : ℤ × (Fin r → ℤ)) (k : Fin r) :
    dpPair v (dpExceptional k) = -v.2 k := by
  have h (i : Fin r) : v.2 i * (dpExceptional k).2 i = if i = k then v.2 i else 0 := by
    by_cases hi : i = k <;> simp [dpExceptional, hi]
  rw [pair_sum]
  simp_rw [h]
  simp [dpExceptional]

private lemma blowUp_pair (v w : ℤ × (Fin 6 → ℤ)) :
    dpPair (dpBlowUp67 v) (dpBlowUp67 w) = dpPair v w := by
  rw [pair_sum, pair_sum, Fin.sum_univ_castSucc]
  simp [dpBlowUp67]

end OMA.S_mo_249626_Proof

open OMA.S_mo_249626 OMA.S_mo_249626_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  refine ⟨⟨maximal_p2, maximal_conic⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n cs h
    obtain ⟨p, hp, _, hd⟩ := maximal_p2 1 n cs h
    exact (not_lt_of_ge (h.2.1 p hp)) hd
  · intro n cs h
    obtain ⟨p, hp, _, hd⟩ := maximal_conic 1 n cs h
    exact (not_lt_of_ge (h.2.1 p hp)) hd
  · intro n cs h p hp hm
    have hd := p2_degree h hp hm
    have hv := h.2.1 p hp
    omega
  · intro n cs h
    obtain ⟨p, hp, hm, _⟩ := maximal_p2 2 n cs h
    have hpos : 0 < (cs.filter (fun q => decide (n < q.2))).length :=
      List.length_pos_iff_exists_mem.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hm⟩⟩
    have hcount := count_quad_le n cs h.2.1
    have hq := h.2.2.1
    by_contra he
    have htwo : 2 ≤ (cs.filter (fun q => decide (n < q.2))).length := by omega
    have hbad := Nat.mul_le_mul_right (n ^ 2) htwo
    omega
  · intro n ν
    refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> simp only [bertini2] <;> ring
  · intro mobile hstep
    apply descent
    intro n cs hm hs
    obtain ⟨⟨e, ν⟩, hp, hν, hd⟩ := maximal_p2 2 n cs hs
    have he := hs.2.1 (e, ν) hp
    change e < 2 at hd
    change 1 ≤ e at he
    have : e = 1 := by omega
    subst e
    obtain ⟨h43, hm'⟩ := hstep n cs hm hs ν hp hν
    have hn := hs.1
    change n < ν at hν
    have h32 : 2 * ν < 3 * n := by omega
    refine ⟨3 * n - 2 * ν, by omega, _, hm', replace_p2 hs hp (by omega) ?_ ?_⟩
    all_goals zify [h32.le, h43] <;> ring
  · intro n cs h p hp hm
    have hd := p2_degree h hp hm
    have hv := h.2.1 p hp
    omega
  · intro n ν
    refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> simp only [geiser3] <;> ring
  · intro n ν
    refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> simp only [bertini3] <;> ring
  · intro mobile hstep
    apply descent
    intro n cs hm hs
    obtain ⟨⟨e, ν⟩, hp, hν, hd⟩ := maximal_p2 3 n cs hs
    have he := hs.2.1 (e, ν) hp
    change 1 ≤ e at he
    change e < 3 at hd
    change n < ν at hν
    have hn := hs.1
    have he' : e = 1 ∨ e = 2 := by omega
    rcases he' with rfl | rfl
    · obtain ⟨h32, hm'⟩ := (hstep n cs hm hs).1 ν hp hν
      have h21 : ν < 2 * n := by omega
      refine ⟨2 * n - ν, by omega, _, hm', replace_p2 hs hp (by omega) ?_ ?_⟩
      all_goals zify [h21.le, h32] <;> ring
    · obtain ⟨h65, hm'⟩ := (hstep n cs hm hs).2 ν hp hν
      have h54 : 4 * ν < 5 * n := by omega
      refine ⟨5 * n - 4 * ν, by omega, _, hm', replace_p2 hs hp (by omega) ?_ ?_⟩
      all_goals zify [h54.le, h65] <;> ring
  · refine ⟨?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · refine ⟨by decide, ?_, by decide, by decide⟩
      intro p hp
      simp at hp
      subst p
      decide
    · refine ⟨by decide, ?_, by decide, by decide⟩
      intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> decide
    · intro r k
      exact ⟨by rw [pair_exceptional] <;> simp [dpExceptional],
        by rw [pair_exceptional] <;> rfl⟩
    · intro v w
      exact ⟨blowUp_pair v w, by rw [pair_exceptional] <;> rfl⟩
    · apply Prod.ext
      · rfl
      · funext i
        by_cases hi : i.val < 6
        · have he : i ≠ (⟨6, by decide⟩ : Fin 7) := by
            intro he
            subst i
            exact (by decide : ¬ 6 < 6) hi
          simp only [dpBlowUp67, dpCanonical, dpExceptional, dif_pos hi, if_neg he, sub_zero]
        · have hb := i.isLt
          have he : i = (⟨6, by decide⟩ : Fin 7) := Fin.ext (show i.val = 6 by omega)
          subst i
          rfl
