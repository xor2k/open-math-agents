import OMAStatements.S_mo_21355

open Polynomial

namespace OMA.S_mo_21355_proof

private lemma lineRing_mem_iff (p : Polynomial (Polynomial ℤ)) :
    p ∈ OMA.S_mo_21355.lineRing ↔ ∃ n : ℤ, C n = p.coeff 0 := by
  rfl

private lemma unbounded_of_natDegree_pos {r : Polynomial ℝ} (hr : 0 < r.natDegree) :
    ∀ M : ℝ, ∃ x : ℝ, M < |r.eval x| := by
  intro M
  have ht : Filter.Tendsto (fun x : ℝ => |r.eval x|) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_abv_atTop (abs : ℝ → ℝ) r
      (Polynomial.natDegree_pos_iff_degree_pos.mp hr)
      (Filter.tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr
        ⟨b, fun x (hx : b ≤ x) => hx.trans (le_abs_self x)⟩) :
        Filter.Tendsto (fun x : ℝ => |x|) Filter.atTop Filter.atTop)
  rw [Filter.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (M + 1))
  exact ⟨N, lt_of_lt_of_le (by linarith) (hN N le_rfl)⟩

private lemma part1 :
    ∀ p : Polynomial (Polynomial ℤ), p ∈ OMA.S_mo_21355.lineRing ↔
      ∃ M : ℝ, ∀ x : ℝ, |((p.coeff 0).map (Int.castRingHom ℝ)).eval x| ≤ M := by
  intro p
  rw [lineRing_mem_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨|(n : ℝ)|, fun x => ?_⟩
    rw [← hn]
    simp
  · rintro ⟨M, hM⟩
    by_cases hdeg : (p.coeff 0).natDegree = 0
    · refine ⟨(p.coeff 0).coeff 0, ?_⟩
      exact (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm
    · exfalso
      have hpos : 0 < ((p.coeff 0).map (Int.castRingHom ℝ)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
        exact Nat.pos_of_ne_zero hdeg
      obtain ⟨x, hx⟩ := unbounded_of_natDegree_pos hpos M
      exact not_le_of_gt hx (hM x)

private lemma part2 :
    ¬ ∃ t : Finset (Polynomial (Polynomial ℤ)),
      Subring.closure (t : Set (Polynomial (Polynomial ℤ))) = OMA.S_mo_21355.lineRing := by
  rintro ⟨t, ht⟩
  let D : ℕ := t.sup (fun q => (q.coeff 1).natDegree)
  let P : Subring (Polynomial (Polynomial ℤ)) :=
    { carrier := {p | p ∈ OMA.S_mo_21355.lineRing ∧ (p.coeff 1).natDegree ≤ D}
      mul_mem' := by
        intro p q hp hq
        refine ⟨OMA.S_mo_21355.lineRing.mul_mem hp.1 hq.1, ?_⟩
        have hcoeff : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp [add_comm]
        rw [hcoeff]
        obtain ⟨a, ha⟩ := (lineRing_mem_iff p).mp hp.1
        obtain ⟨b, hb⟩ := (lineRing_mem_iff q).mp hq.1
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · calc (p.coeff 0 * q.coeff 1).natDegree
            _ ≤ (p.coeff 0).natDegree + (q.coeff 1).natDegree := Polynomial.natDegree_mul_le
            _ = 0 + (q.coeff 1).natDegree := by rw [← ha, Polynomial.natDegree_C]
            _ ≤ D := by simpa using hq.2
        · calc (p.coeff 1 * q.coeff 0).natDegree
            _ ≤ (p.coeff 1).natDegree + (q.coeff 0).natDegree := Polynomial.natDegree_mul_le
            _ = (p.coeff 1).natDegree + 0 := by rw [← hb, Polynomial.natDegree_C]
            _ ≤ D := by simpa using hp.2
      one_mem' := ⟨OMA.S_mo_21355.lineRing.one_mem, by simp [Polynomial.coeff_one]⟩
      add_mem' := by
        intro p q hp hq
        refine ⟨OMA.S_mo_21355.lineRing.add_mem hp.1 hq.1, ?_⟩
        rw [Polynomial.coeff_add]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le hp.2 hq.2)
      zero_mem' := ⟨OMA.S_mo_21355.lineRing.zero_mem, by simp⟩
      neg_mem' := by
        intro p hp
        refine ⟨OMA.S_mo_21355.lineRing.neg_mem hp.1, ?_⟩
        rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
        exact hp.2 }
  have hsub : OMA.S_mo_21355.lineRing ≤ P := by
    rw [← ht, Subring.closure_le]
    intro q hq
    refine ⟨?_, Finset.le_sup (f := fun q : Polynomial (Polynomial ℤ) => (q.coeff 1).natDegree) hq⟩
    rw [← ht]
    exact Subring.subset_closure hq
  let p : Polynomial (Polynomial ℤ) := X * C (X ^ (D + 1))
  have hp_mem : p ∈ OMA.S_mo_21355.lineRing := by
    rw [lineRing_mem_iff]
    refine ⟨0, ?_⟩
    simp [p]
  have hp_deg : (p.coeff 1).natDegree = D + 1 := by
    dsimp [p]
    rw [mul_comm, Polynomial.coeff_C_mul_X]
    simp
  have hp_le : (p.coeff 1).natDegree ≤ D := (hsub hp_mem).2
  omega

end OMA.S_mo_21355_proof

theorem OMA.solution : type_of% @OMA.S_mo_21355.main :=
  ⟨OMA.S_mo_21355_proof.part1, OMA.S_mo_21355_proof.part2⟩
