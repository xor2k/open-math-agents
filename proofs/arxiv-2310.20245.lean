import OMAStatements.S_arxiv_2310_20245

open scoped BigOperators
open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  classical
  constructor
  · rintro ⟨d, star, htotal, hallowed⟩
    choose F hproper _hbound hmatch using hallowed
    refine ⟨d, F, hproper, fun v => ?_⟩
    simpa only [hmatch] using htotal v
  · rintro ⟨d, F, hproper, htotal⟩
    have hbound (k : K) (v : V) : degree (incident k) (F k) v ≤ b v := by
      calc
        degree (incident k) (F k) v ≤ ∑ j : K, degree (incident j) (F j) v :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (degree (incident j) (F j) v))
            (Finset.mem_univ k)
        _ ≤ b v := by
          rw [← htotal v]
          exact Nat.le_add_left _ _
    let star (k : K) (v : {v : V // inside k v = true}) : Finset (Fin t) :=
      Finset.univ.filter fun i => i.val < degree (incident k) (F k) v.val
    have hstar (k : K) (v : V) :
        starDegree (inside k) (star k) v = degree (incident k) (F k) v := by
      by_cases hv : inside k v = true
      · rw [starDegree, dif_pos hv]
        change (Finset.univ.filter fun i : Fin t =>
          i.val < degree (incident k) (F k) v).card = degree (incident k) (F k) v
        rw [Fin.card_filter_val_lt, min_eq_right ((hbound k v).trans (bounded v))]
      · have hnotIncident (e : E k) : incident k e v = false := by
          cases he : incident k e v with
          | false => rfl
          | true => exact (hv (supported k e v he)).elim
        simp [starDegree, hv, degree, hnotIncident]
    refine ⟨d, star, fun v => ?_, fun k => ?_⟩
    · simpa only [hstar] using htotal v
    · exact ⟨F k, hproper k, hbound k, fun v => (hstar k v).symm⟩
