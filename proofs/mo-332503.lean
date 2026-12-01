import OMAStatements.S_mo_332503

namespace OMA.S_mo_332503

open Finset

section Evaluation

variable {E : Type*} [DecidableEq E]

private def termValue (G : Finset E) (a : Finset E × ℚ) : ℚ :=
  if a.1 ⊆ G then a.2 else 0

private def eval (G : Finset E) (p : Poly E) : ℚ :=
  (p.map (termValue G)).sum

@[simp] private theorem eval_scalar (G : Finset E) (q : ℚ) :
    eval G (Poly.scalar q) = q := by
  simp [eval, termValue, Poly.scalar]

@[simp] private theorem eval_mono (G K : Finset E) :
    eval G (Poly.mono K) = if K ⊆ G then 1 else 0 := by
  simp [eval, termValue, Poly.mono]

@[simp] private theorem eval_add (G : Finset E) (p q : Poly E) :
    eval G (Poly.add p q) = eval G p + eval G q := by
  simp [eval, Poly.add]

private theorem eval_scale (G : Finset E) (c : ℚ) (p : Poly E) :
    eval G (Poly.scale c p) = c * eval G p := by
  induction p with
  | nil => simp [Poly.scale, eval]
  | cons a p ih =>
    change termValue G (a.1, c * a.2) + eval G (Poly.scale c p) =
      c * (termValue G a + eval G p)
    rw [ih, mul_add]
    by_cases h : a.1 ⊆ G <;> simp [termValue, h]

private theorem termValue_mul (G : Finset E) (a b : Finset E × ℚ) :
    termValue G (a.1 ∪ b.1, a.2 * b.2) = termValue G a * termValue G b := by
  by_cases ha : a.1 ⊆ G <;> by_cases hb : b.1 ⊆ G <;>
    simp [termValue, union_subset_iff, ha, hb]

@[simp] private theorem eval_mul (G : Finset E) (p q : Poly E) :
    eval G (Poly.mul p q) = eval G p * eval G q := by
  have evalRow (a : Finset E × ℚ) (l : Poly E) :
      eval G (l.map fun b => (a.1 ∪ b.1, a.2 * b.2)) =
        termValue G a * eval G l := by
    induction l with
    | nil => simp [eval]
    | cons b l ih =>
      change termValue G (a.1 ∪ b.1, a.2 * b.2) +
        eval G (l.map fun b => (a.1 ∪ b.1, a.2 * b.2)) =
        termValue G a * (termValue G b + eval G l)
      rw [ih, termValue_mul, mul_add]
  induction p with
  | nil => simp [Poly.mul, eval]
  | cons a p ih =>
    change eval G (Poly.add (q.map fun b => (a.1 ∪ b.1, a.2 * b.2)) (Poly.mul p q)) =
      (termValue G a + eval G p) * eval G q
    rw [eval_add, evalRow, ih, add_mul]

@[simp] private theorem eval_oneMinus (G : Finset E) (p : Poly E) :
    eval G (Poly.oneMinus p) = 1 - eval G p := by
  simp [Poly.oneMinus, eval_scale, sub_eq_add_neg]

private theorem eval_sum {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (Poly.sum s f) = ∑ i ∈ s, eval G (f i) := by
  rw [← Finset.sum_map_toList, Poly.sum]
  induction s.toList with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem eval_prod {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (Poly.prod s f) = ∏ i ∈ s, eval G (f i) := by
  rw [← Finset.prod_map_toList, Poly.prod]
  induction s.toList with
  | nil => simp
  | cons i l ih => simp [ih]

/-- The update at step `k` sets the value to `1 / k`, which is fixed by all later updates. -/
private theorem eval_invCount (G : Finset E) (p : Poly E) {k j : ℕ}
    (hp : eval G p = k) (hk : 0 < k) (hj : k ≤ j) :
    eval G (Poly.invCount p j) = 1 / (k : ℚ) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Poly.invCount, eval_add, eval_scale, eval_oneMinus, eval_mul, hp]
    by_cases h : k ≤ j
    · rw [ih h, mul_one_div_cancel hk', sub_self, mul_zero, add_zero]
    · have hkj : k = j.succ := by omega
      rw [← Nat.cast_succ, ← hkj]
      field_simp
      ring

variable [Fintype E]

private theorem card_supersets (K : Finset E) :
    ((univ : Finset (Finset E)).filter (K ⊆ ·)).card =
      2 ^ (Fintype.card E - K.card) := by
  rw [← Finset.card_compl, ← Finset.card_powerset]
  refine Finset.card_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) ?_ ?_ ?_ ?_
  · intro G hG
    exact mem_powerset.mpr (compl_subset_compl.mpr (mem_filter.mp hG).2)
  · intro G hG
    have h := compl_subset_compl.mpr (mem_powerset.mp hG)
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [compl_compl] using h⟩
  · intro G _
    exact compl_compl G
  · intro G _
    exact compl_compl G

private theorem average_term (a : Finset E × ℚ) :
    (∑ G : Finset E, termValue G a) / (2 : ℚ) ^ Fintype.card E = a.2 / 2 ^ a.1.card := by
  unfold termValue
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_supersets,
    Nat.cast_pow, Nat.cast_ofNat]
  have hcard : a.1.card ≤ Fintype.card E := Finset.card_le_univ a.1
  have hpow : (2 : ℚ) ^ Fintype.card E =
      2 ^ (Fintype.card E - a.1.card) * 2 ^ a.1.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow]
  field_simp

/-- A monomial supported on `K` is present in exactly the fraction `2⁻¹ ^ K.card` of graphs. -/
private theorem average_eq (p : Poly E) :
    Poly.average p = (∑ G : Finset E, eval G p) / (2 : ℚ) ^ Fintype.card E := by
  induction p with
  | nil => simp [Poly.average, eval]
  | cons a p ih =>
    change a.2 / 2 ^ a.1.card + Poly.average p =
      (∑ G : Finset E, (termValue G a + eval G p)) / (2 : ℚ) ^ Fintype.card E
    rw [sum_add_distrib, add_div, ← ih, average_term]

end Evaluation

section Laws

variable {E : Type*} [DecidableEq E]

private theorem count_without_edge (M : Finset (Finset E)) {G : Finset E} {e : E}
    (he : e ∉ G) : count (M.filter (e ∉ ·)) G = count M G := by
  unfold count
  congr 1
  ext K
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hK => he (h.2 hK)⟩, h.2⟩⟩

private theorem count_with_edge_eq_zero (M : Finset (Finset E)) {H : Finset E} {e : E}
    (he : e ∉ H) : count (M.filter (e ∈ ·)) H = 0 := by
  rw [count, card_eq_zero, eq_empty_iff_forall_notMem]
  intro K hK
  simp only [mem_filter] at hK
  exact he (hK.2 hK.1.2)

private theorem count_insert_without_edge (M : Finset (Finset E)) (G : Finset E) (e : E) :
    count (M.filter (e ∉ ·)) (insert e G) = count (M.filter (e ∉ ·)) G := by
  unfold count
  congr 1
  ext K
  simp only [mem_filter]
  exact and_congr_right (fun h => subset_insert_iff_of_notMem h.2)

private theorem count_insert_sub (M : Finset (Finset E)) {G : Finset E} {e : E}
    (he : e ∉ G) :
    count M (insert e G) - count M G = count (M.filter (e ∈ ·)) (insert e G) := by
  have split :
      count (M.filter (e ∈ ·)) (insert e G) + count (M.filter (e ∉ ·)) (insert e G) =
        count M (insert e G) := by
    unfold count
    rw [filter_comm (e ∈ ·), filter_comm (e ∉ ·)]
    exact card_filter_add_card_filter_not (e ∈ ·)
  rw [count_insert_without_edge, count_without_edge M he] at split
  omega

variable [Fintype E]

private theorem mem_legal_iff (bad : Finset (Finset E)) (G : Finset E) (e : E) :
    e ∈ legal bad G ↔ e ∉ G ∧ avoids bad (insert e G) := by
  simp [legal]

private theorem subset_forced (K G forced : Finset E) :
    K \ forced ⊆ G ↔ K ⊆ G ∪ forced := by
  exact sdiff_le_iff'

open scoped Classical in
private theorem eval_avoidPoly (bad : Finset (Finset E)) (G forced : Finset E) :
    eval G (avoidPoly bad forced) = if avoids bad (G ∪ forced) then 1 else 0 := by
  classical
  simp only [avoidPoly, eval_prod, eval_oneMinus, eval_mono, subset_forced]
  by_cases h : avoids bad (G ∪ forced)
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro K hK
    simp [h K hK]
  · rw [if_neg h]
    simp only [avoids, not_forall, not_not] at h
    obtain ⟨K, hK, hsub⟩ := h
    exact Finset.prod_eq_zero hK (by simp [hsub])

private theorem eval_addable (bad : Finset (Finset E)) (G : Finset E) (e : E) :
    eval G (addable bad e) = if e ∈ legal bad G then 1 else 0 := by
  classical
  simp only [addable, eval_mul, eval_oneMinus, eval_mono, eval_avoidPoly, union_singleton,
    singleton_subset_iff, mem_legal_iff]
  by_cases h : e ∈ G <;> simp [h]

private theorem eval_matchPoly (M : Finset (Finset E)) (G forced : Finset E) (u : ℚ) :
    eval G (matchPoly M forced u) = u ^ count M (G ∪ forced) := by
  simp only [matchPoly, eval_prod, eval_add, eval_scalar, eval_scale, eval_mono, subset_forced]
  rw [count, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun K _ => ?_
  by_cases h : K ⊆ G ∪ forced <;> simp [h]

private theorem eval_legal_count (bad : Finset (Finset E)) (G : Finset E) :
    eval G (Poly.sum univ (addable bad)) = ((legal bad G).card : ℚ) := by
  simp only [eval_sum, eval_addable, Finset.sum_boole, Finset.filter_univ_mem]

private theorem initial_eq (bad M : Finset (Finset E)) (u : ℚ) :
    initial bad M u = initialLaw bad M u / (2 : ℚ) ^ Fintype.card E := by
  classical
  rw [initial, average_eq, initialLaw]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [eval_mul, eval_avoidPoly, eval_matchPoly, union_empty]
  split <;> simp

private theorem joint_eq (bad M : Finset (Finset E)) (sequential : Bool) (u v : ℚ) :
    joint bad M sequential u v = pairLaw bad M sequential u v / (2 : ℚ) ^ Fintype.card E := by
  classical
  rw [joint, average_eq, pairLaw]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [eval_mul, eval_sum, eval_addable, eval_matchPoly, union_empty, union_singleton,
    ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hnew := (mem_legal_iff bad G e).mp he
  rw [count_without_edge M hnew.1, count_insert_sub M hnew.1]
  cases sequential
  · simp
  · simp only [↓reduceIte]
    rw [eval_invCount G _ (eval_legal_count bad G) (card_pos.mpr ⟨e, he⟩) (card_le_univ _)]

end Laws

section MarkedEdges

variable {E : Type*} [DecidableEq E] [Fintype E]

open scoped Classical in
private theorem sum_insert_legal (bad : Finset (Finset E)) (e : E) (f : Finset E → ℕ) :
    (∑ G : Finset E, if e ∈ legal bad G then f (insert e G) else 0) =
      ∑ H : Finset E, if e ∈ H ∧ avoids bad H then f H else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (insert e) (·.erase e) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    have h := (mem_legal_iff bad G e).mp (mem_filter.mp hG).2
    simp [h.2]
  · intro H hH
    have h := (mem_filter.mp hH).2
    simp [mem_legal_iff, insert_erase h.1, h.2]
  · intro G hG
    exact erase_insert ((mem_legal_iff bad G e).mp (mem_filter.mp hG).2).1
  · intro H hH
    exact insert_erase (mem_filter.mp hH).2.1
  · intro G _
    rfl

private theorem sum_count_marked (M : Finset (Finset E)) (H : Finset E) (d : ℕ)
    (hM : ∀ K ∈ M, K.card = d) :
    (∑ e : E, count (M.filter (e ∈ ·)) H) = d * count M H := by
  calc
    _ = ∑ e : E, ∑ K ∈ M.filter (· ⊆ H), if e ∈ K then 1 else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [count, filter_comm, card_filter]
    _ = ∑ K ∈ M.filter (· ⊆ H), K.card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      exact (Finset.card_eq_sum_ite (subset_univ K)).symm
    _ = _ := by
      rw [Finset.sum_const_nat (fun K hK => hM K (mem_filter.mp hK).1), count, Nat.mul_comm]

/-- A new matching with its added edge corresponds to a matching with a marked edge
in the final graph. -/
private theorem matching_count_identity (bad M : Finset (Finset E)) (d : ℕ)
    (hM : ∀ K ∈ M, K.card = d) :
    (∑ G : Finset E, ∑ e ∈ legal bad G, (count M (insert e G) - count M G)) =
      d * ∑ H : Finset E, if (bad.filter (· ⊆ H)).Nonempty then 0 else count M H := by
  classical
  calc
    _ = ∑ G : Finset E, ∑ e : E,
        if e ∈ legal bad G then count (M.filter (e ∈ ·)) (insert e G) else 0 := by
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
      refine Finset.sum_congr rfl fun e he => ?_
      exact count_insert_sub M ((mem_legal_iff bad G e).mp he).1
    _ = ∑ e : E, ∑ H : Finset E, if avoids bad H then count (M.filter (e ∈ ·)) H else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [sum_insert_legal]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases he : e ∈ H
      · simp [he]
      · simp [he, count_with_edge_eq_zero M he]
    _ = ∑ H : Finset E, if avoids bad H then d * count M H else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases h : avoids bad H <;> simp [h, sum_count_marked M H d hM]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ => ?_
      have h : (bad.filter (· ⊆ H)).Nonempty ↔ ¬ avoids bad H := by
        simp [Finset.Nonempty, avoids]
      by_cases hH : avoids bad H <;> simp [h, hH]

end MarkedEdges

private theorem matching_card (n : ℕ) (K : Finset (Edges n)) (hK : K ∈ matchings n) :
    K.card = n := by
  rw [matchings] at hK
  obtain ⟨π, _, rfl⟩ := mem_image.mp hK
  rw [card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst h

end OMA.S_mo_332503

open OMA.S_mo_332503 in
theorem OMA.solution : type_of% @OMA.S_mo_332503.main := by
  intro n u v sequential
  dsimp only
  have hd : (2 : ℚ) ^ Fintype.card (Edges n) ≠ 0 := by positivity
  refine ⟨?_, ?_, matching_count_identity _ _ _ (matching_card n)⟩
  · rw [initial_eq, initial_eq, div_div_div_cancel_right₀ hd]
  · rw [joint_eq, joint_eq, div_div_div_cancel_right₀ hd]
