import OMAStatements.S_mo_459435

namespace OMA.Mo459435

open OMA.S_mo_459435

private def dot {n : ℕ} (a : C n) : C n →+ ℤ where
  toFun b := ∑ z, a z * b z
  map_zero' := by simp
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]

private theorem dot_unit {n : ℕ} (a : C n) (v : V n) :
    dot a (unitChip v) = a v := by
  simp [dot, unitChip, mul_ite]

private theorem dot_flow {n : ℕ} (O : Finset (V n × V n)) (a b : C n) :
    dot a (flow O b) = ∑ e ∈ O, (b e.1 - b e.2) * (a e.2 - a e.1) := by
  rw [flow, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  let k := b e.1 - b e.2
  calc
    dot a (k • (unitChip e.2 - unitChip e.1)) =
        k * dot a (unitChip e.2 - unitChip e.1) := by
      change (∑ z, a z * (k • (unitChip e.2 - unitChip e.1)) z) =
        k * ∑ z, a z * (unitChip e.2 - unitChip e.1) z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      ring
    _ = _ := by rw [map_sub, dot_unit, dot_unit]

private theorem flow_sub {n : ℕ} (O : Finset (V n × V n)) (a b : C n) :
    flow O (a - b) = flow O a - flow O b := by
  rw [flow, flow, flow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← sub_smul]
  congr 1
  simp only [Pi.sub_apply]
  ring

private theorem dot_move {n : ℕ} (O : Finset (V n × V n))
    (L : Finset (Finset (V n))) (v : V n) (r : Finset (V n) → V n) :
    dot (fun _ => 1) (move O L v r) = 0 := by
  rw [move, map_add, dot_flow, map_sum]
  have h (e : Finset (V n)) :
      dot (fun _ => 1) (if v ∈ e then unitChip (r e) - unitChip v else 0) = 0 := by
    split <;> simp [dot_unit]
  simp [h]

private def boundary {n : ℕ} (L : Finset (Finset (V n))) (v : V n) : Prop :=
  ∃ e ∈ L, v ∈ e

private def potentialImage {n : ℕ} (O : Finset (V n × V n))
    (L : Finset (Finset (V n))) (c : C n) : Prop :=
  ∃ a : C n, (∀ v, boundary L v → a v = 0) ∧ c = flow O a

private theorem image_sub {n : ℕ} {O : Finset (V n × V n)}
    {L : Finset (Finset (V n))} {c d : C n}
    (hc : potentialImage O L c) (hd : potentialImage O L d) :
    potentialImage O L (c - d) := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := hd
  exact ⟨a - b, fun v hv => by simp [ha v hv, hb v hv], (flow_sub O a b).symm⟩

/-- A potential vanishing on the boundary has zero energy if its flow is supported there. -/
private theorem not_image_unit_sub {n : ℕ} {O : Finset (V n × V n)}
    {L : Finset (Finset (V n))} {x y : V n}
    (hx : boundary L x) (hy : boundary L y) (hxy : x ≠ y) :
    ¬ potentialImage O L (unitChip x - unitChip y) := by
  rintro ⟨a, ha, hf⟩
  have henergy : dot a (flow O a) = 0 := by
    rw [← hf, map_sub, dot_unit, dot_unit, ha x hx, ha y hy, sub_self]
  rw [dot_flow] at henergy
  have hnonpos (e : V n × V n) (_ : e ∈ O) :
      (a e.1 - a e.2) * (a e.2 - a e.1) ≤ 0 := by
    rw [show a e.2 - a e.1 = -(a e.1 - a e.2) by ring, mul_neg]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  have he (e : V n × V n) (hm : e ∈ O) : a e.1 - a e.2 = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp henergy e hm
    rw [show a e.2 - a e.1 = -(a e.1 - a e.2) by ring, mul_neg] at hz
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).elim id id
  have hf0 : flow O a = 0 := by
    unfold flow
    exact Finset.sum_eq_zero (fun e hm => by rw [he e hm, zero_smul])
  have huv := congrFun (hf.trans hf0) x
  simp [unitChip, hxy] at huv

private theorem two_recipients {n : ℕ} {e : Finset (V n)} {v : V n}
    (hv : v ∈ e) (hcard : 3 ≤ e.card) :
    ∃ x ∈ e.erase v, ∃ y ∈ e.erase v, x ≠ y := by
  apply Finset.one_lt_card.mp
  rw [Finset.card_erase_of_mem hv]
  omega

private theorem valid_exists {n : ℕ} {L : Finset (Finset (V n))}
    (hL : ∀ e ∈ L, 3 ≤ e.card) (v : V n) :
    ∃ r, Valid L v r := by
  classical
  have h (e : Finset (V n)) : ∃ x, e ∈ L → v ∈ e → x ∈ e ∧ x ≠ v := by
    by_cases he : e ∈ L ∧ v ∈ e
    · obtain ⟨x, hx, _⟩ := two_recipients he.2 (hL e he.1)
      exact ⟨x, fun _ _ => (Finset.mem_erase.mp hx).symm⟩
    · exact ⟨v, fun h₁ h₂ => (he ⟨h₁, h₂⟩).elim⟩
  exact ⟨fun e => Classical.choose (h e), fun e => Classical.choose_spec (h e)⟩

private theorem move_choices {n : ℕ} (O : Finset (V n × V n))
    {L : Finset (Finset (V n))} (hL : ∀ e ∈ L, 3 ≤ e.card)
    {v : V n} (hv : boundary L v) :
    ∃ r s, Valid L v r ∧ Valid L v s ∧
      ¬ potentialImage O L (move O L v r - move O L v s) := by
  classical
  obtain ⟨e, he, hve⟩ := hv
  obtain ⟨x, hx, y, hy, hxy⟩ := two_recipients hve (hL e he)
  obtain ⟨r₀, hr₀⟩ := valid_exists hL v
  let r (f : Finset (V n)) := if f = e then x else r₀ f
  let s (f : Finset (V n)) := if f = e then y else r₀ f
  have valid_override (z : V n) (hz : z ∈ e.erase v) :
      Valid L v (fun f => if f = e then z else r₀ f) := by
    intro f hf hvf
    by_cases h : f = e
    · subst f
      simpa using (Finset.mem_erase.mp hz).symm
    · simpa [h] using hr₀ f hf hvf
  refine ⟨r, s, valid_override x hx, valid_override y hy, ?_⟩
  have hdiff : move O L v r - move O L v s = unitChip x - unitChip y := by
    unfold move
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · simp only [r, s, if_pos rfl, if_pos hve]
      abel
    · intro f _ hne
      simp [r, s, hne]
    · exact fun h => (h he).elim
  rw [hdiff]
  exact not_image_unit_sub
    ⟨e, he, (Finset.mem_erase.mp hx).2⟩ ⟨e, he, (Finset.mem_erase.mp hy).2⟩ hxy

/-- A forceable configuration of total zero lies in the image of potentials
that vanish on the large edges. -/
private theorem force_image {n : ℕ} {O : Finset (V n × V n)}
    {L : Finset (Finset (V n))} (hL : ∀ e ∈ L, 3 ≤ e.card)
    {c : C n} (hc : Force O L c) (htotal : dot (fun _ => 1) c = 0) :
    potentialImage O L c := by
  induction hc with
  | stop c hc =>
      have hsum : ∑ z, c z = 0 := by simpa [dot] using htotal
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hc z)).mp hsum
      refine ⟨0, fun _ _ => rfl, ?_⟩
      have hc0 : c = 0 := funext (fun z => hzero z (Finset.mem_univ z))
      simp [hc0, flow]
  | step c v _ ih =>
      have child (r : Finset (V n) → V n) (hr : Valid L v r) :
          potentialImage O L (c + move O L v r) :=
        ih r hr (by rw [map_add, htotal, dot_move, add_zero])
      by_cases hv : boundary L v
      · obtain ⟨r, s, hr, hs, hdiff⟩ := move_choices O hL hv
        exfalso
        apply hdiff
        simpa only [add_sub_add_left_eq_sub] using image_sub (child r hr) (child s hs)
      · let r : Finset (V n) → V n := fun _ => v
        have hvr (e : Finset (V n)) (he : e ∈ L) : v ∉ e :=
          fun hve => hv ⟨e, he, hve⟩
        have hr : Valid L v r := fun e he hve => (hvr e he hve).elim
        have hm : move O L v r = flow O (unitChip v) := by
          unfold move
          rw [Finset.sum_eq_zero (fun e he => if_neg (hvr e he)), add_zero]
        have hmove : potentialImage O L (move O L v r) := by
          refine ⟨unitChip v, fun z hz => ?_, hm⟩
          have hne : z ≠ v := fun h => hv (h ▸ hz)
          simp [unitChip, hne]
        simpa only [add_sub_cancel_right] using image_sub (child r hr) hmove

private theorem solo_force_empty {n : ℕ} {O : Finset (V n × V n)}
    {c : C n} (hc : Solo O ∅ c) : Force O ∅ c := by
  induction hc with
  | stop c h => exact .stop c h
  | step c v r _ _ ih =>
      apply Force.step c v
      intro s _
      simpa [move] using ih

private theorem separation {n : ℕ} (O : Finset (V n × V n))
    (L : Finset (Finset (V n))) (hL : ∀ e ∈ L, 3 ≤ e.card) :
    (∃ c, Solo O L c ∧ ¬ Force O L c) ↔ L.Nonempty := by
  classical
  constructor
  · rintro ⟨c, hsolo, hforce⟩
    by_contra h
    have hnil := Finset.not_nonempty_iff_eq_empty.mp h
    subst L
    exact hforce (solo_force_empty hsolo)
  · rintro ⟨e, he⟩
    have hpos : 0 < e.card := by have := hL e he; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨r, s, hr, hs, hdiff⟩ := move_choices O hL ⟨e, he, hv⟩
    have hw : ∃ t, Valid L v t ∧ ¬ potentialImage O L (-move O L v t) := by
      by_cases h : potentialImage O L (-move O L v r)
      · refine ⟨s, hs, fun h' => hdiff ?_⟩
        simpa only [neg_sub_neg] using image_sub h' h
      · exact ⟨r, hr, h⟩
    obtain ⟨t, ht, hout⟩ := hw
    refine ⟨-move O L v t, .step _ v t ht ?_, fun h => hout (force_image hL h ?_)⟩
    · rw [neg_add_cancel]
      exact .stop _ (fun _ => le_rfl)
    · rw [map_neg, dot_move, neg_zero]

end OMA.Mo459435

theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L _ hL
  exact OMA.Mo459435.separation O L hL
