import OMAStatements.S_mo_238155

namespace OMA.Proof_mo_238155

open OMA.S_mo_238155
open scoped BigOperators

variable {R S ι : Type*} [Ring R] [Ring S]

private lemma idempotent_eq_zero {q : R →+* S} (hnil : NilKernel q)
    {e : R} (he : e * e = e) (hq : q e = 0) : e = 0 :=
  IsIdempotentElem.eq_zero_of_isNilpotent he (hnil e hq)

private lemma map_complete (q : R →+* S) {s : Finset ι} {p : ι → R} {e : R}
    (h : CompleteAt s p e) : CompleteAt s (fun i => q (p i)) (q e) := by
  refine ⟨?_, ?_, by rw [← map_sum, h.2.2]⟩
  · intro i hi
    rw [← map_mul, h.1 i hi]
  · intro i hi j hj hij
    rw [← map_mul, h.2.1 i hi j hj hij, map_zero]

private lemma complete_supported {s : Finset ι} {p : ι → R} {e : R}
    (h : CompleteAt s p e) {i : ι} (hi : i ∈ s) : Supported e (p i) := by
  constructor
  · rw [← h.2.2, Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
    · exact h.1 i hi
    · exact fun j hj hji => h.2.1 j hj i hi hji
  · rw [← h.2.2, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    · exact h.1 i hi
    · exact fun j hj hji => h.2.1 i hi j hj hji.symm

-- The correction 3x² - 2x³ squares the factor x² - x in the idempotence defect.
private lemma correct_in_corner (q : R →+* S) {e : R} {a : S} (ha : a * a = a)
    (n : ℕ) {x : R} (hs : Supported e x) (hx : q x = a) (hn : (x * x - x) ^ (n + 1) = 0) :
    ∃ b : R, b * b = b ∧ Supported e b ∧ q b = a := by
  induction n generalizing x with
  | zero =>
    exact ⟨x, sub_eq_zero.mp (by simpa using hn), hs, hx⟩
  | succ n ih =>
    let y := x * x + (x * x - x * x * x) + (x * x - x * x * x)
    let d := x * x - x
    let b := d + d + d + d - 3
    have hdefect : y * y - y = d ^ 2 * b := by
      dsimp [y, d, b]
      noncomm_ring
    have hcomm : Commute (d ^ 2) b := by
      show d ^ 2 * b = b * d ^ 2
      dsimp [b]
      noncomm_ring
    apply ih (x := y)
    · constructor
      · simp only [y, mul_add, mul_sub, ← mul_assoc, hs.1]
      · simp only [y, add_mul, sub_mul, mul_assoc, hs.2]
    · simp only [y, map_add, map_sub, map_mul, hx, ha, sub_self, add_zero]
    · change d ^ (n + 2) = 0 at hn
      rw [hdefect, hcomm.mul_pow, ← pow_mul, show 2 * (n + 1) = n + 2 + n by omega,
        pow_add, hn, zero_mul, zero_mul]

private lemma lift_in_corner {q : R →+* S} (hq : Function.Surjective q) (hnil : NilKernel q)
    {e : R} (he : e * e = e) {a : S} (ha : a * a = a) (hs : Supported (q e) a) :
    ∃ b : R, b * b = b ∧ Supported e b ∧ q b = a := by
  obtain ⟨r, hr⟩ := hq a
  let x := e * r * e
  have hx : q x = a := by simp only [x, map_mul, hr, hs.1, hs.2]
  have hxs : Supported e x := by
    constructor
    · simp only [x, ← mul_assoc, he]
    · simp only [x, mul_assoc, he]
  obtain ⟨n, hn⟩ := hnil (x * x - x) (by rw [map_sub, map_mul, hx, ha, sub_self])
  exact correct_in_corner q ha n hxs hx (by rw [pow_succ, hn, zero_mul])

private lemma split_iff {q : R →+* S} (hq : Function.Surjective q) (hnil : NilKernel q)
    {e : R} (he : e * e = e) : NoFurtherSplit (q e) ↔ NoFurtherSplit e := by
  constructor
  · intro h a ha hs
    have hsa : Supported (q e) (q a) := by
      exact ⟨by rw [← map_mul, hs.1], by rw [← map_mul, hs.2]⟩
    rcases h (q a) (by rw [← map_mul, ha]) hsa with hz | heq
    · exact Or.inl (idempotent_eq_zero hnil ha hz)
    · have hdiff : IsIdempotentElem (e - a) := IsIdempotentElem.sub ha he hs.2 hs.1
      exact Or.inr (sub_eq_zero.mp
        (idempotent_eq_zero hnil hdiff.eq (by rw [map_sub, heq, sub_self]))).symm
  · intro h a ha hs
    obtain ⟨b, hb, hbs, rfl⟩ := lift_in_corner hq hnil he ha hs
    rcases h b hb hbs with rfl | rfl
    · exact Or.inl (map_zero q)
    · exact Or.inr rfl

-- After lifting one projector, lift the remaining family in the complementary corner.
private lemma lift_complete {q : R →+* S} (hq : Function.Surjective q) (hnil : NilKernel q)
    (s : Finset ι) (p : ι → S) {e : R} (he : e * e = e) (hp : CompleteAt s p (q e)) :
    ∃ a : ι → R, CompleteAt s a e ∧ ∀ i ∈ s, q (a i) = p i := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    have heq : q e = 0 := by simpa using hp.2.2.symm
    have he0 := idempotent_eq_zero hnil he heq
    subst e
    exact ⟨fun _ => 0, by simp [CompleteAt], by simp⟩
  | @insert i s hi ih =>
    have his : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨b, hb, hbs, hbq⟩ := lift_in_corner hq hnil he (hp.1 i his)
      (complete_supported hp his)
    have hd : IsIdempotentElem (e - b) := IsIdempotentElem.sub hb he hbs.2 hbs.1
    have hsum : p i + ∑ j ∈ s, p j = q e := by
      simpa only [Finset.sum_insert hi] using hp.2.2
    have hp' : CompleteAt s p (q (e - b)) := by
      refine ⟨fun j hj => hp.1 j (Finset.mem_insert_of_mem hj), ?_, ?_⟩
      · exact fun j hj k hk hjk =>
          hp.2.1 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
      · rw [map_sub, hbq, ← hsum]
        abel
    obtain ⟨a, ha, haq⟩ := ih hd.eq hp'
    let c : ι → R := Function.update a i b
    have hci : c i = b := Function.update_self i b a
    have hcs (j : ι) (hj : j ∈ s) : c j = a j := by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact Function.update_of_ne hji b a
    have hleft : b * (e - b) = 0 := by rw [mul_sub, hbs.2, hb, sub_self]
    have hright : (e - b) * b = 0 := by rw [sub_mul, hbs.1, hb, sub_self]
    refine ⟨c, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [hci] using hb
      · simpa only [hcs j hj] using ha.1 j hj
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with rfl | hjs <;>
        rcases Finset.mem_insert.mp hk with rfl | hks
      · exact (hjk rfl).elim
      · rw [hci, hcs k hks, ← (complete_supported ha hks).1, ← mul_assoc, hleft, zero_mul]
      · rw [hcs j hjs, hci, ← (complete_supported ha hjs).2, mul_assoc, hright, mul_zero]
      · simpa only [hcs j hjs, hcs k hks] using ha.2.1 j hjs k hks hjk
    · rw [Finset.sum_insert hi, hci, Finset.sum_congr rfl hcs, ha.2.2]
      abel
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [hci] using hbq
      · simpa only [hcs j hj] using haq j hj

end OMA.Proof_mo_238155

open OMA.S_mo_238155 OMA.Proof_mo_238155 in
theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ q ι s p hp
    have h : CompleteAt s (fun i => q (p i)) 1 := by
      simpa only [map_one] using map_complete q hp
    refine ⟨h, s.filter (fun i => q (p i) ≠ 0), fun i => Finset.mem_filter, ?_, ?_⟩
    · have hsub := Finset.filter_subset (fun i => q (p i) ≠ 0) s
      refine ⟨fun i hi => h.1 i (hsub hi), ?_, ?_⟩
      · exact fun i hi j hj hij => h.2.1 i (hsub hi) j (hsub hj) hij
      · exact (Finset.sum_filter_ne_zero s).trans h.2.2
    · exact Finset.card_filter_le _ _
  · intro R S _ _ q hq hnil
    have hlift (ι : Type _) (s : Finset ι) (p : ι → S) (hp : CompleteAt s p 1) :
        ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i :=
      lift_complete hq hnil s p (by rw [one_mul]) (by simpa only [map_one] using hp)
    refine ⟨?_, ?_, hlift⟩
    · intro e he
      exact ⟨⟨idempotent_eq_zero hnil he, fun h => h ▸ map_zero q⟩, split_iff hq hnil he⟩
    · intro ι s
      constructor
      · rintro ⟨p, hp, hnz⟩
        refine ⟨fun i => q (p i), by simpa only [map_one] using map_complete q hp, ?_⟩
        exact fun i hi hzero => hnz i hi (idempotent_eq_zero hnil (hp.1 i hi) hzero)
      · rintro ⟨p, hp, hnz⟩
        obtain ⟨a, ha, haq⟩ := hlift ι s p hp
        refine ⟨a, ha, fun i hi hzero => hnz i hi ?_⟩
        rw [← haq i hi, hzero, map_zero]
  · refine ⟨(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | intro h
        have h' := congrArg Prod.fst h
        norm_num at h'
      | apply Prod.ext <;> norm_num [compose]
