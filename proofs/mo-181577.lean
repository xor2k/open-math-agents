import OMAStatements.S_mo_181577

open scoped BigOperators

namespace OMA.S_mo_181577

private theorem rs_card {F : Type} [Field F] [Fintype F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    (RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  classical
  let evaluate (p : Polynomial.degreeLT F (k + 1)) : RS n k α :=
    ⟨fun i => (p : Polynomial F).eval (α i), ⟨p, Polynomial.mem_degreeLT.mp p.property, fun _ => rfl⟩⟩
  have hevaluate : Function.Bijective evaluate := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hα
      · intro i
        exact congrArg (fun c : RS n k α => c.val i) hpq
      · rw [Fintype.card_fin, max_lt_iff]
        have hdegree (r : Polynomial.degreeLT F (k + 1)) : (r : Polynomial F).natDegree < n := by
          by_cases hr : (r : Polynomial F) = 0
          · rw [hr, Polynomial.natDegree_zero]
            omega
          · exact ((Polynomial.natDegree_lt_iff_degree_lt hr).mpr
              (Polynomial.mem_degreeLT.mp r.property)).trans_le hk
        exact ⟨hdegree p, hdegree q⟩
    · rintro ⟨c, p, hp, hc⟩
      exact ⟨⟨p, Polynomial.mem_degreeLT.mpr hp⟩, Subtype.ext (funext fun i => (hc i).symm)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective evaluate hevaluate),
    Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- For each set of differing coordinates, the replacement symbols can be chosen independently. -/
private theorem sphere_card {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (e : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r = e} =
      n.choose e * (Fintype.card F - 1) ^ e := by
  classical
  let support (r : Fin n → F) := Finset.univ.filter fun i => c i ≠ r i
  have hcard (r : Fin n → F) : (support r).card = hammingDist c r := rfl
  have hmem {r : Fin n → F} {i : Fin n} : i ∈ support r ↔ c i ≠ r i := by
    simp [support]
  let S := {s : Finset (Fin n) // s.card = e}
  let supportOf (r : {r : Fin n → F // hammingDist c r = e}) : S :=
    ⟨support r.val, (hcard r.val).trans r.property⟩
  let Values (s : S) := (i : s.val) → {a : F // a ≠ c i.val}
  let fiberEquiv (s : S) : {r // supportOf r = s} ≃ Values s :=
    { toFun := fun r i => by
        have hs : support r.val.val = s.val := congrArg Subtype.val r.property
        have hi : i.val ∈ support r.val.val := hs.symm ▸ i.property
        exact ⟨r.val.val i, (hmem.mp hi).symm⟩
      invFun := fun values => by
        let r (i : Fin n) := if hi : i ∈ s.val then (values ⟨i, hi⟩).val else c i
        have hs : support r = s.val := by
          ext i
          rw [hmem]
          by_cases hi : i ∈ s.val
          · simpa [r, hi] using (values ⟨i, hi⟩).property.symm
          · simp [r, hi]
        exact ⟨⟨r, (hcard r).symm.trans (hs ▸ s.property)⟩, Subtype.ext hs⟩
      left_inv := by
        intro r
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change (if hi : i ∈ s.val then r.val.val i else c i) = r.val.val i
        have hs : support r.val.val = s.val := congrArg Subtype.val r.property
        by_cases hi : i ∈ s.val
        · simp [hi]
        · simpa [hi] using (not_ne_iff.mp (fun h => hi (hs ▸ hmem.mpr h)))
      right_inv := by
        intro values
        funext i
        apply Subtype.ext
        change (if hi : i.val ∈ s.val then (values ⟨i.val, hi⟩).val else c i.val) = _
        rw [dif_pos i.property] }
  have hvalues (s : S) : Nat.card (Values s) = (Fintype.card F - 1) ^ e := by
    change Nat.card ((i : s.val) → {a : F // a ≠ c i.val}) = _
    rw [Nat.card_pi]
    have hchoices (i : s.val) : Nat.card {a : F // a ≠ c i.val} = Fintype.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun a : F => a = c i.val),
        Fintype.card_subtype_eq]
    simp_rw [hchoices, Finset.prod_const, Finset.card_univ, Fintype.card_coe, s.property]
  change Nat.card {r : Fin n → F // hammingDist c r = e} = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv supportOf),
    Nat.card_congr (Equiv.sigmaCongrRight fiberEquiv), Nat.card_sigma]
  simp_rw [hvalues, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change Fintype.card {s : Finset (Fin n) // s.card = e} * _ = _
  rw [Fintype.card_finset_len, Fintype.card_fin]

private theorem ncard_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    Set.ncard {a | p a} = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card, Set.Finite.toFinset_ofPred]

private theorem ball_card {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (e : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r ≤ e} =
      ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  simp_rw [← sphere_card c, ncard_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Count pairs first by received word and then by codeword. -/
private theorem count_pairs {A : Type} [Fintype A] (C : Set A) (P : A → A → Prop)
    (v : ℚ) (hv : ∀ c, (Set.ncard {r | P c r} : ℚ) = v) :
    (∑ r : A, (Set.ncard {c | c ∈ C ∧ P c r} : ℚ)) = (C.ncard : ℚ) * v := by
  classical
  calc
    _ = ∑ r : A, ∑ c : A, if c ∈ C ∧ P c r then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [ncard_filter, Finset.natCast_card_filter]
    _ = ∑ c : A, ∑ r : A, if c ∈ C ∧ P c r then (1 : ℚ) else 0 :=
      Finset.sum_comm
    _ = ∑ c ∈ Finset.univ.filter (· ∈ C), v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ C
      · simpa only [hc, true_and, if_true, Finset.sum_boole, ← ncard_filter] using hv c
      · simp [hc]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ncard_filter (· ∈ C)]
      rfl

end OMA.S_mo_181577

open OMA.S_mo_181577

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  have hql : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub hql, Nat.cast_one]
  have hcode : ((RS n k α).ncard : ℚ) = (Fintype.card F : ℚ) ^ (k + 1) := by
    rw [rs_card hα hk, Nat.cast_pow]
  constructor
  · have hball (c : Fin n → F) :
        (Set.ncard {r | hammingDist c r ≤ e} : ℚ) =
          ∑ i ∈ Finset.range (e + 1), (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i := by
      simp only [ball_card, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hq]
    rw [count_pairs (RS n k α) (fun c r => hammingDist c r ≤ e) _ hball, hcode]
  · have hsphere (c : Fin n → F) :
        (Set.ncard {r | hammingDist c r = e} : ℚ) =
          (n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e := by
      simp only [sphere_card, Nat.cast_mul, Nat.cast_pow, hq]
    rw [count_pairs (RS n k α) (fun c r => hammingDist c r = e) _ hsphere, hcode]
