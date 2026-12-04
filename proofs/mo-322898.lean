import OMAStatements.S_mo_322898

open OMA.S_mo_322898

namespace OMA.Mo322898Proof

lemma undominated_spec {n : ℕ} (a : Exp n) (pool : List (Exp n)) :
    (undominated a pool).1 = true ↔ ∀ b ∈ pool, ¬ b < a := by
  induction pool with
  | nil => simp [undominated]
  | cons b bs ih =>
      by_cases h : b < a
      · simp [undominated, h, List.forall_mem_cons]
      · simp [undominated, h, List.forall_mem_cons, ih]

lemma undominated_cost {n : ℕ} (a : Exp n) (pool : List (Exp n)) :
    (undominated a pool).2 ≤ pool.length := by
  induction pool with
  | nil => simp [undominated]
  | cons b bs ih =>
      by_cases h : b < a
      · rw [undominated, if_pos h]
        exact Nat.succ_le_succ (Nat.zero_le bs.length)
      · rw [undominated, if_neg h]
        exact Nat.succ_le_succ ih

lemma scan_mem_iff {n : ℕ} (pool candidates : List (Exp n)) (a : Exp n) :
    a ∈ (scan pool candidates).1 ↔ a ∈ candidates ∧ ∀ b ∈ pool, ¬ b < a := by
  induction candidates with
  | nil => simp [scan]
  | cons c cs ih =>
      by_cases hc : (undominated c pool).1 = true
      · have hmin := (undominated_spec c pool).mp hc
        simp only [scan, if_pos hc, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨ha, h⟩)
          · exact ⟨Or.inl rfl, hmin⟩
          · exact ⟨Or.inr ha, h⟩
        · rintro ⟨rfl | ha, h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨ha, h⟩
      · simp only [scan, if_neg hc, List.mem_cons, ih]
        constructor
        · rintro ⟨ha, h⟩
          exact ⟨Or.inr ha, h⟩
        · rintro ⟨rfl | ha, h⟩
          · exact (hc ((undominated_spec _ pool).mpr h)).elim
          · exact ⟨ha, h⟩

lemma scan_cost {n : ℕ} (pool candidates : List (Exp n)) :
    (scan pool candidates).2 ≤ pool.length * candidates.length := by
  induction candidates with
  | nil => simp [scan]
  | cons a rest ih =>
      calc
        (scan pool (a :: rest)).2 =
            (undominated a pool).2 + (scan pool rest).2 := by
              simp only [scan]
        _ ≤ pool.length + pool.length * rest.length :=
          Nat.add_le_add (undominated_cost a pool) ih
        _ = pool.length * (a :: rest).length := by
          simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using
            Nat.add_comm pool.length (pool.length * rest.length)

lemma term_totalDegree_eq_sum {n : ℕ} (K : Type*) [Field K] (a : Exp n) :
    (term K a).totalDegree = ∑ i, a i := by
  change (MvPolynomial.monomial a (1 : K)).totalDegree = _
  rw [MvPolynomial.totalDegree_monomial a (one_ne_zero : (1 : K) ≠ 0)]
  exact Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl)

end OMA.Mo322898Proof

open OMA.Mo322898Proof

theorem OMA.solution : type_of% @OMA.S_mo_322898.main := by
  intro n K hK m s
  dsimp only
  let S : Set (Exp n) := {a | a ∈ s}
  have hS : S.Finite := List.finite_toSet s
  let B : Set (Exp n) := {a | a ∈ s ∧ ∀ b ∈ s, ¬ b < a}
  have hB (a : Exp n) : a ∈ B ↔ a ∈ s ∧ ∀ b ∈ s, ¬ b < a := Iff.rfl
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · apply hS.subset
    intro a ha
    exact ((hB a).mp ha).1
  · intro a ha
    apply Ideal.subset_span
    exact ⟨a, ((hB a).mp ha).1, rfl⟩
  · intro f hf hf0
    have hgen : ∃ b ∈ S, b ≤ m.degree f :=
      (MvPolynomial.mem_ideal_span_monomial_image (s := S)).mp hf
        (m.degree f) (MonomialOrder.degree_mem_support (m := m) hf0)
    obtain ⟨b, hb, hbf⟩ := hgen
    obtain ⟨a, hab, hmin⟩ := hS.exists_le_minimal hb
    have ha : a ∈ B := by
      refine (hB a).mpr ⟨(minimal_iff_forall_lt.mp hmin).1, ?_⟩
      intro c hc hca
      exact (minimal_iff_forall_lt.mp hmin).2 hca hc
    refine ⟨a, ha, ?_⟩
    change MvPolynomial.monomial a (1 : K) ∣
      MvPolynomial.monomial (m.degree f) (m.leadingCoeff f)
    exact MvPolynomial.monomial_dvd_monomial.mpr
      ⟨Or.inr (hab.trans hbf), one_dvd _⟩
  · intro a ha b hb hab
    by_contra hne
    exact ((hB b).mp hb).2 a ((hB a).mp ha).1 (lt_of_le_of_ne hab hne)
  · intro d
    let p : Exp n → Bool := fun a => decide ((∑ i, a i) ≤ d)
    let t := s.filter p
    have ht (a : Exp n) : a ∈ t ↔ a ∈ s ∧ (∑ i, a i) ≤ d := by
      simp [t, p]
    have hlen : t.length ≤ s.length := List.length_filter_le p s
    constructor
    · change (scan t t).2 ≤ s.length * s.length
      exact (scan_cost t t).trans (Nat.mul_le_mul hlen hlen)
    · intro a
      change a ∈ (scan t t).1 ↔ a ∈ B ∧ (term K a).totalDegree ≤ d
      rw [scan_mem_iff, term_totalDegree_eq_sum]
      constructor
      · rintro ⟨hat, hmin⟩
        obtain ⟨has, had⟩ := (ht a).mp hat
        refine ⟨(hB a).mpr ⟨has, ?_⟩, had⟩
        intro b hbs hba
        have hsum : (∑ i, b i) ≤ ∑ i, a i :=
          Finset.sum_le_sum fun i _ => Finsupp.le_def.mp hba.le i
        exact hmin b ((ht b).mpr ⟨hbs, hsum.trans had⟩) hba
      · rintro ⟨ha, had⟩
        obtain ⟨has, hmin⟩ := (hB a).mp ha
        exact ⟨(ht a).mpr ⟨has, had⟩, fun b hb => hmin b ((ht b).mp hb).1⟩
