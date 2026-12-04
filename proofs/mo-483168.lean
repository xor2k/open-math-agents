import OMAStatements.S_mo_483168
open OMA.S_mo_483168

def OMA.smallSet483168 (k : ℕ) (n : ℤ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => ({-1, 0, 1} : Finset ℤ)).filter
    fun v => ∑ i, v i ^ 2 = n

open OMA

lemma OMA.mem_smallSet483168 {k : ℕ} {n : ℤ} {v : Fin k → ℤ} :
    v ∈ smallSet483168 k n ↔ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      ∑ i, v i ^ 2 = n := by
  simp [smallSet483168, Fintype.mem_piFinset]

def OMA.prepend483168 {k : ℕ} (x : ℤ) : (Fin k → ℤ) ↪ (Fin (k + 1) → ℤ) where
  toFun := @Fin.cons k (fun _ => ℤ) x
  inj' := by
    intro a b h
    change @Fin.cons k (fun _ => ℤ) x a = @Fin.cons k (fun _ => ℤ) x b at h
    simpa using congrArg (fun f : Fin (k + 1) → ℤ => Fin.tail f) h

lemma OMA.mem_prepend483168 {k : ℕ} {x : ℤ} {s : Finset (Fin k → ℤ)}
    {v : Fin (k + 1) → ℤ} :
    v ∈ s.map (prepend483168 x) ↔ v 0 = x ∧ Fin.tail v ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change @Fin.cons k (fun _ => ℤ) x w 0 = x ∧ Fin.tail (@Fin.cons k (fun _ => ℤ) x w) ∈ s
    simpa using hw
  · rintro ⟨h, ht⟩
    refine ⟨Fin.tail v, ht, ?_⟩
    change @Fin.cons k (fun _ => ℤ) x (Fin.tail v) = v
    rw [← h, Fin.cons_self_tail]

lemma OMA.smallSet483168_succ (k : ℕ) (n : ℤ) :
    smallSet483168 (k + 1) n =
      ({-1, 0, 1} : Finset ℤ).biUnion
        (fun x => (smallSet483168 k (n - x ^ 2)).map (prepend483168 x)) := by
  ext v
  simp only [mem_smallSet483168, Finset.mem_biUnion, mem_prepend483168,
    Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_succ, Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨h0, ht⟩, hs⟩
    exact ⟨v 0, h0, rfl, ht, by simp only [Fin.tail]; omega⟩
  · rintro ⟨x, hx, h0, ht, hs⟩
    subst x
    exact ⟨⟨hx, ht⟩, by simp only [Fin.tail] at hs; omega⟩

lemma OMA.smallSet483168_card_succ (k : ℕ) (n : ℤ) :
    (smallSet483168 (k + 1) n).card =
      (smallSet483168 k (n - 1)).card + (smallSet483168 k n).card +
        (smallSet483168 k (n - 1)).card := by
  rw [smallSet483168_succ, Finset.card_biUnion]
  · norm_num [Finset.sum_insert, add_assoc]
  · intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hw
    rw [mem_prepend483168] at hv hw
    exact hxy (hv.1.symm.trans hw.1)

lemma OMA.smallSet483168_eq_r (k n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) :
    r k n = (smallSet483168 k n).card := by
  unfold r
  congr 1
  ext v
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mem_smallSet483168]
  constructor
  · rintro ⟨_, hs⟩
    refine ⟨fun i => ?_, hs⟩
    have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    rw [hs] at hi
    have hni : (n : ℤ) ≤ 3 := by exact_mod_cast hn'
    have hlow : -1 ≤ v i := by
      by_contra! h
      have hh : 0 ≤ (v i + 2) * (v i + 2) := mul_self_nonneg _
      nlinarith
    have hhigh : v i ≤ 1 := by
      by_contra! h
      have hh : 0 ≤ (v i - 2) * (v i - 2) := mul_self_nonneg _
      nlinarith
    omega
  · rintro ⟨hv, hs⟩
    refine ⟨fun i => ?_, hs⟩
    have hni : (1 : ℤ) ≤ n := by exact_mod_cast hn
    rcases hv i with h | h | h <;> rw [h] <;> omega

def OMA.smallCount483168 : ℕ → ℤ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => 2 * smallCount483168 k (n - 1) + smallCount483168 k n

lemma OMA.smallSet483168_card (k : ℕ) (n : ℤ) :
    (smallSet483168 k n).card = smallCount483168 k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      have hs : smallSet483168 0 0 = {fun i => Fin.elim0 i} := by
        ext v
        have hv : v = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [hv]
        simp [mem_smallSet483168]
      simp [hs, smallCount483168]
    · have hs : smallSet483168 0 n = ∅ := by
        ext v
        simp [mem_smallSet483168, Ne.symm hn]
      simp [hs, smallCount483168, hn]
  | succ k ih =>
    rw [smallSet483168_card_succ, smallCount483168, ih, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_483168.main := by
  intro h
  have hh := h 3 (by decide) 3 (by decide)
  change (3 : ℤ) ∣ ∑ d ∈ (3 : ℕ).divisors,
    (ArithmeticFunction.moebius d : ℤ) * (r 12 (3 / d) : ℤ) at hh
  have hd : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hd] at hh
  rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)] at hh
  norm_num only [Nat.div_one, Nat.div_self (by decide : 0 < (3 : ℕ)), one_mul, neg_one_mul] at hh
  have hr3 : r 12 3 = 1760 := by
    rw [smallSet483168_eq_r 12 3 (by decide) (by decide), smallSet483168_card]
    decide
  have hr1 : r 12 1 = 24 := by
    rw [smallSet483168_eq_r 12 1 (by decide) (by decide), smallSet483168_card]
    decide
  rw [hr3, hr1] at hh
  norm_num at hh
