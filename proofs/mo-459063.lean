import OMAStatements.S_mo_459063
import Mathlib
namespace H459
def IsPrimitiveBase (b : ℕ) : Prop :=
  2 ≤ b ∧ ∀ a k : ℕ, 2 ≤ a → 2 ≤ k → a ^ k ≠ b

lemma base_unique {b c j k : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (h : b ^ j = c ^ k) : b = c := by
  obtain ⟨t, ht1, ht2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg1 : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_left _ hj
  have hkg : k / Nat.gcd j k ≠ 0 := (Nat.div_pos (Nat.gcd_le_right _ hk) hg1).ne'
  have hjg : j / Nat.gcd j k ≠ 0 := (Nat.div_pos (Nat.gcd_le_left _ hj) hg1).ne'
  have t2 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · interval_cases t <;> simp_all [IsPrimitiveBase] <;> omega
    · exact h2
  have e1 : k / Nat.gcd j k = 1 := by
    by_contra hne
    exact hb.2 t (k / Nat.gcd j k) t2 (by clear ht1 ht2 h; generalize k / Nat.gcd j k = x at *; omega) ht1.symm
  have e2 : j / Nat.gcd j k = 1 := by
    by_contra hne
    exact hc.2 t (j / Nat.gcd j k) t2 (by clear ht1 ht2 h e1; generalize j / Nat.gcd j k = x at *; omega) ht2.symm
  rw [ht1, ht2, e1, e2]

lemma base_exists (d : ℕ) (hd : 2 ≤ d) : ∃ b j, IsPrimitiveBase b ∧ 1 ≤ j ∧ b ^ j = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, 1, hp, le_rfl, pow_one d⟩
    · simp only [IsPrimitiveBase, not_and, not_forall, not_not] at hp
      obtain ⟨a, k, ha, hk, rfl⟩ := hp hd
      have hlt : a < a ^ k := by
        have := Nat.pow_lt_pow_right (a := a) (m := 1) (n := k) (by omega) (by omega)
        simpa using this
      obtain ⟨b, j, hb, hj, rfl⟩ := ih a hlt ha
      exact ⟨b, j * k, hb, Nat.one_le_iff_ne_zero.mpr (by positivity), by rw [pow_mul]⟩

noncomputable def base (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (base_exists d h) else 0
noncomputable def ex (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (Classical.choose_spec (base_exists d h)) else 0

lemma base_spec (d : ℕ) (h : 2 ≤ d) :
    IsPrimitiveBase (base d) ∧ 1 ≤ ex d ∧ base d ^ ex d = d := by
  simp only [base, ex, h, dif_pos]
  exact Classical.choose_spec (Classical.choose_spec (base_exists d h))

lemma base_pow {b j : ℕ} (hb : IsPrimitiveBase b) (hj : 1 ≤ j) : base (b ^ j) = b ∧ ex (b ^ j) = j := by
  have h2 : 2 ≤ b ^ j := le_trans hb.1 (Nat.le_self_pow (by omega) b)
  obtain ⟨h1, h3, h4⟩ := base_spec _ h2
  have e : base (b ^ j) = b := base_unique h1 hb h3 hj h4
  refine ⟨e, ?_⟩
  rw [e] at h4
  exact Nat.pow_right_injective hb.1 h4
lemma ms_fiber {α β : Type} [DecidableEq β] (s : Multiset α) (f : α → β) (t : Finset β)
    (h : ∀ x ∈ s, f x ∈ t) : ∑ b ∈ t, s.filter (fun x => f x = b) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.filter_cons]
    rw [Finset.sum_add_distrib, ih', Finset.sum_ite_eq t (f a)]
    simp [h a (Multiset.mem_cons_self a s)]

open OMA.S_mo_459063
lemma prim_iff (b : ℕ) : OMA.S_mo_459063.IsPrimitiveBase b ↔ IsPrimitiveBase b := Iff.rfl

lemma mem_le {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) {d : ℕ} (hd : d ∈ s.1) :
    2 ≤ d ∧ d ≤ m ∧ base d ≤ m := by
  have h2 := s.2.1 d hd
  have hdvd : d ∣ m := s.2.2 ▸ Multiset.dvd_prod hd
  have hle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨h1, h3, h4⟩ := base_spec d h2
  have : base d ≤ d := by
    calc base d = base d ^ 1 := (pow_one _).symm
      _ ≤ base d ^ ex d := Nat.pow_le_pow_right (by have := h1.1; omega) h3
      _ = d := h4
  exact ⟨h2, hle, this.trans hle⟩

lemma fib_prod (b : ℕ) (t : Multiset ℕ) (h : ∀ d ∈ t, base d = b ∧ 2 ≤ d) :
    t.prod = b ^ (t.map ex).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ih' := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))
    obtain ⟨hb, h2⟩ := h a (Multiset.mem_cons_self a t)
    have := (base_spec a h2).2.2
    rw [hb] at this
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, pow_add, ih']
    rw [this]

noncomputable def fib (m : ℕ) (s : Factorizations m) (b : Base m) : Multiset ℕ :=
  s.1.filter (fun d => base d = b.1.1)

lemma fib_prod' (m : ℕ) (s : Factorizations m) (b : Base m) :
    (fib m s b).prod = b.1.1 ^ ((fib m s b).map ex).sum :=
  fib_prod _ _ (fun d hd => by
    simp only [fib, Multiset.mem_filter] at hd
    exact ⟨hd.2, s.2.1 d hd.1⟩)

open scoped Classical in
lemma fib_sum (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) : ∑ b : Base m, fib m s b = s.1 := by
  classical
  have := ms_fiber (α := ℕ) (β := ℕ) s.1 base ((Finset.univ : Finset (Base m)).map
    ⟨fun b => b.1.1, fun x y h => Subtype.ext (Fin.ext h)⟩) (fun x hx => by
      obtain ⟨h2, -, h3⟩ := mem_le hm s hx
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨⟨base x, by omega⟩, (base_spec x h2).1⟩, rfl⟩)
  rw [Finset.sum_map] at this
  simp only [fib]; convert this using 2 with x; exact Multiset.filter_congr (fun _ _ => Iff.rfl)

lemma fib_bound (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) (b : Base m) :
    ((fib m s b).map ex).sum < m + 1 := by
  classical
  have h1 : (fib m s b).prod ∣ m :=
    (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans (dvd_of_eq s.2.2)
  rw [fib_prod'] at h1
  have h2 := Nat.le_of_dvd (by omega) h1
  have hb : 2 ≤ b.1.1 := b.2.1
  have := Nat.lt_pow_self (n := ((fib m s b).map ex).sum) (show 1 < b.1.1 by omega)
  omega

open scoped Classical in
noncomputable def prof (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) : Profiles m :=
  ⟨fun b => ⟨((fib m s b).map ex).sum, fib_bound m hm s b⟩, by
    simp only
    conv_rhs => rw [← s.2.2, ← fib_sum m hm s]
    rw [Multiset.prod_sum]
    exact Finset.prod_congr rfl (fun b _ => (fib_prod' m s b).symm)⟩

lemma filter_fsum {ι : Type} [DecidableEq ι] (t : Finset ι) (M : ι → Multiset ℕ) (p : ℕ → Prop)
    [DecidablePred p] : (∑ b ∈ t, M b).filter p = ∑ b ∈ t, (M b).filter p := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

lemma prod_map_pow' (b : ℕ) (t : Multiset ℕ) : (t.map (fun j => b ^ j)).prod = b ^ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih, pow_add]

open scoped Classical in
lemma fib_bwd (m : ℕ) (P : Base m → Multiset ℕ) (hP : ∀ b, ∀ j ∈ P b, 1 ≤ j)
    (s : Factorizations m) (hs : s.1 = ∑ b, (P b).map (fun j => b.1.1 ^ j)) (c : Base m) :
    fib m s c = (P c).map (fun j => c.1.1 ^ j) := by
  simp only [fib, hs]
  rw [filter_fsum]
  rw [Finset.sum_eq_single c]
  · rw [Multiset.filter_eq_self]
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    exact (base_pow c.2 (hP c j hj)).1
  · intro b _ hbc
    rw [Multiset.filter_eq_nil]
    intro d hd hbd
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    rw [(base_pow b.2 (hP b j hj)).1] at hbd
    exact hbc (Subtype.ext (Fin.ext hbd))
  · simp

lemma fib_pos (m : ℕ) (s : Factorizations m) (b : Base m) : ∀ j ∈ (fib m s b).map ex, 0 < j := by
  intro j hj
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hj
  simp only [fib, Multiset.mem_filter] at hd
  exact (base_spec d (s.2.1 d hd.1)).2.1

open scoped Classical in
noncomputable def bwdF (m : ℕ) (e : Profiles m) (π : ∀ b : Base m, Nat.Partition (e.val b).val) :
    Factorizations m :=
  ⟨∑ b, (π b).parts.map (fun j => b.1.1 ^ j), by
    constructor
    · intro d hd
      obtain ⟨b, -, hb⟩ := Multiset.mem_sum.mp hd
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hb
      exact le_trans b.2.1 (Nat.le_self_pow ((π b).parts_pos hj).ne' _)
    · rw [Multiset.prod_sum]
      refine (Finset.prod_congr rfl (fun b _ => ?_)).trans e.2
      rw [prod_map_pow', (π b).parts_sum]⟩

open scoped Classical in
noncomputable def fibEquiv (m : ℕ) (hm : 1 ≤ m) (e : Profiles m) :
    {s : Factorizations m // prof m hm s = e} ≃ (∀ b : Base m, Nat.Partition (e.val b).val) where
  toFun s := fun b => ⟨(fib m s.1 b).map ex, fun hj => fib_pos m s.1 b _ hj,
    congrArg (fun e : Profiles m => (e.val b).val) s.2⟩
  invFun π := ⟨bwdF m e π, by
    apply Subtype.ext; funext b; apply Fin.ext
    simp only [prof]
    rw [fib_bwd m (fun b => (π b).parts) (fun b j hj => (π b).parts_pos hj) _ rfl b,
      Multiset.map_map]
    rw [Multiset.map_congr rfl (fun j hj => show (ex ∘ fun j => b.1.1 ^ j) j = j from (base_pow b.2 ((π b).parts_pos hj)).2), Multiset.map_id']
    simp [(π b).parts_sum]⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext
    simp only [bwdF]
    conv_rhs => rw [← fib_sum m hm s.1]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (fib m s.1 b)]
    refine Multiset.map_congr rfl (fun d hd => ?_)
    simp only [fib, Multiset.mem_filter] at hd
    have := (base_spec d (s.1.2.1 d hd.1)).2.2
    rw [hd.2] at this
    exact this
  right_inv π := by
    funext b; apply Nat.Partition.ext
    simp only
    rw [fib_bwd m (fun b => (π b).parts) (fun b j hj => (π b).parts_pos hj) _ rfl b,
      Multiset.map_map]
    rw [Multiset.map_congr rfl (fun j hj => show (ex ∘ fun j => b.1.1 ^ j) j = j from (base_pow b.2 ((π b).parts_pos hj)).2), Multiset.map_id']
end H459
open H459 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  have eqv := (Equiv.sigmaFiberEquiv (prof m hm)).symm.trans
    (Equiv.sigmaCongrRight (fun e => fibEquiv m hm e))
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.card_pi]
