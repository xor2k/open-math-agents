import OMAStatements.S_mo_313951
import Mathlib

open scoped BigOperators Classical

namespace OMA.S_mo_313951.Proof

private lemma finSum_eq {n : Nat} (f : Fin n → Int) :
    finSumInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]; rfl

private lemma all_true {n : Nat} {p : Fin n → Bool} :
    finAll n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => simp [finAll]
  | succ n ih =>
    simp only [finAll, Bool.and_eq_true, ih]
    exact ⟨fun h i => Fin.lastCases h.2 h.1 i, fun h => ⟨fun i => h i.castSucc, h _⟩⟩

private lemma perm_true {n : Nat} {u v : Fin n → Fin n} :
    permEqB n u v = true ↔ u = v := by
  simp [permEqB, all_true, funext_iff]

private lemma delta_eq {n : Nat} (u v : Fin n → Fin n) :
    deltaPerm n u v = if u = v then 1 else 0 := by
  simp [deltaPerm, perm_true]

private lemma mem_eq {n : Nat} {u : Fin n → Fin n} {l : List (Fin n → Fin n)} :
    memPerm n u l ↔ u ∈ l := by
  induction l with
  | nil => simp [memPerm]
  | cons x l ih => simp [memPerm, perm_true, ih]

private lemma nodup_eq {n : Nat} {l : List (Fin n → Fin n)} :
    noDupPerm n l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupPerm]
  | cons x l ih => simp [noDupPerm, mem_eq, ih]

private lemma listSum_eq {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (f : α → Int) :
    listSumInt l f = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp [listSumInt]
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    simpa [List.toFinset_cons, listSumInt, hx, Finset.sum_insert] using
      congrArg (f x + ·) (ih hl)

private lemma roots_add (n : Nat) (a b c k : Fin n) :
    rootVec n a b k + rootVec n b c k = rootVec n a c k := by
  unfold rootVec
  omega

private lemma roots_sum (n : Nat) (a b k : Fin n) (hab : a.val < b.val) :
    rootVec n a b k =
      finSumInt (n - 1) (fun r =>
        if a.val ≤ r.val ∧ r.val < b.val then
          rootVec n ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k else 0) := by
  let f (i : Nat) : Int := if k.val = i then 1 else 0
  let g (i : Nat) : Int := if a.val ≤ i ∧ i < b.val then f i - f (i + 1) else 0
  rw [finSum_eq]
  simp only [rootVec, Fin.ext_iff]
  change f a.val - f b.val = ∑ i : Fin (n - 1), g i.val
  rw [Fin.sum_univ_eq_sum_range]
  have he : (∑ i ∈ Finset.Ico a.val b.val, g i) =
      ∑ i ∈ Finset.range (n - 1), g i := by
    apply Finset.sum_subset
    · intro i hi
      have hb := b.isLt
      simp only [Finset.mem_Ico] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i _ hi
      simpa [g, Finset.mem_Ico] using
        (if_neg (show ¬ (a.val ≤ i ∧ i < b.val) from fun hh => hi (Finset.mem_Ico.mpr hh)) :
          g i = 0)
  rw [← he]
  calc
    f a.val - f b.val = ∑ i ∈ Finset.Ico a.val b.val, (f i - f (i + 1)) := by
      rw [Finset.sum_Ico_eq_sub _ hab.le, Finset.sum_range_sub', Finset.sum_range_sub']
      omega
    _ = ∑ i ∈ Finset.Ico a.val b.val, g i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, Finset.mem_Ico.mp hi]

private def up {n : Nat} (r : Fin (n - 1)) (u : Fin n → Fin n) (a b : Fin n) : Prop :=
  a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
    invCount n (compSwap u a b) = invCount n u + 1

private noncomputable def push {n : Nat} (r : Fin (n - 1)) (u : Fin n → Fin n)
    (f : (Fin n → Fin n) → Int) : Int :=
  ∑ a : Fin n, ∑ b : Fin n, if up r u a b then f (compSwap u a b) else 0

private lemma skew_succ {n m : Nat} (r : Fin (m + 1) → Fin (n - 1))
    (u w : Fin n → Fin n) :
    T_skew n u w (m + 1) r =
      push (r ⟨0, Nat.zero_lt_succ m⟩) u (fun v => T_skew n v w m (fun i => r i.succ)) := by
  simp [T_skew, push, up, finSum_eq]

private lemma swap_twice {n : Nat} (u : Fin n → Fin n) (a b : Fin n) :
    compSwap (compSwap u a b) a b = u := by
  funext x
  by_cases hab : a = b
  · subst b
    by_cases h : x = a <;> simp [compSwap, h]
  · by_cases ha : x = a
    · subst x
      simp [compSwap, Ne.symm hab]
    · by_cases hb : x = b
      · subst x
        simp [compSwap, ha]
      · simp [compSwap, ha, hb]

private lemma apply_delta {n : Nat} (r : Fin (n - 1)) (u w : Fin n → Fin n) :
    monkApply n r (deltaPerm n u) w = push r u (fun v => deltaPerm n v w) := by
  simp only [monkApply, push, finSum_eq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hs : compSwap u a b = w ↔ u = compSwap w a b :=
    ⟨fun h => by rw [← h, swap_twice], fun h => by rw [h, swap_twice]⟩
  by_cases h : u = compSwap w a b
  · have h' := hs.mpr h
    simp [up, delta_eq, h', ← h, (@eq_comm Nat (invCount n w) (invCount n u + 1))]
  · simp [delta_eq, h, mt hs.mp h]

private lemma apply_sum {ι : Type} (s : Finset ι) {n : Nat} (r : Fin (n - 1))
    (f : ι → (Fin n → Fin n) → Int) (w : Fin n → Fin n) :
    monkApply n r (fun v => ∑ i ∈ s, f i v) w =
      ∑ i ∈ s, monkApply n r (f i) w := by
  simp only [monkApply, finSum_eq]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

private lemma apply_zero {n : Nat} (r : Fin (n - 1)) :
    monkApply n r (fun _ => 0) = fun _ => 0 := by
  funext w
  simp [monkApply, finSum_eq]

private lemma iter_zero {n m : Nat} (r : Fin m → Fin (n - 1)) (w : Fin n → Fin n) :
    monkIter n m r (fun _ => 0) w = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [monkIter, apply_zero, ih]

private lemma iter_sum {ι : Type} (s : Finset ι) {n m : Nat}
    (r : Fin m → Fin (n - 1)) (f : ι → (Fin n → Fin n) → Int) (w : Fin n → Fin n) :
    monkIter n m r (fun v => ∑ i ∈ s, f i v) w =
      ∑ i ∈ s, monkIter n m r (f i) w := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [monkIter]
    rw [show monkApply n (r ⟨0, Nat.zero_lt_succ m⟩) (fun v => ∑ i ∈ s, f i v) =
      (fun v => ∑ i ∈ s, monkApply n (r ⟨0, Nat.zero_lt_succ m⟩) (f i) v) from
        funext (apply_sum s _ f)]
    exact ih _ _

private lemma iter_delta (n : Nat) (u w : Fin n → Fin n) (m : Nat)
    (r : Fin m → Fin (n - 1)) :
    monkIter n m r (deltaPerm n u) w = T_skew n u w m r := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [monkIter, skew_succ, funext (apply_delta (r ⟨0, Nat.zero_lt_succ m⟩) u)]
    unfold push
    rw [iter_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [iter_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : up (r ⟨0, Nat.zero_lt_succ m⟩) u a b
    · simpa only [if_pos h] using ih (compSwap u a b) (fun i => r i.succ)
    · simp only [if_neg h, iter_zero]

private def simple {n : Nat} (r : Fin (n - 1)) : Fin n → Fin n :=
  swapPerm n ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩

private lemma simple_mem {n : Nat} {s : Finset (Fin n → Fin n)}
    (hid : idPerm n ∈ s)
    (closed : ∀ u ∈ s, ∀ a b : Fin n, a.val < b.val → compSwap u a b ∈ s)
    (r : Fin (n - 1)) : simple r ∈ s :=
  closed _ hid _ _ (by simp)

private lemma sum_delta {n : Nat} (s : Finset (Fin n → Fin n))
    {u : Fin n → Fin n} (hu : u ∈ s) (f : (Fin n → Fin n) → Int) :
    (∑ v ∈ s, deltaPerm n u v * f v) = f u := by
  simp [delta_eq, ite_mul, hu]

private lemma push_expand {n : Nat} (s : Finset (Fin n → Fin n))
    (closed : ∀ u ∈ s, ∀ a b : Fin n, a.val < b.val → compSwap u a b ∈ s)
    (r : Fin (n - 1)) (u : Fin n → Fin n) (hu : u ∈ s)
    (f : (Fin n → Fin n) → Int) :
    push r u f = ∑ y ∈ s, push r u (fun z => deltaPerm n z y) * f y := by
  simp only [push, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : up r u a b
  · simp only [if_pos h]
    exact (sum_delta s (closed u hu a b h.1) f).symm
  · simp [h]

private lemma expansion {n : Nat} (s : Finset (Fin n → Fin n))
    (c : (Fin n → Fin n) → (Fin n → Fin n) → (Fin n → Fin n) → Int)
    (hid : idPerm n ∈ s)
    (closed : ∀ u ∈ s, ∀ a b : Fin n, a.val < b.val → compSwap u a b ∈ s)
    (left : ∀ v ∈ s, ∀ w ∈ s, c (idPerm n) v w = deltaPerm n v w)
    (right : ∀ u ∈ s, ∀ w ∈ s, c u (idPerm n) w = deltaPerm n u w)
    (assoc : ∀ u ∈ s, ∀ v ∈ s, ∀ x ∈ s, ∀ w ∈ s,
      (∑ y ∈ s, c u v y * c y x w) = ∑ y ∈ s, c v x y * c u y w)
    (monk : ∀ u ∈ s, ∀ w ∈ s, ∀ q : Fin (n - 1),
      c u (simple q) w = T_skew n u w 1 (fun _ => q))
    (u : Fin n → Fin n) (hu : u ∈ s) (w : Fin n → Fin n) (hw : w ∈ s)
    (m : Nat) (r : Fin m → Fin (n - 1)) :
    T_skew n u w m r = ∑ v ∈ s, c u v w * T_perm n v m r := by
  have step {k : Nat} (r : Fin (k + 1) → Fin (n - 1)) (a : Fin n → Fin n) (ha : a ∈ s) (b : Fin n → Fin n) :
      T_skew n a b (k + 1) r =
        ∑ y ∈ s, c a (simple (r ⟨0, Nat.zero_lt_succ k⟩)) y *
          T_skew n y b k (fun i => r i.succ) := by
    rw [skew_succ, push_expand s closed _ _ ha]
    apply Finset.sum_congr rfl
    intro y hy
    rw [monk a ha y hy, skew_succ]
    rfl
  induction m generalizing u w with
  | zero =>
    change deltaPerm n u w = ∑ v ∈ s, c u v w * deltaPerm n (idPerm n) v
    rw [← right u hu w hw, ← sum_delta s hid (fun v => c u v w)]
    apply Finset.sum_congr rfl
    intro v _
    exact mul_comm _ _
  | succ m ih =>
    let q := r ⟨0, Nat.zero_lt_succ m⟩
    let x := simple q
    let t : Fin m → Fin (n - 1) := fun i => r i.succ
    have hx : x ∈ s := simple_mem hid closed q
    have start (y : Fin n → Fin n) :
        T_perm n y (m + 1) r = T_skew n x y m t := by
      unfold T_perm
      rw [step r _ hid]
      change (∑ z ∈ s, c (idPerm n) x z * T_skew n z y m t) = _
      rw [← sum_delta s hx (fun z => T_skew n z y m t)]
      exact Finset.sum_congr rfl fun z hz => by rw [left x hx z hz]
    calc
      T_skew n u w (m + 1) r = ∑ y ∈ s, c u x y * T_skew n y w m t := step r u hu w
      _ = ∑ y ∈ s, ∑ v ∈ s, (c u x y * c y v w) * T_perm n v m t := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [ih y hy w hw t, Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ v ∈ s, ∑ y ∈ s, (c u x y * c y v w) * T_perm n v m t := Finset.sum_comm
      _ = ∑ v ∈ s, ∑ y ∈ s, (c x v y * c u y w) * T_perm n v m t := by
        exact Finset.sum_congr rfl fun v hv => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, assoc u hu x hx v hv w hw]
      _ = ∑ y ∈ s, ∑ v ∈ s, (c x v y * c u y w) * T_perm n v m t := Finset.sum_comm
      _ = ∑ y ∈ s, c u y w * T_perm n y (m + 1) r := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [start, ih x hx y hy t, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [mul_left_comm, mul_assoc]

private lemma expansion_list {n : Nat} (basis : List (Fin n → Fin n))
    (c : (Fin n → Fin n) → (Fin n → Fin n) → (Fin n → Fin n) → Int)
    (nd : noDupPerm n basis) (hid : memPerm n (idPerm n) basis)
    (closed : ∀ u, memPerm n u basis → ∀ a b : Fin n, a.val < b.val →
      memPerm n (compSwap u a b) basis)
    (left : ∀ v w, memPerm n v basis → memPerm n w basis → c (idPerm n) v w = deltaPerm n v w)
    (right : ∀ u w, memPerm n u basis → memPerm n w basis → c u (idPerm n) w = deltaPerm n u w)
    (assoc : ∀ u v x w, memPerm n u basis → memPerm n v basis → memPerm n x basis →
      memPerm n w basis → listSumInt basis (fun y => c u v y * c y x w) =
        listSumInt basis (fun y => c v x y * c u y w))
    (monk : ∀ u w, memPerm n u basis → memPerm n w basis → ∀ q : Fin (n - 1),
      c u (simple q) w = T_skew n u w 1 (fun _ => q))
    (u w : Fin n → Fin n) (hu : memPerm n u basis) (hw : memPerm n w basis)
    (m : Nat) (r : Fin m → Fin (n - 1)) :
    T_skew n u w m r = listSumInt basis (fun v => c u v w * T_perm n v m r) := by
  classical
  simp only [mem_eq, ← List.mem_toFinset, listSum_eq (nodup_eq.mp nd)] at hid closed left right assoc monk hu hw ⊢
  exact expansion _ c hid closed (fun v hv w hw => left v w hv hw)
    (fun u hu w hw => right u w hu hw)
    (fun u hu v hv x hx w hw => assoc u v x w hu hv hx hw)
    (fun u hu w hw => monk u w hu hw) u hu w hw m r

private lemma listSum_mul {α : Type} (l : List α) (a : Int) (f : α → Int) :
    listSumInt l (fun p => a * f p) = a * listSumInt l f := by
  induction l with
  | nil => simp [listSumInt]
  | cons p l ih => simp [listSumInt, ih, mul_add]

private lemma sum_words_zero {α β : Type} (s : Finset α) (l : List (Int × β))
    (f : α → β → Int) (h : ∀ b, ∑ a ∈ s, f a b = 0) :
    (∑ a ∈ s, listSumInt l (fun p => p.1 * f a p.2)) = 0 := by
  induction l with
  | nil => simp [listSumInt]
  | cons p l ih =>
    simp only [listSumInt, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, ih, add_zero]

private lemma independence {n : Nat} (basis : List (Fin n → Fin n)) (nd : noDupPerm n basis)
    (m : Nat) (coeff : (Fin n → Fin n) → Int)
    (zero : ∀ r : Fin m → Fin (n - 1), listSumInt basis (fun v => coeff v * T_perm n v m r) = 0)
    (v : Fin n → Fin n) (hv : memPerm n v basis)
    (words : List (Int × (Fin m → Fin (n - 1))))
    (dual : ∀ u, memPerm n u basis →
      listSumInt words (fun p => p.1 * T_perm n u m p.2) = deltaPerm n v u) :
    coeff v = 0 := by
  classical
  simp only [mem_eq, ← List.mem_toFinset, listSum_eq (nodup_eq.mp nd)] at zero hv dual
  rw [← sum_delta basis.toFinset hv coeff]
  calc
    (∑ u ∈ basis.toFinset, deltaPerm n v u * coeff u) =
        ∑ u ∈ basis.toFinset, listSumInt words (fun p => p.1 * (coeff u * T_perm n u m p.2)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [mul_comm (deltaPerm n v u), ← dual u hu, ← listSum_mul]
      exact congrArg (listSumInt words) (funext fun p => (mul_left_comm p.1 (coeff u) _).symm)
    _ = 0 := sum_words_zero basis.toFinset words _ zero

private lemma all_mem3 {p : (Fin 3 → Fin 3) → Bool}
    (h : basis3.all p = true) {u : Fin 3 → Fin 3} (hu : memPerm 3 u basis3) :
    p u = true :=
  List.all_eq_true.mp h u (mem_eq.mp hu)

private lemma nodup3 : noDupPerm 3 basis3 := by
  simp only [basis3, noDupPerm, memPerm]
  decide

private lemma closed3 : ∀ u, memPerm 3 u basis3 → ∀ a b : Fin 3, a.val < b.val →
    memPerm 3 (compSwap u a b) basis3 := by
  have check : basis3.all (fun u => finAll 3 (fun a => finAll 3 (fun b =>
      if a.val < b.val then basis3.any (permEqB 3 (compSwap u a b)) else true))) = true := by
    decide
  intro u hu a b hab
  have h := all_true.mp (all_true.mp (all_mem3 check hu) a) b
  rw [if_pos hab] at h
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp h
  rw [perm_true.mp he]
  exact mem_eq.mpr hv

private lemma units3 (u w : Fin 3 → Fin 3) (hu : memPerm 3 u basis3) (hw : memPerm 3 w basis3) :
    cFl3 (idPerm 3) u w = deltaPerm 3 u w ∧ cFl3 u (idPerm 3) w = deltaPerm 3 u w := by
  have check : basis3.all (fun u => basis3.all (fun w =>
    decide (cFl3 (idPerm 3) u w = deltaPerm 3 u w ∧ cFl3 u (idPerm 3) w = deltaPerm 3 u w))) = true := by
    decide
  exact of_decide_eq_true (all_mem3 (all_mem3 check hu) hw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma assoc3 (u v x w : Fin 3 → Fin 3)
    (hu : memPerm 3 u basis3) (hv : memPerm 3 v basis3)
    (hx : memPerm 3 x basis3) (hw : memPerm 3 w basis3) :
    listSumInt basis3 (fun y => cFl3 u v y * cFl3 y x w) =
      listSumInt basis3 (fun y => cFl3 v x y * cFl3 u y w) := by
  have check : basis3.all (fun u => basis3.all (fun v => basis3.all (fun x => basis3.all (fun w =>
    decide (listSumInt basis3 (fun y => cFl3 u v y * cFl3 y x w) =
      listSumInt basis3 (fun y => cFl3 v x y * cFl3 u y w)))))) = true := by
    decide
  exact of_decide_eq_true (all_mem3 (all_mem3 (all_mem3 (all_mem3 check hu) hv) hx) hw)

private lemma monk3 (u w : Fin 3 → Fin 3) (hu : memPerm 3 u basis3) (hw : memPerm 3 w basis3)
    (q : Fin 2) : cFl3 u (simple q) w = T_skew 3 u w 1 (fun _ => q) := by
  have check : basis3.all (fun u => basis3.all (fun w => finAll 2 (fun q =>
    decide (cFl3 u (simple q) w = T_skew 3 u w 1 (fun _ => q))))) = true := by
    decide
  exact of_decide_eq_true (all_true.mp (all_mem3 (all_mem3 check hu) hw) q)

private lemma expansion3 :
    ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 → ∀ (m : Nat) (r : Fin m → Fin 2),
      T_skew 3 u w m r = listSumInt basis3 (fun v => cFl3 u v w * T_perm 3 v m r) :=
  expansion_list basis3 cFl3 nodup3 (Or.inl (by decide)) closed3
    (fun u w hu hw => (units3 u w hu hw).1) (fun u w hu hw => (units3 u w hu hw).2) assoc3 monk3

private lemma isolate3 {m : Nat} (r : Fin m → Fin 2) (v : Fin 3 → Fin 3)
    (hv : memPerm 3 v basis3)
    (check : basis3.all (fun u => decide (T_perm 3 u m r = deltaPerm 3 v u)) = true)
    (coeff : (Fin 3 → Fin 3) → Int)
    (zero : ∀ r : Fin m → Fin 2, listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0) :
    coeff v = 0 := by
  apply independence basis3 nodup3 m coeff zero v hv [(1, r)]
  intro u hu
  have h : T_perm 3 u m r = deltaPerm 3 v u := of_decide_eq_true (all_mem3 check hu)
  simpa [listSumInt] using h

private lemma independence3 (m : Nat) (coeff : (Fin 3 → Fin 3) → Int)
    (zero : ∀ r : Fin m → Fin 2, listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0)
    (v : Fin 3 → Fin 3) (hv : memPerm 3 v basis3) (hm : invCount 3 v = m) : coeff v = 0 := by
  have cases_v : v = p123 ∨ v = p213 ∨ v = p132 ∨ v = p312 ∨ v = p231 ∨ v = p321 := by
    simpa [basis3] using mem_eq.mp hv
  rcases cases_v with rfl | rfl | rfl | rfl | rfl | rfl <;> subst m
  · exact isolate3 (m := 0) Fin.elim0 p123 hv (by decide) coeff zero
  · exact isolate3 (m := 1) (fun _ => 0) p213 hv (by decide) coeff zero
  · exact isolate3 (m := 1) (fun _ => 1) p132 hv (by decide) coeff zero
  · exact isolate3 (m := 2) (fun _ => 0) p312 hv (by decide) coeff zero
  · exact isolate3 (m := 2) (fun _ => 1) p231 hv (by decide) coeff zero
  · exact isolate3 (m := 3) (fun i => if i.val = 1 then 1 else 0) p321 hv (by decide) coeff zero

end OMA.S_mo_313951.Proof

open OMA.S_mo_313951 OMA.S_mo_313951.Proof

theorem OMA.solution : type_of% @OMA.S_mo_313951.main := by
  refine ⟨⟨roots_add, roots_sum⟩, iter_delta, ?_, ⟨expansion3, independence3⟩⟩
  intro n basis c nd hid closed left right assoc monk
  refine ⟨expansion_list basis c nd hid closed left right assoc monk, ?_⟩
  intro m coeff zero dual v hv hm
  obtain ⟨words, hw⟩ := dual v hv hm
  exact independence basis nd m coeff zero v hv words hw
