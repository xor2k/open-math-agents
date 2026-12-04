import OMAStatements.S_oeis_a233332
open OMA.S_oeis_a233332
open Finset

lemma a233_le_sum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons, List.sum_cons] at *
    rcases h with rfl | h
    · omega
    · specialize ih h
      omega

lemma a233_split (n : ℕ) (p q r s : List ℕ) (x y : ℕ)
    (hp : ∀ a ∈ p, a < n) (hq : ∀ a ∈ q, a < n)
    (hx : n ≤ x) (hy : n ≤ y)
    (h : p ++ x :: r = q ++ y :: s) : p = q ∧ r = s := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp_all
    | cons b q =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hq b (by simp)
      omega
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hp a (by simp)
      omega
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e, f⟩ := ih q (fun z hz => hp z (by simp [hz]))
        (fun z hz => hq z (by simp [hz])) h.2
      simp [h.1, e, f]

abbrev a233_splits (d : ℕ) :=
  Σ x : Fin (d+1), Composition x.val × (Σ y : Fin (d-x.val+1), Composition y.val)

lemma a233_bad_card (n d : ℕ) (hn : 0 < n) (hd : d < n) :
    Fintype.card {c : Composition (n+d) // ∃ j ∈ c.blocks, n ≤ j} =
      ∑ x : Fin (d+1), 2^(x.val-1) * (∑ y : Fin (d-x.val+1), 2^(y.val-1)) := by
  classical
  let f (z : a233_splits d) : {c : Composition (n+d) // ∃ j ∈ c.blocks, n ≤ j} := by
    rcases z with ⟨x, p, y, q⟩
    have hx := x.isLt
    have hy := y.isLt
    let j := n+d-x.val-y.val
    have hj : n ≤ j := by dsimp [j]; omega
    refine ⟨⟨p.blocks ++ j :: q.blocks, ?_, ?_⟩, j, by simp, hj⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · exact p.blocks_pos ha
      · omega
      · exact q.blocks_pos ha
    · simp [p.blocks_sum, q.blocks_sum]
      dsimp [j]
      omega
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, p, y, r⟩ ⟨u, q, v, s⟩ e
      have he := congrArg (fun c : {c : Composition (n+d) // ∃ j ∈ c.blocks, n ≤ j} =>
        c.val.blocks) e
      change p.blocks ++ (n+d-x.val-y.val) :: r.blocks =
        q.blocks ++ (n+d-u.val-v.val) :: s.blocks at he
      have hx := x.isLt
      have hy := y.isLt
      have hu := u.isLt
      have hv := v.isLt
      obtain ⟨ep, er⟩ := a233_split n _ _ _ _ _ _
        (fun a ha => by have h := a233_le_sum ha; rw [p.blocks_sum] at h; omega)
        (fun a ha => by have h := a233_le_sum ha; rw [q.blocks_sum] at h; omega)
        (by omega) (by omega) he
      have ex : x = u := Fin.ext (by
        have h := congrArg List.sum ep
        rwa [p.blocks_sum, q.blocks_sum] at h)
      subst u
      have ey : y = v := Fin.ext (by
        have h := congrArg List.sum er
        rwa [r.blocks_sum, s.blocks_sum] at h)
      subst v
      have e1 : p = q := by cases p; cases q; congr
      have e2 : r = s := by cases r; cases s; congr
      subst q
      subst s
      rfl
    · rintro ⟨c, j, hj, hjn⟩
      obtain ⟨p, q, e⟩ := List.append_of_mem hj
      have hs := c.blocks_sum
      rw [e, List.sum_append, List.sum_cons] at hs
      let x : Fin (d+1) := ⟨p.sum, by omega⟩
      let y : Fin (d-x.val+1) := ⟨q.sum, by dsimp [x]; omega⟩
      have hp : ∀ {i}, i ∈ p → 0 < i := by
        intro i hi
        apply c.blocks_pos
        simp [e, hi]
      have hq : ∀ {i}, i ∈ q → 0 < i := by
        intro i hi
        apply c.blocks_pos
        simp [e, hi]
      refine ⟨⟨x, ⟨p, hp, rfl⟩, y, ⟨q, hq, rfl⟩⟩, Subtype.ext ?_⟩
      have he : n+d-x.val-y.val = j := by dsimp [x,y]; omega
      have hb : (f ⟨x, ⟨p, hp, rfl⟩, y, ⟨q, hq, rfl⟩⟩).val.blocks = c.blocks := by
        change p ++ (n+d-x.val-y.val) :: q = c.blocks
        rw [he, e]
      generalize (f ⟨x, ⟨p, hp, rfl⟩, y, ⟨q, hq, rfl⟩⟩).val = b at *
      cases b
      cases c
      congr
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
  change Fintype.card (Σ x : Fin (d+1), Composition x.val ×
    (Σ y : Fin (d-x.val+1), Composition y.val)) = _
  simp [Fintype.card_sigma, composition_card]

lemma a233_cumulative (d : ℕ) : (∑ x : Fin (d+1), 2^(x.val-1) : ℕ) = 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp [pow_succ, ih, Nat.mul_two]

lemma a233_bad_dvd (n d : ℕ) (hn : 0 < n) (hd : d < n) :
    2^(d-1) ∣ Fintype.card {c : Composition (n+d) // ∃ j ∈ c.blocks, n ≤ j} := by
  classical
  rw [a233_bad_card n d hn hd]
  simp only [a233_cumulative]
  apply Finset.dvd_sum
  intro x hx
  rw [← pow_add]
  apply pow_dvd_pow
  have := x.isLt
  omega

lemma a233_good (n a : ℕ) :
    angleWays n (a : ℤ) =
     (Finset.univ.filter fun c : Composition a =>
        c.blocks.all fun part => decide (part ≤ n - 1)).card := by
  simp [angleWays]

lemma a233_small (n a : ℕ) (h : a < n) :
    angleWays n (a : ℤ) = 2^(a-1) := by
  rw [a233_good]
  have he : (Finset.univ.filter fun c : Composition a =>
        c.blocks.all fun part => decide (part ≤ n - 1)) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      List.all_eq_true, decide_eq_true_eq]
    intro x hx
    have hh := a233_le_sum hx
    rw [c.blocks_sum] at hh
    omega
  rw [he, Finset.card_univ, composition_card]

lemma a233_partition (n d : ℕ) (hn : 0 < n) :
    angleWays n ((n+d : ℕ) : ℤ) +
      Fintype.card {c : Composition (n+d) // ∃ j ∈ c.blocks, n ≤ j} =
      2^(n+d-1) := by
  classical
  rw [a233_good, Fintype.card_subtype]
  let p (c : Composition (n+d)) : Prop :=
    c.blocks.all fun part => decide (part ≤ n - 1)
  have he : (Finset.univ.filter fun c : Composition (n+d) => ¬ p c) =
      Finset.univ.filter (fun c => ∃ j ∈ c.blocks, n ≤ j) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p,
      List.all_eq_true, decide_eq_true_eq, not_forall, not_le]
    constructor
    · rintro ⟨j, hj, hj'⟩
      exact ⟨j, hj, by omega⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨j, hj, by omega⟩
  change (Finset.univ.filter p).card + _ = _
  have hu : Finset.univ.filter p ∪ (Finset.univ.filter fun c => ¬ p c) = Finset.univ := by
    ext x
    by_cases h : p x <;> simp [h]
  have hdis : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun c => ¬ p c) := by
    rw [Finset.disjoint_left]
    simp
  rw [← he, ← Finset.card_union_of_disjoint hdis, hu, Finset.card_univ, composition_card]

lemma a233_at_n (n : ℕ) (hn : 0 < n) :
    angleWays n (n : ℤ) + 1 = 2^(n-1) := by
  have hb := a233_bad_card n 0 hn hn
  have hh := a233_partition n 0 hn
  simp at hb
  simpa [hb] using hh

lemma a233_large (n d : ℕ) (hn : 0 < n) (hd : d < n) :
    2^(d-1) ∣ angleWays n ((n+d : ℕ) : ℤ) := by
  have hh := a233_partition n d hn
  have hb := a233_bad_dvd n d hn hd
  have ht : 2^(d-1) ∣ (2:ℕ)^(n+d-1) := pow_dvd_pow _ (by omega)
  rw [← hh] at ht
  exact (Nat.dvd_add_iff_left hb).2 ht

def a233_weight (n : ℕ) (x y z w : ℤ) : ℕ :=
  angleWays n x * angleWays n y * angleWays n z * angleWays n w

def a233_bulk (n : ℕ) (x y z w : ℤ) : ℕ :=
  if x < n ∧ y < n ∧ z < n ∧ w < n then a233_weight n x y z w else 0

def a233_left (n : ℕ) (x y z w : ℤ) : ℕ :=
  if ((n ≤ x ∧ y < n) ∨ (n ≤ y ∧ x < n)) ∧ z < n ∧ w < n
  then a233_weight n x y z w else 0

def a233_exp (n : ℕ) (x : ℤ) : ℕ :=
  if x < n then x.toNat - 1 else x.toNat - n - 1

lemma a233_angle_dvd (n : ℕ) (hn : 0 < n) (x : ℤ) (hx : x < 2*(n : ℤ)) :
    2^(a233_exp n x) ∣ angleWays n x := by
  by_cases h : x < 0
  · simp [angleWays, h]
  have he : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  by_cases hh : x < n
  · rw [a233_exp, if_pos hh, ← he, a233_small _ _ (by omega)]
    simp [max_eq_left (show 0 ≤ x by omega)]
  · have ee : ((n + (x.toNat - n) : ℕ) : ℤ) = x := by omega
    simpa [a233_exp, hh, ee] using a233_large n (x.toNat-n) hn (by omega)

lemma a233_weight_dvd (n : ℕ) (hn : 0 < n) (x y z w : ℤ)
    (hx : x < 2*(n : ℤ)) (hy : y < 2*(n : ℤ))
    (hz : z < 2*(n : ℤ)) (hw : w < 2*(n : ℤ)) :
    2^(a233_exp n x + a233_exp n y + a233_exp n z + a233_exp n w)
       ∣ a233_weight n x y z w := by
  simp only [pow_add, a233_weight]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (a233_angle_dvd n hn x hx)
    (a233_angle_dvd n hn y hy)) (a233_angle_dvd n hn z hz)) (a233_angle_dvd n hn w hw)

lemma a233_weight_neg (n : ℕ) (x y z w : ℤ)
    (h : ¬ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w)) :
    a233_weight n x y z w = 0 := by
  have hh : x < 0 ∨ y < 0 ∨ z < 0 ∨ w < 0 := by omega
  rcases hh with hh | hh | hh | hh <;> simp [a233_weight, angleWays, hh]

lemma a233_bulk_dvd (n : ℕ) (hn : 3 ≤ n) (x y z w : ℤ)
    (hs : x+y+z+w = 2*(n : ℤ)) :
    2^(n-3) ∣ a233_bulk n x y z w := by
  unfold a233_bulk
  split_ifs with h
  · by_cases hh : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w
    · obtain ⟨hx,hy,hz,hw⟩ := h
      apply dvd_trans (pow_dvd_pow _ ?_) (a233_weight_dvd n (by omega) x y z w
        (by omega) (by omega) (by omega) (by omega))
      simp only [a233_exp, hx, hy, hz, hw, if_true]
      omega
    · rw [a233_weight_neg n x y z w hh]
      exact dvd_zero _
  · exact dvd_zero _

lemma a233_left_dvd (n : ℕ) (hn : 3 ≤ n) (x y z w : ℤ)
    (hs : x+y+z+w = 2*(n : ℤ))
    (hx : x < 2*(n : ℤ)) (hy : y < 2*(n : ℤ))
    (hz : z < 2*(n : ℤ)) (hw : w < 2*(n : ℤ)) :
    2^(n-3) ∣ 2 * a233_left n x y z w := by
  unfold a233_left
  split_ifs with h
  · by_cases hh : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w
    · have hD := mul_dvd_mul (dvd_refl (2:ℕ))
        (a233_weight_dvd n (by omega) x y z w hx hy hz hw)
      rw [← pow_succ'] at hD
      refine dvd_trans (pow_dvd_pow _ ?_) hD
      rcases h with ⟨⟨h1,h2⟩ | ⟨h1,h2⟩, h3,h4⟩
      · simp only [a233_exp, not_lt.mpr h1, h2, h3, h4, if_true, if_false]
        omega
      · simp only [a233_exp, not_lt.mpr h1, h2, h3, h4, if_true, if_false]
        omega
    · simp [a233_weight_neg n x y z w hh]
  · simp

lemma a233_decompose (n : ℕ) (hn : 3 ≤ n) (x y z w : ℤ)
    (hs : x+y+z+w = 2*(n : ℤ))
    (hxy : x+y < 2*(n : ℤ)) (hyz : y+z < 2*(n : ℤ))
    (hzw : z+w < 2*(n : ℤ)) (hwx : w+x < 2*(n : ℤ)) :
    a233_weight n x y z w =
      a233_bulk n x y z w + a233_left n x y z w + a233_left n z w x y +
        (if x = n ∧ z = n ∧ y = 0 ∧ w = 0 then angleWays n (n : ℤ)^2 else 0) +
        (if y = n ∧ w = n ∧ x = 0 ∧ z = 0 then angleWays n (n : ℤ)^2 else 0) := by
  have hr : a233_weight n z w x y = a233_weight n x y z w := by
    unfold a233_weight
    ring
  have h0 : angleWays n 0 = 1 := by
    simpa using a233_small n 0 (by omega)
  by_cases he : x = n ∧ z = n ∧ y = 0 ∧ w = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    simp [a233_weight, a233_bulk, a233_left, h0, pow_two,
      show (0:ℤ) ≠ n by omega]
  by_cases ho : y = n ∧ w = n ∧ x = 0 ∧ z = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := ho
    simp [a233_weight, a233_bulk, a233_left, h0, pow_two,
      show (0:ℤ) ≠ n by omega]
  simp only [he, ho, if_false, add_zero, a233_bulk, a233_left, hr]
  by_cases hh : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w
  · by_cases hx : x < n <;> by_cases hy : y < n <;> by_cases hz : z < n <;>
      by_cases hw : w < n <;>
      simp [hx, hy, hz, hw, show ((n:ℤ) ≤ x) ↔ ¬ x < n by omega,
        show ((n:ℤ) ≤ y) ↔ ¬ y < n by omega,
        show ((n:ℤ) ≤ z) ↔ ¬ z < n by omega,
        show ((n:ℤ) ≤ w) ↔ ¬ w < n by omega] <;> omega
  · simp [a233_weight_neg n x y z w hh]

abbrev a233_core (b : ℕ) := ((Fin b × Fin b) × Fin b) × Fin b

def a233_code (b : ℕ) : a233_core b ≃ Fin (b^4) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl (Fin b))).trans finProdFinEquiv).prodCongr
    (Equiv.refl (Fin b))).trans (finProdFinEquiv.trans (finCongr (by ring)))

lemma a233_code_val (b : ℕ) (u : a233_core b) :
    (a233_code b u).val = u.2.val + b * (u.1.2.val + b * (u.1.1.2.val + b * u.1.1.1.val)) := by
  simp [a233_code, finProdFinEquiv_apply_val]

def a233_x (_n k : ℕ) {b : ℕ} (u : a233_core b) : ℤ :=
  (k : ℤ) + u.2.val - u.1.1.1.val

def a233_y (n k : ℕ) {b : ℕ} (u : a233_core b) : ℤ :=
  (n : ℤ) - k + u.1.1.1.val - u.1.1.2.val

def a233_z (_n k : ℕ) {b : ℕ} (u : a233_core b) : ℤ :=
  (k : ℤ) + u.1.1.2.val - u.1.2.val

def a233_w (n k : ℕ) {b : ℕ} (u : a233_core b) : ℤ :=
  (n : ℤ) - k + u.1.2.val - u.2.val

lemma a233_digits (n : ℕ) (hn : 3 ≤ n) (u : a233_core (n-1)) :
    let m := (a233_code (n-1) u).val
    coreParameter n m 0 = 1 + u.1.1.1.val ∧
    coreParameter n m 1 = 1 + u.1.1.2.val ∧
    coreParameter n m 2 = 1 + u.1.2.val ∧
    coreParameter n m 3 = 1 + u.2.val := by
  dsimp only
  have hb : 0 < n-1 := by omega
  have hdiv (a : Fin (n-1)) (c : ℕ) : (a.val + (n-1)*c)/(n-1) = c := by
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt a.isLt, zero_add]
  have hmod (a : Fin (n-1)) (c : ℕ) : (a.val + (n-1)*c)%(n-1) = a.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  simp only [coreParameter, a233_code_val]
  have e0 : 3 - (0 : Fin 4).val = 3 := by decide
  have e1 : 3 - (1 : Fin 4).val = 2 := by decide
  have e2 : 3 - (2 : Fin 4).val = 1 := by decide
  have e3 : 3 - (3 : Fin 4).val = 0 := by decide
  simp only [e0, e1, e2, e3, pow_zero, pow_one, Nat.div_one]
  rw [show (n-1)^3 = (n-1)*(n-1)*(n-1) by ring, pow_two]
  simp only [← Nat.div_div_eq_div_mul, hdiv, hmod, Nat.mod_eq_of_lt u.1.1.1.isLt, and_self]

lemma a233_reindex (n k : ℕ) (hn : 3 ≤ n) :
    coronaCount n k = ∑ u : a233_core (n-1),
      a233_weight n (a233_x n k u) (a233_y n k u) (a233_z n k u) (a233_w n k u) := by
  unfold coronaCount
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (a233_code (n-1)).sum_comp]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨h0,h1,h2,h3⟩ := a233_digits n hn u
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change angleWays n (availableAngle n k _ 0) *
    (angleWays n (availableAngle n k _ 1) *
      (angleWays n (availableAngle n k _ 2) * angleWays n (availableAngle n k _ 3))) = _
  have ep0 : ((0:Fin 4)-1) = 3 := by decide
  have ep1 : ((1:Fin 4)-1) = 0 := by decide
  have ep2 : ((2:Fin 4)-1) = 1 := by decide
  have ep3 : ((3:Fin 4)-1) = 2 := by decide
  have e0 : Even ((0:Fin 4).val) := by decide
  have e1 : ¬ Even ((1:Fin 4).val) := by decide
  have e2 : Even ((2:Fin 4).val) := by decide
  have e3 : ¬ Even ((3:Fin 4).val) := by decide
  simp only [availableAngle, ep0, ep1, ep2, ep3, e0, e1, e2, e3, if_true, if_false,
    h0,h1,h2,h3, Nat.cast_add, Nat.cast_one, a233_weight, a233_x, a233_y, a233_z, a233_w]
  ring_nf

def a233_rot (b : ℕ) : a233_core b ≃ a233_core b where
  toFun u := (((u.1.2, u.2), u.1.1.1), u.1.1.2)
  invFun u := (((u.1.2, u.2), u.1.1.1), u.1.1.2)
  left_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl

def a233_flip (b : ℕ) : a233_core b ≃ a233_core b where
  toFun u := (((u.1.1.2, u.1.1.1), u.2), u.1.2)
  invFun u := (((u.1.1.2, u.1.1.1), u.2), u.1.2)
  left_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl

abbrev a233_pattern (b t : ℕ) (u : a233_core b) : Prop :=
  u.1.1.1.val = u.1.2.val ∧ u.1.1.2.val = u.2.val ∧
  u.1.1.2.val = u.1.1.1.val + t

lemma a233_count (b t : ℕ) (ht : t ≤ b) :
    (∑ u : a233_core b, if a233_pattern b t u then 1 else 0 : ℕ) = b-t := by
  rw [← Finset.sum_filter]
  symm
  let f (i : Fin (b-t)) : a233_core b :=
    let a : Fin b := ⟨i.val, by have := i.isLt; omega⟩
    let d : Fin b := ⟨i.val+t, by have := i.isLt; omega⟩
    (((a,d),a),d)
  calc
    b-t = ∑ _ : Fin (b-t), (1:ℕ) := by simp
    _ = ∑ _u ∈ Finset.univ.filter (a233_pattern b t), (1:ℕ) := by
      apply Finset.sum_bij (fun i _ => f i)
      · intro i hi
        simp [f, a233_pattern]
      · intro i hi j hj e
        exact Fin.ext (congrArg (fun u : a233_core b => u.1.1.1.val) e)
      · rintro ⟨⟨⟨a,d⟩,c⟩,e⟩ hu
        have h : a.val = c.val ∧ d.val = e.val ∧ d.val = a.val+t := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, a233_pattern] using hu
        let i : Fin (b-t) := ⟨a.val, by have := d.isLt; omega⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        have h1 : (⟨i.val, by have := i.isLt; omega⟩ : Fin b) = a := Fin.ext rfl
        have h2 : (⟨i.val+t, by have := i.isLt; omega⟩ : Fin b) = d := Fin.ext h.2.2.symm
        have h3 : a = c := Fin.ext h.1
        have h4 : d = e := Fin.ext h.2.1
        simp [f, h1, h2, h3, h4]
      · intros
        rfl

lemma a233_bounds (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n/2)
    (u : a233_core (n-1)) :
    let x := a233_x n k u
    let y := a233_y n k u
    let z := a233_z n k u
    let w := a233_w n k u
    x+y+z+w = 2*(n : ℤ) ∧
    x+y < 2*(n : ℤ) ∧ y+z < 2*(n : ℤ) ∧ z+w < 2*(n : ℤ) ∧ w+x < 2*(n : ℤ) ∧
    x < 2*(n : ℤ) ∧ y < 2*(n : ℤ) ∧ z < 2*(n : ℤ) ∧ w < 2*(n : ℤ) := by
  have ha := u.1.1.1.isLt
  have hb := u.1.1.2.isLt
  have hc := u.1.2.isLt
  have hd := u.2.isLt
  simp only [a233_x, a233_y, a233_z, a233_w]
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233332.main := by
  intro n k hn hk hkn
  let b := n-1
  let v := angleWays n (n : ℤ)
  let X (u : a233_core b) := a233_x n k u
  let Y (u : a233_core b) := a233_y n k u
  let Z (u : a233_core b) := a233_z n k u
  let W (u : a233_core b) := a233_w n k u
  let B (u : a233_core b) := a233_bulk n (X u) (Y u) (Z u) (W u)
  let L (u : a233_core b) := a233_left n (X u) (Y u) (Z u) (W u)
  let P (u : a233_core b) : ℕ := if a233_pattern b (n-k) u then 1 else 0
  let Q (u : a233_core b) : ℕ := if a233_pattern b k (a233_flip b u) then 1 else 0
  have hp : (∑ u, P u) = b-(n-k) := a233_count b (n-k) (by dsimp [b]; omega)
  have hq : (∑ u, Q u) = b-k := by
    exact ((a233_flip b).sum_comp (fun u => if a233_pattern b k u then (1:ℕ) else 0)).trans
      (a233_count b k (by dsimp [b]; omega))
  have hparts (u : a233_core b) :
      a233_weight n (X u) (Y u) (Z u) (W u) =
      B u + L u + L (a233_rot b u) + v^2 * P u + v^2 * Q u := by
    obtain ⟨hs,hxy,hyz,hzw,hwx,_,_,_,_⟩ := a233_bounds n k hn hk hkn u
    have he : a233_pattern b (n-k) u ↔
        X u = n ∧ Z u = n ∧ Y u = 0 ∧ W u = 0 := by
      simp only [a233_pattern, X, Y, Z, W, a233_x, a233_y, a233_z, a233_w]
      omega
    have ho : a233_pattern b k (a233_flip b u) ↔
        Y u = n ∧ W u = n ∧ X u = 0 ∧ Z u = 0 := by
      simp only [a233_pattern, X, Y, Z, W, a233_x, a233_y, a233_z, a233_w,
        a233_flip, Equiv.coe_fn_mk]
      omega
    change a233_weight n (X u) (Y u) (Z u) (W u) =
      B u + L u + a233_left n (Z u) (W u) (X u) (Y u) + v^2 * P u + v^2 * Q u
    simpa only [B, L, P, Q, v, he, ho, mul_ite, mul_one, mul_zero] using
      a233_decompose n hn (X u) (Y u) (Z u) (W u) hs hxy hyz hzw hwx
  have htotal : coronaCount n k = (∑ u, B u) + 2*(∑ u, L u) + v^2*(n-2) := by
    rw [a233_reindex n k hn]
    change (∑ u : a233_core b, a233_weight n (X u) (Y u) (Z u) (W u)) = _
    simp only [hparts, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp, hp, hq]
    have h : b-(n-k)+(b-k) = n-2 := by dsimp [b]; omega
    rw [← h]
    ring
  let M := 2^(n-3)
  have hB : M ∣ ∑ u, B u := by
    apply Finset.dvd_sum
    intro u hu
    exact a233_bulk_dvd n hn _ _ _ _ (a233_bounds n k hn hk hkn u).1
  have hL : M ∣ 2*(∑ u, L u) := by
    rw [Finset.mul_sum]
    apply Finset.dvd_sum
    intro u hu
    obtain ⟨hs,_,_,_,_,hx,hy,hz,hw⟩ := a233_bounds n k hn hk hkn u
    exact a233_left_dvd n hn _ _ _ _ hs hx hy hz hw
  have hzero : (↑((∑ u, B u) + 2*(∑ u, L u)) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add hB hL)
  have hV : (v : ZMod M) + 1 = 0 := by
    have hh := congrArg (fun t : ℕ => (t : ZMod M)) (a233_at_n n (by omega))
    rw [Nat.cast_add, Nat.cast_one] at hh
    exact hh.trans ((ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow _ (by omega)))
  have hv : (v : ZMod M) = -1 := by
    calc
      (v : ZMod M) = ((v : ZMod M)+1)-1 := by ring
      _ = -1 := by simp [hV]
  apply (ZMod.natCast_eq_natCast_iff _ _ M).1
  rw [htotal, Nat.cast_add, hzero, zero_add, Nat.cast_mul, Nat.cast_pow, hv]
  ring
