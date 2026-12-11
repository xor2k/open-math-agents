import OMAStatements.S_mo_449694

open scoped ENNReal BigOperators

namespace OMA.CanonicalPath

open OMA.S_mo_449694

private theorem sumEdges {S A : Type*} [DecidableEq S] [AddCommMonoid A]
    (l : List S) (h : l.Nodup) (g : S → A) :
    (l.map g).sum = ∑ e ∈ l.toFinset, g e := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.nodup_cons] at h
    simp [ih h.2, Finset.sum_insert, h.1]

private theorem telescope {S : Type*} (f : S → ℝ) (l : List (S × S))
    (x y : S) (h : IsPath x y l) :
    (l.map (fun e => f e.1 - f e.2)).sum = f x - f y := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst x
    simp
  | cons e l ih =>
    rcases e with ⟨u, v⟩
    change u = x ∧ IsPath v y l at h
    simp only [List.map_cons, List.sum_cons, ih v h.2, h.1]
    ring

open Classical in
private theorem pathBound {S : Type*} (w : S × S → ENNReal)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤) (f : S → ℝ)
    (l : List (S × S)) (x y : S) (hp : IsPath x y l) (hn : l.Nodup) :
    ENNReal.ofReal ((f x - f y)^2) ≤
      ∑' e : S × S, if e ∈ l then
        pathWeight w l * (ENNReal.ofReal ((f e.1 - f e.2)^2) / w e) else 0 := by
  classical
  let d : S × S → ℝ := fun e => f e.1 - f e.2
  let r : S × S → ℝ := fun e => (w e).toReal
  let g : S × S → ℝ := fun e => d e ^ 2 / r e
  have hr (e) : 0 < r e := ENNReal.toReal_pos (hw e).1.ne' (hw e).2
  have hg (e) : 0 ≤ g e := div_nonneg (sq_nonneg _) (hr e).le
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := d) (f := r) (g := g) l.toFinset
    (fun e _ => (hr e).le) (fun e _ => hg e) (fun e _ => by
      dsimp [g]
      rw [mul_div_cancel₀ _ (hr e).ne'])
  rw [← sumEdges l hn d, telescope f l x y hp] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun e _ => (hr e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => (hr e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => hg e)] at he
  simp_rw [show ∀ e, ENNReal.ofReal (r e) = w e from
    fun e => ENNReal.ofReal_toReal (hw e).2] at he
  rw [← sumEdges l hn w, ← pathWeight, Finset.mul_sum] at he
  refine he.trans (le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum l.toFinset))
  apply Finset.sum_congr rfl
  intro e hm
  simp only [List.mem_toFinset] at hm
  rw [if_pos hm]
  congr 1
  dsimp [g]
  rw [ENNReal.ofReal_div_of_pos (hr e), ENNReal.ofReal_toReal (hw e).2]

private theorem canonical {S : Type} (π : S → ENNReal) (c : S × S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hp : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hc : ∀ e, weightedCongestion π γ w e ≤ C * w e * c e)
    (f : S → ℝ) : varianceSum π f ≤ C * dirichletSum c f := by
  classical
  let d : S × S → ENNReal := fun e => ENNReal.ofReal ((f e.1 - f e.2)^2)
  let a : (S × S) → (S × S) → ENNReal := fun p e =>
    if e ∈ γ p.1 p.2 then π p.1 * π p.2 * pathWeight w (γ p.1 p.2) else 0
  let b : S × S → ENNReal := fun e => d e / w e
  have step (p : S × S) : π p.1 * π p.2 * d p ≤ ∑' e, a p e * b e := by
    refine (mul_le_mul_right (pathBound w hw f _ _ _ (hp p.1 p.2).1
      (hp p.1 p.2).2) (π p.1 * π p.2)).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro e
    by_cases h : e ∈ γ p.1 p.2 <;> simp [a, b, d, h, mul_assoc]
  have hcong (e) : (∑' p, a p e) = weightedCongestion π γ w e := by
    exact ENNReal.tsum_prod (f := fun x y => a (x, y) e)
  unfold varianceSum dirichletSum
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum step).trans ?_
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro e
  rw [ENNReal.tsum_mul_right, hcong]
  refine (mul_le_mul_left (hc e) (b e)).trans (le_of_eq ?_)
  change C * w e * c e * (d e / w e) = C * (c e * d e)
  calc
    _ = C * (c e * (d e / w e * w e)) := by ac_rfl
    _ = _ := by rw [ENNReal.div_mul_cancel (hw e).1.ne' (hw e).2]

private theorem appendPath {S : Type*} (l : List (S × S)) (x y z : S)
    (h : IsPath x y l) : IsPath x z (l ++ [(y, z)]) := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst x
    simp [IsPath]
  | cons e l ih =>
    rcases e with ⟨u, v⟩
    exact ⟨h.1, ih v h.2⟩

private theorem upPath (x n : ℕ) :
    IsPath x (x + n) ((List.range n).map fun i => (x + i, x + i + 1)) := by
  induction n with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    exact appendPath _ x (x + n) (x + n + 1) ih

private theorem downPath (x n : ℕ) (h : n ≤ x) :
    IsPath x (x - n) ((List.range n).map fun i => (x - i, x - i - 1)) := by
  induction n with
  | zero => simp [IsPath]
  | succ n ih =>
    have he : x - n - 1 = x - (n + 1) := by omega
    simpa [List.range_succ, he] using appendPath _ x (x - n) (x - n - 1) (ih (by omega))

private theorem geoPath (x y : ℕ) : IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split_ifs with h
  · constructor
    · simpa [Nat.add_sub_of_le h] using upPath x (y - x)
    · apply (List.nodup_map_iff_inj_on List.nodup_range).2
      intro i _ j _ he
      have := congrArg Prod.fst he
      dsimp at this
      omega
  · constructor
    · have he : x - (x - y) = y := by omega
      simpa [he] using downPath x (x - y) (by omega)
    · apply (List.nodup_map_iff_inj_on List.nodup_range).2
      intro i hi j hj he
      have := congrArg Prod.fst he
      dsimp at this
      rw [List.mem_range] at hi hj
      omega

private theorem memUp (x y k : ℕ) :
    (k, k + 1) ∈ natGeodesic x y ↔ x ≤ k ∧ k < y := by
  unfold natGeodesic
  split_ifs with h <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  · constructor
    · rintro ⟨i, hi, h₁, _⟩
      omega
    · rintro ⟨h₁, h₂⟩
      exact ⟨k - x, by omega, by omega, by omega⟩
  · constructor
    · rintro ⟨i, hi, h₁, h₂⟩
      omega
    · omega

private theorem memDown (x y k : ℕ) :
    (k + 1, k) ∈ natGeodesic x y ↔ y ≤ k ∧ k < x := by
  unfold natGeodesic
  split_ifs with h <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  · constructor
    · rintro ⟨i, hi, h₁, h₂⟩
      omega
    · omega
  · constructor
    · rintro ⟨i, hi, h₁, _⟩
      omega
    · rintro ⟨h₁, h₂⟩
      exact ⟨x - (k + 1), by omega, by omega, by omega⟩

private theorem memAdjacent {x y u v : ℕ} (h : (u, v) ∈ natGeodesic x y) :
    v = u + 1 ∨ u = v + 1 := by
  unfold natGeodesic at h
  split_ifs at h <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
    obtain ⟨i, hi, h₁, h₂⟩ := h <;> omega

private theorem upWeight (x n : ℕ) :
    pathWeight mm1Weight ((List.range n).map fun i => (x + i, x + i + 1)) +
      (2 : ENNReal)^x = (2 : ENNReal)^(x + n) := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, pathWeight, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at *
    rw [add_right_comm, ih, ← Nat.add_assoc, pow_succ, mul_two]
    rw [show mm1Weight (x + n, x + n + 1) = (2 : ENNReal)^(x+n) by
      simp [mm1Weight]]

private theorem downWeight (x n : ℕ) (hn : n ≤ x) :
    pathWeight mm1Weight ((List.range n).map fun i => (x - i, x - i - 1)) +
      (2 : ENNReal)^(x - n) = (2 : ENNReal)^x := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
    have h₁ : x - n - 1 = x - (n + 1) := by omega
    have h₂ : x - (n + 1) + 1 = x - n := by omega
    simp only [List.range_succ, List.map_append, pathWeight, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at *
    rw [add_assoc, show mm1Weight (x - n, x - n - 1) = (2 : ENNReal)^(x - (n + 1)) by
      simp [mm1Weight, h₁, min_eq_right (show x - (n + 1) ≤ x - n by omega)],
      ← mul_two, ← pow_succ, h₂]
    exact ih (by omega)

private theorem geoWeight (x y : ℕ) :
    pathWeight mm1Weight (natGeodesic x y) ≤ (2 : ENNReal)^(max x y) := by
  unfold natGeodesic
  split_ifs with h
  · rw [max_eq_right h]
    have he := upWeight x (y - x)
    rw [Nat.add_sub_of_le h] at he
    rw [← he]
    exact le_self_add
  · rw [max_eq_left (by omega)]
    rw [← downWeight x (x - y) (by omega)]
    exact le_self_add

private theorem ofRealRatio (a b : ℕ) (hb : b ≠ 0) :
    ENNReal.ofReal ((a : ℝ) / b) = (a : ENNReal) / b := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hb)]
  simp

private theorem quarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using ofRealRatio 1 4 (by decide)

private theorem half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using ofRealRatio 1 2 (by decide)

private theorem threeQuarters : ENNReal.ofReal (3 / 4 : ℝ) = 3 / 4 := by
  simpa only [Nat.cast_ofNat] using ofRealRatio 3 4 (by decide)

private theorem nineSixtyFourths : ENNReal.ofReal (9 / 64 : ℝ) = 9 / 64 := by
  simpa only [Nat.cast_ofNat] using ofRealRatio 9 64 (by decide)

private theorem piSum : (∑' n : ℕ, mm1Pi n) = 1 := by
  simp only [mm1Pi, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [← quarter, ← threeQuarters, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem symmetric (u v : ℕ) : mm1Cond (u, v) = mm1Cond (v, u) := by
  unfold mm1Cond
  dsimp
  split_ifs <;> first | rfl | omega

private theorem condUp (k : ℕ) : mm1Cond (k, k+1) = (1 / 4 : ENNReal)^k := by
  simp [mm1Cond]

private theorem weightUp (k : ℕ) : mm1Weight (k, k+1) = (2 : ENNReal)^k := by
  simp [mm1Weight]

private theorem weightDown (k : ℕ) : mm1Weight (k+1, k) = (2 : ENNReal)^k := by
  simp [mm1Weight]

private theorem quarterTwo : (1 / 4 : ENNReal) * 2 = 1 / 2 := by
  rw [← quarter, ← half, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private noncomputable def tail (k y : ℕ) : ENNReal :=
  if k < y then mm1Pi y * (2 : ENNReal)^y else 0

private theorem tailSum (k : ℕ) : (∑' y, tail k y) = (3 / 4 : ENNReal) * (1 / 2)^k := by
  have h := (ENNReal.summable (f := fun i => tail k (i + (k+1)))).sum_add_tsum_nat_add'
  have hz : (∑ i ∈ Finset.range (k+1), tail k i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [tail, show ¬k < i by omega]
  rw [hz, zero_add] at h
  rw [← h]
  calc
    (∑' i, tail k (i + (k+1))) =
        ∑' i : ℕ, ((3 / 4 : ENNReal) * (1 / 2)^k * (1 / 2)) * (1 / 2)^i := by
      apply tsum_congr
      intro i
      rw [tail, if_pos (by omega), mm1Pi, mul_assoc, ← mul_pow, quarterTwo,
        pow_add, pow_succ' (1 / 2 : ENNReal) k]
      ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two,
        inv_inv, mul_assoc ((3 / 4 : ENNReal) * (2⁻¹)^k), ENNReal.inv_mul_cancel (by norm_num) (by simp),
        mul_one]

private theorem unweighted (C : ENNReal) (hC : C ≠ ⊤) :
    ∃ k : ℕ, C * mm1Cond (k, k+1) <
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k+1) := by
  classical
  let a : ENNReal := 9 / 64
  have ha : a ≠ 0 := (ENNReal.div_pos (by norm_num) (by simp)).ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (y := a) hC ha)
  have hc : C < ((k : ENNReal) + 1) * a := by
    have hh : C / a * a < (k : ENNReal) * a := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_right ha hat hk
    rw [ENNReal.div_mul_cancel ha hat] at hh
    exact hh.trans_le (mul_le_mul_left le_self_add _)
  have hp0 : (1 / 4 : ENNReal)^k ≠ 0 :=
    pow_ne_zero _ (ENNReal.div_pos one_ne_zero (by simp)).ne'
  have hpt : (1 / 4 : ENNReal)^k ≠ ⊤ := ENNReal.pow_ne_top
    (ENNReal.div_ne_top (by simp) (by norm_num))
  have hl : pathWeight (fun _ => 1) (natGeodesic 0 (k+1)) = (k : ENNReal) + 1 := by
    simp [natGeodesic, pathWeight, List.map_map, Function.comp_def]
  have hterm : mm1Pi 0 * mm1Pi (k+1) * pathWeight (fun _ => 1) (natGeodesic 0 (k+1)) =
      (((k : ENNReal) + 1) * a) * (1 / 4)^k := by
    rw [hl, mm1Pi, mm1Pi, pow_zero, mul_one, pow_succ]
    have hnum : (3 / 4 : ENNReal) * (3 / 4) * (1 / 4) = a := by
      change _ = (9 / 64 : ENNReal)
      rw [← threeQuarters, ← quarter, ← nineSixtyFourths,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← hnum]
    ac_rfl
  refine ⟨k, ?_⟩
  rw [condUp]
  have hlt : C * (1 / 4 : ENNReal)^k < (((k : ENNReal) + 1) * a) * (1 / 4)^k := by
    simpa only [mul_comm] using ENNReal.mul_lt_mul_right hp0 hpt hc
  refine hlt.trans_le ?_
  rw [← hterm]
  unfold weightedCongestion
  have hm := (memUp 0 (k+1) k).2 ⟨Nat.zero_le _, Nat.lt_succ_self _⟩
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (k+1))
  rw [if_pos hm]

private theorem congUp (k : ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight (k, k+1) ≤
      (3 / 4 : ENNReal) * (1 / 2)^k := by
  classical
  unfold weightedCongestion
  calc
    _ ≤ ∑' x, ∑' y, mm1Pi x * tail k y := by
      apply ENNReal.tsum_le_tsum
      intro x
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases h : (k,k+1) ∈ natGeodesic x y
      · obtain ⟨hx, hy⟩ := (memUp x y k).1 h
        rw [if_pos h, tail, if_pos hy, ← mul_assoc]
        apply mul_le_mul_right
        simpa only [max_eq_right (show x ≤ y by omega)] using geoWeight x y
      · rw [if_neg h]
        exact zero_le
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tailSum, piSum, one_mul]

private theorem congDown (k : ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight (k+1, k) ≤
      (3 / 4 : ENNReal) * (1 / 2)^k := by
  classical
  unfold weightedCongestion
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' y, ∑' x, mm1Pi y * tail k x := by
      apply ENNReal.tsum_le_tsum
      intro y
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases h : (k+1,k) ∈ natGeodesic x y
      · obtain ⟨hy, hx⟩ := (memDown x y k).1 h
        rw [if_pos h, tail, if_pos hx, ← mul_assoc, mul_comm (mm1Pi x) (mm1Pi y)]
        apply mul_le_mul_right
        simpa only [max_eq_left (show y ≤ x by omega)] using geoWeight x y
      · rw [if_neg h]
        exact zero_le
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tailSum, piSum, one_mul]

private theorem weighted (e : ℕ × ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight e ≤
      (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e := by
  rcases e with ⟨u,v⟩
  by_cases hu : v = u + 1
  · subst v
    rw [condUp, weightUp, mul_assoc, ← mul_pow, mul_comm (2 : ENNReal), quarterTwo]
    exact congUp u
  by_cases hv : u = v + 1
  · subst u
    rw [symmetric (v+1) v, condUp, weightDown, mul_assoc, ← mul_pow,
      mul_comm (2 : ENNReal), quarterTwo]
    exact congDown v
  unfold weightedCongestion
  have hm (x y : ℕ) : (u,v) ∉ natGeodesic x y :=
    fun h => (memAdjacent h).elim hu hv
  simp [hm]

private theorem weightPositive (e : ℕ × ℕ) : 0 < mm1Weight e ∧ mm1Weight e ≠ ⊤ := by
  unfold mm1Weight
  exact ⟨by positivity, ENNReal.pow_ne_top (by simp)⟩

end OMA.CanonicalPath

open OMA.CanonicalPath in
theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  exact ⟨fun _ => canonical, ⟨piSum, symmetric⟩, unweighted, weighted,
    canonical _ _ _ _ _ geoPath weightPositive weighted⟩
