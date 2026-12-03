import OMAStatements.S_mo_324546

open OMA.S_mo_324546

namespace OMA.Mo324546Proof

def rd (x : List ℕ) (i : ℕ) : ℕ := x.getD i 0

def bd (bs : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := bs.getD i (0, 0)

@[simp] lemma rd_nil (i : ℕ) : rd [] i = 0 := by
  simp [rd, List.getD_eq_getElem?_getD]

@[simp] lemma rd_cons_zero (v : ℕ) (x : List ℕ) : rd (v :: x) 0 = v :=
  List.getD_cons_zero

@[simp] lemma rd_cons_succ (v : ℕ) (x : List ℕ) (i : ℕ) :
    rd (v :: x) (i + 1) = rd x i :=
  List.getD_cons_succ

@[simp] lemma bd_cons_zero (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    bd (b :: bs) 0 = b :=
  List.getD_cons_zero

@[simp] lemma bd_cons_succ (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (i : ℕ) :
    bd (b :: bs) (i + 1) = bd bs i :=
  List.getD_cons_succ

lemma rd_head (x : List ℕ) : rd x 0 = x.headD 0 := by
  cases x <;> rfl

lemma rd_out {x : List ℕ} {i : ℕ} (h : x.length ≤ i) : rd x i = 0 := by
  have he : x[i]? = none := by
    cases e : x[i]? with
    | none => rfl
    | some a =>
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp e
      omega
  simp [rd, List.getD_eq_getElem?_getD, he]

lemma rows_ext {bs : List (ℕ × ℕ)} {x y : List ℕ}
    (hx : x.length = bs.length) (hy : y.length = bs.length)
    (h : ∀ i, i < bs.length → rd x i = rd y i) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  calc
    x[i] = rd x i := List.getElem_eq_getD 0
    _ = rd y i := h i (hx ▸ hi)
    _ = y[i] := (List.getElem_eq_getD 0).symm

def Good (bs : List (ℕ × ℕ)) (x : List ℕ) : Prop :=
  x.length = bs.length ∧
    (∀ i, i < bs.length → (bd bs i).1 ≤ rd x i ∧ rd x i ≤ (bd bs i).2) ∧
    ∀ i, rd x (i + 1) ≤ rd x i

lemma rows_antitone {x : List ℕ} (h : ∀ i, rd x (i + 1) ≤ rd x i)
    {s t : ℕ} (hst : s ≤ t) : rd x t ≤ rd x s := by
  induction t with
  | zero =>
    have e : s = 0 := by omega
    subst s
    exact le_rfl
  | succ t ih =>
    by_cases ht : s ≤ t
    · exact (h t).trans (ih ht)
    · have e : s = t + 1 := by omega
      subst s
      exact le_rfl

lemma good_cons (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (j : ℕ) (x : List ℕ) :
    Good (b :: bs) (j :: x) ↔ b.1 ≤ j ∧ j ≤ b.2 ∧ Good bs x ∧ rd x 0 ≤ j := by
  constructor
  · rintro ⟨hl, hb, hd⟩
    have hh := hb 0 (by simp)
    simp only [bd_cons_zero, rd_cons_zero] at hh
    refine ⟨hh.1, hh.2, ⟨by simpa using hl, ?_, ?_⟩, ?_⟩
    · intro i hi
      simpa only [bd_cons_succ, rd_cons_succ] using hb (i + 1) (Nat.succ_lt_succ hi)
    · intro i
      simpa only [rd_cons_succ] using hd (i + 1)
    · simpa only [rd_cons_zero, rd_cons_succ] using hd 0
  · rintro ⟨hlo, hhi, ⟨hl, hb, hd⟩, hh⟩
    refine ⟨by simpa using congrArg Nat.succ hl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hlo, hhi⟩
      | succ i =>
        have hi' : i < bs.length := Nat.lt_of_succ_lt_succ hi
        simpa only [bd_cons_succ, rd_cons_succ] using hb i hi'
    · intro i
      cases i with
      | zero => exact hh
      | succ i => exact hd i

set_option maxHeartbeats 1000000 in
lemma shape_spec {bs : List (ℕ × ℕ)} {j : ℕ} {x : List ℕ} :
    x ∈ rowShapes bs j ↔ Good bs x ∧ rd x 0 = j := by
  induction bs generalizing j x with
  | nil =>
    cases x <;> by_cases hj : j = 0 <;> simp [rowShapes, hj, Good, eq_comm]
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    cases x with
    | nil =>
      by_cases h : lo ≤ j ∧ j ≤ hi <;>
        simp [rowShapes, h, Good, Finset.mem_biUnion, Finset.mem_image]
    | cons k x =>
      constructor
      · intro hx
        by_cases h : lo ≤ j ∧ j ≤ hi
        · rw [rowShapes, if_pos h] at hx
          obtain ⟨q, hq, hqx⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hqx
          obtain ⟨ek, ey⟩ := List.cons.inj e
          subst k
          subst y
          obtain ⟨gy, hhead⟩ := ih.mp hy
          have hq' := Finset.mem_range.mp hq
          exact ⟨(good_cons _ _ _ _).mpr ⟨h.1, h.2, gy, by omega⟩, rfl⟩
        · simp [rowShapes, h] at hx
      · rintro ⟨gx, e⟩
        change k = j at e
        subst k
        obtain ⟨hlo, hhi, gt, ht⟩ := (good_cons _ _ _ _).mp gx
        rw [rowShapes, if_pos ⟨hlo, hhi⟩]
        exact Finset.mem_biUnion.mpr
          ⟨rd x 0, Finset.mem_range.mpr (by omega),
            Finset.mem_image.mpr ⟨x, ih.mpr ⟨gt, rfl⟩, rfl⟩⟩

lemma good_height {bs : List (ℕ × ℕ)} {x : List ℕ} (h : Good bs x) :
    rd x 0 ∈ heights bs := by
  cases bs with
  | nil =>
    cases x with
    | nil => simp [heights]
    | cons v x => simp [Good] at h
  | cons b bs =>
    have hb := (h.2.1 0 (by simp)).2
    simp only [bd_cons_zero] at hb
    exact Finset.mem_range.mpr (show rd x 0 < b.2 + 1 by omega)

lemma mem_interval {bs : List (ℕ × ℕ)} {x : List ℕ} :
    x ∈ intervalRows bs ↔ Good bs x := by
  change x ∈ (heights bs).biUnion (rowShapes bs) ↔ _
  constructor
  · intro hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact (shape_spec.mp hj).1
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨rd x 0, good_height hx, shape_spec.mpr ⟨hx, rfl⟩⟩

lemma shape_out {bs : List (ℕ × ℕ)} {j : ℕ} (h : j ∉ heights bs) :
    rowShapes bs j = ∅ := by
  apply Finset.ext
  intro x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  obtain ⟨gx, e⟩ := shape_spec.mp hx
  have hh := good_height gx
  rw [e] at hh
  exact h hh

lemma head_disjoint (s : ℕ → Finset (List ℕ)) (r : Finset ℕ)
    (hs : ∀ j x, x ∈ s j → rd x 0 = j) :
    (↑r : Set ℕ).PairwiseDisjoint s := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hij ((hs i x hx).symm.trans (hs j x hy))

lemma shape_sum_cons (lo hi : ℕ) (bs : List (ℕ × ℕ)) (j : ℕ)
    (f : List ℕ → ℕ) (h : lo ≤ j ∧ j ≤ hi) :
    (∑ x ∈ rowShapes ((lo, hi) :: bs) j, f x) =
      ∑ q ∈ Finset.range (j + 1), ∑ x ∈ rowShapes bs q, f (j :: x) := by
  rw [rowShapes, if_pos h]
  have hd : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
      (fun q => (rowShapes bs q).image (List.cons j)) := by
    intro q _ r _ hne
    apply Finset.disjoint_left.mpr
    intro z hzq hzr
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp hzq
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp hzr
    have e : x = y := (List.cons.inj (ex.trans ey.symm)).2
    subst y
    exact hne ((shape_spec.mp hx).2.symm.trans (shape_spec.mp hy).2)
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro q _
  exact Finset.sum_image (by
    intro x _ y _ e
    exact (List.cons.inj e).2)

lemma shape_card_cons (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (j : ℕ)
    (h : b.1 ≤ j ∧ j ≤ b.2) :
    (rowShapes (b :: bs) j).card =
      ∑ q ∈ Finset.range (j + 1), (rowShapes bs q).card := by
  rcases b with ⟨lo, hi⟩
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (shape_sum_cons lo hi bs j (fun _ => 1) h)

lemma interval_sum (bs : List (ℕ × ℕ)) (f : List ℕ → ℕ) :
    (∑ x ∈ intervalRows bs, f x) =
      ∑ j ∈ heights bs, ∑ x ∈ rowShapes bs j, f x := by
  unfold intervalRows
  exact Finset.sum_biUnion
    (head_disjoint (rowShapes bs) (heights bs) (fun _ _ h => (shape_spec.mp h).2))

lemma interval_card (bs : List (ℕ × ℕ)) :
    (intervalRows bs).card = ∑ j ∈ heights bs, (rowShapes bs j).card := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (interval_sum bs (fun _ => 1))

lemma interval_nil : intervalRows [] = {[]} := by
  simp [intervalRows, heights, Finset.range_one, rowShapes]

set_option maxHeartbeats 1000000 in
lemma dp_spec (bs : List (ℕ × ℕ)) (j : ℕ) :
    (rowDP bs j).1 = (rowShapes bs j).card ∧
    (rowDP bs j).2 = ∑ x ∈ rowShapes bs j, removableCount bs x := by
  induction bs generalizing j with
  | nil =>
    by_cases e : j = 0 <;> simp [rowDP, rowShapes, e, removableCount]
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    by_cases h : lo ≤ j ∧ j ≤ hi
    · constructor
      · simp only [rowDP, if_pos h]
        rw [shape_card_cons (lo, hi) bs j h]
        exact Finset.sum_congr rfl fun q _ => (ih q).1
      · simp only [rowDP, if_pos h]
        rw [shape_sum_cons lo hi bs j _ h]
        apply Finset.sum_congr rfl
        intro q _
        rw [(ih q).1, (ih q).2]
        have he :
            (∑ x ∈ rowShapes bs q, removableCount ((lo, hi) :: bs) (j :: x)) =
              ∑ x ∈ rowShapes bs q,
                ((if lo < j ∧ q < j then 1 else 0) + removableCount bs x) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hq := (shape_spec.mp hx).2
          simp only [removableCount, ← rd_head, hq]
        rw [he, Finset.sum_add_distrib]
        by_cases hc : lo < j ∧ q < j <;>
          simp [hc, Finset.sum_const, nsmul_eq_mul, add_comm]
    · simp [rowDP, rowShapes, h]

abbrev Mark (bs : List (ℕ × ℕ)) (x : List ℕ) (i : ℕ) : Prop :=
  (bd bs i).1 < rd x i ∧ rd x (i + 1) < rd x i

def corners (bs : List (ℕ × ℕ)) (x : List ℕ) : Finset ℕ :=
  (Finset.range bs.length).filter (Mark bs x)

def marked (bs : List (ℕ × ℕ)) (i : ℕ) : Finset (List ℕ) :=
  (intervalRows bs).filter (fun x => Mark bs x i)

lemma mem_corners {bs : List (ℕ × ℕ)} {x : List ℕ} {i : ℕ} :
    i ∈ corners bs x ↔ i < bs.length ∧ Mark bs x i := by
  rw [corners, Finset.mem_filter, Finset.mem_range]

lemma mem_marked {bs : List (ℕ × ℕ)} {i : ℕ} {x : List ℕ} :
    x ∈ marked bs i ↔ Good bs x ∧ Mark bs x i := by
  rw [marked, Finset.mem_filter, mem_interval]

lemma card_indicator {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_filter (s := s) p (fun _ : α => (1 : ℕ)))

lemma corners_card (bs : List (ℕ × ℕ)) (x : List ℕ) :
    (corners bs x).card = removableCount bs x := by
  unfold corners
  rw [card_indicator]
  induction bs generalizing x with
  | nil => simp [removableCount]
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    cases x with
    | nil => simp [Mark, removableCount]
    | cons j x =>
      rw [List.length_cons, Finset.sum_range_succ']
      change
        (∑ k ∈ Finset.range bs.length, if Mark bs x k then 1 else 0) +
            (if lo < j ∧ rd x 0 < j then 1 else 0) =
          removableCount ((lo, hi) :: bs) (j :: x)
      rw [ih x]
      simp only [removableCount, rd_head]
      exact add_comm _ _

def rowsOf (n : ℕ) (f : ℕ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => f i.val

@[simp] lemma rowsOf_length (n : ℕ) (f : ℕ → ℕ) : (rowsOf n f).length = n := by
  simp [rowsOf]

lemma rowsOf_at {n i : ℕ} {f : ℕ → ℕ} (h : i < n) :
    rd (rowsOf n f) i = f i := by
  simp [rd, rowsOf, List.getD_eq_getElem?_getD, h]

def lowerAt (bs : List (ℕ × ℕ)) (y : List ℕ) (i : ℕ) : List ℕ :=
  rowsOf bs.length fun t => if t = i then rd y t - 1 else rd y t

@[simp] lemma lower_length (bs : List (ℕ × ℕ)) (y : List ℕ) (i : ℕ) :
    (lowerAt bs y i).length = bs.length :=
  rowsOf_length _ _

lemma lower_at {bs : List (ℕ × ℕ)} {y : List ℕ} {i t : ℕ} (h : t < bs.length) :
    rd (lowerAt bs y i) t = if t = i then rd y t - 1 else rd y t :=
  rowsOf_at h

lemma lower_good {bs : List (ℕ × ℕ)} {y : List ℕ} {i : ℕ}
    (gy : Good bs y) (hm : Mark bs y i) : Good bs (lowerAt bs y i) := by
  obtain ⟨hlo, hdrop⟩ := hm
  refine ⟨lower_length _ _ _, ?_, ?_⟩
  · intro t ht
    have hy := gy.2.1 t ht
    rw [lower_at ht]
    by_cases he : t = i
    · rw [if_pos he]
      subst t
      exact ⟨by omega, by omega⟩
    · simpa only [if_neg he] using hy
  · intro t
    by_cases hnext : t + 1 < bs.length
    · have ht : t < bs.length := by omega
      rw [lower_at hnext, lower_at ht]
      have hy := gy.2.2 t
      by_cases he : t = i
      · subst t
        rw [if_neg (show i + 1 ≠ i by omega), if_pos rfl]
        omega
      · rw [if_neg he]
        split <;> omega
    · have e : rd (lowerAt bs y i) (t + 1) = 0 := rd_out (by
        rw [lower_length]
        omega)
      simp [e]

lemma lower_le (bs : List (ℕ × ℕ)) (y : List ℕ) (i : ℕ) :
    rowLE (lowerAt bs y i) y := by
  intro t
  change rd (lowerAt bs y i) t ≤ rd y t
  by_cases ht : t < bs.length
  · rw [lower_at ht]
    split <;> omega
  · rw [rd_out (show (lowerAt bs y i).length ≤ t by rw [lower_length]; omega)]
    exact Nat.zero_le _

lemma lower_edge {bs : List (ℕ × ℕ)} {y : List ℕ} {i : ℕ}
    (gy : Good bs y) (hi : i < bs.length) (hm : Mark bs y i) :
    IsHasseEdge bs (lowerAt bs y i) y := by
  have he : rd (lowerAt bs y i) i = rd y i - 1 := by
    rw [lower_at hi, if_pos rfl]
  have hp : 0 < rd y i := by
    have := hm.1
    omega
  refine ⟨?_, lower_le bs y i, ?_⟩
  · intro e
    have hh : rd (lowerAt bs y i) i = rd y i := congrArg (fun x => rd x i) e
    omega
  · intro z hz hleft hright
    have gz := mem_interval.mp hz
    have hl : rd (lowerAt bs y i) i ≤ rd z i := hleft i
    have hr : rd z i ≤ rd y i := hright i
    have hoff (t : ℕ) (ht : t < bs.length) (hne : t ≠ i) : rd z t = rd y t := by
      have h₁ : rd (lowerAt bs y i) t ≤ rd z t := hleft t
      have h₂ : rd z t ≤ rd y t := hright t
      rw [lower_at ht, if_neg hne] at h₁
      omega
    have hd : rd z i = rd (lowerAt bs y i) i ∨ rd z i = rd y i := by omega
    rcases hd with hd | hd
    · left
      apply rows_ext gz.1 (lower_length bs y i)
      intro t ht
      by_cases ht' : t = i
      · subst t
        exact hd
      · rw [lower_at ht, if_neg ht']
        exact hoff t ht ht'
    · right
      apply rows_ext gz.1 gy.1
      intro t ht
      by_cases ht' : t = i
      · subst t
        exact hd
      · exact hoff t ht ht'

lemma edge_has_corner {bs : List (ℕ × ℕ)} {x y : List ℕ}
    (gx : Good bs x) (gy : Good bs y) (he : IsHasseEdge bs x y) :
    ∃ i ∈ corners bs y, x = lowerAt bs y i := by
  let d := (Finset.range bs.length).filter fun i => rd x i < rd y i
  have hd : d.Nonempty := by
    by_contra hn
    apply he.1
    apply rows_ext gx.1 gy.1
    intro t ht
    have hl : rd x t ≤ rd y t := he.2.1 t
    by_contra hne
    exact hn ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by omega⟩⟩
  let i := d.max' hd
  have hid : i ∈ d := Finset.max'_mem d hd
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp hid).1
  have hxy := (Finset.mem_filter.mp hid).2
  have hnext : rd x (i + 1) = rd y (i + 1) := by
    by_cases hn : i + 1 < bs.length
    · have hl : rd x (i + 1) ≤ rd y (i + 1) := he.2.1 (i + 1)
      by_contra hne
      have hh : i + 1 ∈ d :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by omega⟩
      have hmax : i + 1 ≤ i := Finset.le_max' d _ hh
      omega
    · rw [rd_out (show x.length ≤ i + 1 by rw [gx.1]; omega),
        rd_out (show y.length ≤ i + 1 by rw [gy.1]; omega)]
  have hm : Mark bs y i := by
    have hlo := (gx.2.1 i hi).1
    have hdrop := gx.2.2 i
    exact ⟨by omega, by omega⟩
  have hleft : rowLE x (lowerAt bs y i) := by
    intro t
    change rd x t ≤ rd (lowerAt bs y i) t
    by_cases ht : t < bs.length
    · rw [lower_at ht]
      by_cases hti : t = i
      · subst t
        rw [if_pos rfl]
        omega
      · rw [if_neg hti]
        exact he.2.1 t
    · rw [rd_out (show x.length ≤ t by rw [gx.1]; omega)]
      exact Nat.zero_le _
  have hor := he.2.2 (lowerAt bs y i) (mem_interval.mpr (lower_good gy hm))
    hleft (lower_le bs y i)
  exact ⟨i, mem_corners.mpr ⟨hi, hm⟩,
    (hor.resolve_right (lower_edge gy hi hm).1).symm⟩

set_option maxHeartbeats 1000000 in
lemma edge_total (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ y ∈ intervalRows bs, (corners bs y).card := by
  classical
  calc
    edgeCount bs = ((intervalRows bs).sigma (corners bs)).card := by
      unfold edgeCount
      symm
      refine Finset.card_bij (fun p _ => (lowerAt bs p.1 p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hy, hc⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hi, hm⟩ := mem_corners.mp hc
        have gy := mem_interval.mp hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨mem_interval.mpr (lower_good gy hm), hy⟩,
            lower_edge gy hi hm⟩
      · rintro ⟨y, i⟩ hp ⟨z, j⟩ hq e
        change (lowerAt bs y i, y) = (lowerAt bs z j, z) at e
        have ey : y = z := congrArg Prod.snd e
        subst z
        have ex : lowerAt bs y i = lowerAt bs y j := congrArg Prod.fst e
        have hc : i ∈ corners bs y := (Finset.mem_sigma.mp hp).2
        obtain ⟨hi, hm⟩ := mem_corners.mp hc
        have hij : i = j := by
          by_contra hn
          have hrd : rd (lowerAt bs y i) i = rd (lowerAt bs y j) i :=
            congrArg (fun x => rd x i) ex
          have hri : rd (lowerAt bs y i) i = rd y i - 1 := by
            rw [lower_at hi, if_pos rfl]
          have hrj : rd (lowerAt bs y j) i = rd y i := by
            rw [lower_at hi, if_neg hn]
          have hpos : (bd bs i).1 < rd y i := hm.1
          omega
        subst j
        rfl
      · rintro ⟨x, y⟩ hp
        obtain ⟨hxy, he⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        change x ∈ intervalRows bs at hx
        change y ∈ intervalRows bs at hy
        change IsHasseEdge bs x y at he
        obtain ⟨i, hi, ex⟩ := edge_has_corner (mem_interval.mp hx) (mem_interval.mp hy) he
        refine ⟨⟨y, i⟩, Finset.mem_sigma.mpr ⟨hy, hi⟩, ?_⟩
        change (lowerAt bs y i, y) = (x, y)
        exact congrArg (fun w : List ℕ => (w, y)) ex.symm
    _ = _ := Finset.card_sigma _ _

lemma edge_by_shape (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ y ∈ intervalRows bs, removableCount bs y := by
  rw [edge_total]
  exact Finset.sum_congr rfl fun y _ => corners_card bs y

lemma edge_by_row (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ i ∈ Finset.range bs.length, (marked bs i).card := by
  rw [edge_total]
  simp only [corners, marked, card_indicator]
  exact Finset.sum_comm

def eligible (bs : List (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range bs.length).filter fun i => (bd bs i).1 < (bd bs i).2

lemma edge_by_eligible (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ i ∈ eligible bs, (marked bs i).card := by
  rw [edge_by_row]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hempty : marked bs i = ∅ := by
    apply Finset.ext
    intro x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    obtain ⟨gx, hm⟩ := mem_marked.mp hx
    have hb := (gx.2.1 i (Finset.mem_range.mp hi)).2
    exact hn (Finset.mem_filter.mpr ⟨hi, hm.1.trans_le hb⟩)
  simp [hempty]

lemma bd_get {bs : List (ℕ × ℕ)} {i : ℕ} (hi : i < bs.length) :
    bs[i] = bd bs i :=
  List.getElem_eq_getD (0, 0)

lemma map_bd_get (f : ℕ × ℕ → ℕ) {bs : List (ℕ × ℕ)} {i : ℕ}
    (hi : i < (bs.map f).length) : (bs.map f)[i] = f (bd bs i) := by
  rw [List.getElem_map, bd_get]

lemma pairwise_bounds (bs : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    (bs.map f).Pairwise (fun i j => j ≤ i) ↔
      ∀ s t, s ≤ t → t < bs.length → f (bd bs t) ≤ f (bd bs s) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h s t hst ht
    rcases eq_or_lt_of_le hst with e | e
    · subst t
      exact le_rfl
    · have hs : s < bs.length := e.trans ht
      have hh := h s t (by simpa only [List.length_map] using hs)
        (by simpa only [List.length_map] using ht) e
      simpa only [map_bd_get] using hh
  · intro h s t hs ht hst
    simp only [map_bd_get]
    exact h s t hst.le (by simpa only [List.length_map] using ht)

lemma young_spec (bs : List (ℕ × ℕ)) :
    IsYoungInterval bs ↔
      (∀ s t, s ≤ t → t < bs.length →
        (bd bs t).1 ≤ (bd bs s).1 ∧ (bd bs t).2 ≤ (bd bs s).2) ∧
      ∀ t, t < bs.length → (bd bs t).1 ≤ (bd bs t).2 := by
  unfold IsYoungInterval
  rw [pairwise_bounds, pairwise_bounds]
  constructor
  · rintro ⟨hlo, hhi, hb⟩
    refine ⟨fun s t hst ht => ⟨hlo s t hst ht, hhi s t hst ht⟩, ?_⟩
    intro t ht
    exact hb (bd bs t) (List.mem_iff_getElem.mpr ⟨t, ht, bd_get ht⟩)
  · rintro ⟨hm, hb⟩
    refine ⟨fun s t hst ht => (hm s t hst ht).1,
      fun s t hst ht => (hm s t hst ht).2, ?_⟩
    intro b hb'
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp hb'
    rw [bd_get ht] at he
    simpa only [he] using hb t ht

lemma young_tail {b : ℕ × ℕ} {bs : List (ℕ × ℕ)}
    (h : IsYoungInterval (b :: bs)) : IsYoungInterval bs := by
  rcases h with ⟨hlo, hhi, hb⟩
  exact ⟨(List.pairwise_cons.mp hlo).2, (List.pairwise_cons.mp hhi).2,
    fun p hp => hb p (List.mem_cons_of_mem _ hp)⟩

@[simp] lemma shift_length (bs : List (ℕ × ℕ)) (i : ℕ) :
    (shiftBounds bs i).length = bs.length := by
  simp [shiftBounds]

lemma shift_at {bs : List (ℕ × ℕ)} {i t : ℕ} (ht : t < bs.length) :
    bd (shiftBounds bs i) t = shiftBound (bd bs i) i t (bd bs t) := by
  simp [bd, shiftBounds, List.getD_eq_getElem?_getD, ht]

lemma shift_young {bs : List (ℕ × ℕ)} {i : ℕ} (hy : IsYoungInterval bs)
    (hi : i < bs.length) (hp : (bd bs i).1 < (bd bs i).2) :
    IsYoungInterval (shiftBounds bs i) := by
  obtain ⟨hm, hb⟩ := (young_spec bs).mp hy
  apply (young_spec (shiftBounds bs i)).mpr
  constructor
  · intro s t hst ht
    have ht' : t < bs.length := by simpa only [shift_length] using ht
    have hs : s < bs.length := hst.trans_lt ht'
    obtain ⟨hl, hu⟩ := hm s t hst ht'
    rw [shift_at hs, shift_at ht']
    by_cases hti : t ≤ i
    · have hsi := hst.trans hti
      simp only [shiftBound, if_pos hti, if_pos hsi]
      exact ⟨max_le_max le_rfl (Nat.sub_le_sub_right hl 1), Nat.sub_le_sub_right hu 1⟩
    · by_cases hsi : s ≤ i
      · have hli := (hm i t (by omega) ht').1
        have hui := (hm s i hsi hi).2
        simp only [shiftBound, if_neg hti, if_pos hsi]
        exact ⟨hli.trans (le_max_left _ _),
          (min_le_left _ _).trans (Nat.sub_le_sub_right hui 1)⟩
      · simp only [shiftBound, if_neg hti, if_neg hsi]
        exact ⟨hl, min_le_min le_rfl hu⟩
  · intro t ht
    have ht' : t < bs.length := by simpa only [shift_length] using ht
    have hbt := hb t ht'
    rw [shift_at ht']
    by_cases hti : t ≤ i
    · have hpi := (hm t i hti hi).2
      simp only [shiftBound, if_pos hti]
      exact max_le (by omega) (by omega)
    · have hpi := (hm i t (by omega) ht').1
      simp only [shiftBound, if_neg hti]
      exact le_min (by omega) hbt

def removeColumn (bs : List (ℕ × ℕ)) (i : ℕ) (y : List ℕ) : List ℕ :=
  rowsOf bs.length fun t => if t ≤ i then rd y t - 1 else rd y t

def addColumn (bs : List (ℕ × ℕ)) (i : ℕ) (y : List ℕ) : List ℕ :=
  rowsOf bs.length fun t => if t ≤ i then rd y t + 1 else rd y t

@[simp] lemma remove_length (bs : List (ℕ × ℕ)) (i : ℕ) (y : List ℕ) :
    (removeColumn bs i y).length = bs.length :=
  rowsOf_length _ _

@[simp] lemma add_length (bs : List (ℕ × ℕ)) (i : ℕ) (y : List ℕ) :
    (addColumn bs i y).length = bs.length :=
  rowsOf_length _ _

lemma remove_at {bs : List (ℕ × ℕ)} {i t : ℕ} {y : List ℕ} (ht : t < bs.length) :
    rd (removeColumn bs i y) t = if t ≤ i then rd y t - 1 else rd y t :=
  rowsOf_at ht

lemma add_at {bs : List (ℕ × ℕ)} {i t : ℕ} {y : List ℕ} (ht : t < bs.length) :
    rd (addColumn bs i y) t = if t ≤ i then rd y t + 1 else rd y t :=
  rowsOf_at ht

lemma remove_good {bs : List (ℕ × ℕ)} {i : ℕ} {y : List ℕ}
    (hi : i < bs.length) (gy : Good bs y) (hm : Mark bs y i) :
    Good (shiftBounds bs i) (removeColumn bs i y) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t ht
    have ht' : t < bs.length := by simpa only [shift_length] using ht
    obtain ⟨hl, hu⟩ := gy.2.1 t ht'
    rw [remove_at ht', shift_at ht']
    by_cases hti : t ≤ i
    · have hrow := rows_antitone gy.2.2 hti
      have hlo := hm.1
      simp only [shiftBound, if_pos hti]
      exact ⟨max_le (by omega) (by omega), by omega⟩
    · have hrow := rows_antitone gy.2.2 (show i + 1 ≤ t by omega)
      have hd := hm.2
      have hhi := (gy.2.1 i hi).2
      simp only [shiftBound, if_neg hti]
      exact ⟨hl, le_min (by omega) hu⟩
  · intro t
    by_cases hnext : t + 1 < bs.length
    · have ht : t < bs.length := by omega
      rw [remove_at hnext, remove_at ht]
      have hd := gy.2.2 t
      by_cases hti : t + 1 ≤ i
      · rw [if_pos hti, if_pos (show t ≤ i by omega)]
        omega
      · rw [if_neg hti]
        by_cases ht' : t ≤ i
        · have e : t = i := by omega
          subst t
          rw [if_pos le_rfl]
          have hdrop := hm.2
          omega
        · rw [if_neg ht']
          exact hd
    · have e : rd (removeColumn bs i y) (t + 1) = 0 := rd_out (by
        rw [remove_length]
        omega)
      simp [e]

lemma add_good {bs : List (ℕ × ℕ)} {i : ℕ} {z : List ℕ}
    (hy : IsYoungInterval bs) (hi : i < bs.length)
    (hp : (bd bs i).1 < (bd bs i).2) (gz : Good (shiftBounds bs i) z) :
    Good bs (addColumn bs i z) := by
  refine ⟨add_length _ _ _, ?_, ?_⟩
  · intro t ht
    have ht' : t < (shiftBounds bs i).length := by simpa only [shift_length] using ht
    have hb := gz.2.1 t ht'
    rw [shift_at ht] at hb
    rw [add_at ht]
    by_cases hti : t ≤ i
    · have hu := (((young_spec bs).mp hy).1 t i hti hi).2
      simp only [shiftBound, if_pos hti] at hb ⊢
      have hlo := (le_max_right (bd bs i).1 ((bd bs t).1 - 1)).trans hb.1
      have hhi := hb.2
      exact ⟨by omega, by omega⟩
    · simp only [shiftBound, if_neg hti] at hb ⊢
      exact ⟨hb.1, hb.2.trans (min_le_right _ _)⟩
  · intro t
    by_cases hnext : t + 1 < bs.length
    · have ht : t < bs.length := by omega
      rw [add_at hnext, add_at ht]
      have hd := gz.2.2 t
      by_cases h₁ : t + 1 ≤ i <;> by_cases h₂ : t ≤ i <;>
        simp only [h₁, h₂, if_true, if_false] <;> omega
    · have e : rd (addColumn bs i z) (t + 1) = 0 := rd_out (by
        rw [add_length]
        omega)
      simp [e]

lemma add_mark {bs : List (ℕ × ℕ)} {i : ℕ} {z : List ℕ}
    (hi : i < bs.length) (gz : Good (shiftBounds bs i) z) :
    Mark bs (addColumn bs i z) i := by
  have hi' : i < (shiftBounds bs i).length := by simpa only [shift_length] using hi
  have hb := (gz.2.1 i hi').1
  rw [shift_at hi] at hb
  simp only [shiftBound, if_pos le_rfl] at hb
  have hl := (le_max_left (bd bs i).1 ((bd bs i).1 - 1)).trans hb
  change (bd bs i).1 < rd (addColumn bs i z) i ∧
    rd (addColumn bs i z) (i + 1) < rd (addColumn bs i z) i
  rw [add_at hi, if_pos le_rfl]
  refine ⟨by omega, ?_⟩
  by_cases hn : i + 1 < bs.length
  · rw [add_at hn, if_neg (show ¬i + 1 ≤ i by omega)]
    have hd := gz.2.2 i
    omega
  · rw [rd_out (show (addColumn bs i z).length ≤ i + 1 by rw [add_length]; omega)]
    omega

lemma marked_card {bs : List (ℕ × ℕ)} {i : ℕ} (hy : IsYoungInterval bs)
    (hi : i < bs.length) (hp : (bd bs i).1 < (bd bs i).2) :
    (marked bs i).card = (intervalRows (shiftBounds bs i)).card := by
  refine Finset.card_bij' (fun y _ => removeColumn bs i y)
    (fun z _ => addColumn bs i z) ?_ ?_ ?_ ?_
  · intro y hy'
    obtain ⟨gy, hm⟩ := mem_marked.mp hy'
    exact mem_interval.mpr (remove_good hi gy hm)
  · intro z hz
    have gz := mem_interval.mp hz
    exact mem_marked.mpr ⟨add_good hy hi hp gz, add_mark hi gz⟩
  · intro y hy'
    obtain ⟨gy, hm⟩ := mem_marked.mp hy'
    apply rows_ext (add_length bs i _) gy.1
    intro t ht
    rw [add_at ht, remove_at ht]
    by_cases hti : t ≤ i
    · simp only [if_pos hti]
      have hle := rows_antitone gy.2.2 hti
      have hlo := hm.1
      omega
    · simp only [if_neg hti]
  · intro z hz
    have gz := mem_interval.mp hz
    apply rows_ext (remove_length bs i _) (gz.1.trans (shift_length bs i))
    intro t ht
    rw [remove_at ht, add_at ht]
    by_cases hti : t ≤ i <;> simp [hti]

def weight (a k j : ℕ) : ℕ :=
  if a ≤ j then (j - a).choose k else 0

def weighted (bs : List (ℕ × ℕ)) (a k : ℕ) : ℕ :=
  ∑ j ∈ heights bs, weight a k j * (rowShapes bs j).card

lemma weight_succ (a k q : ℕ) : weight a (k + 1) q = (q - a).choose (k + 1) := by
  by_cases h : a ≤ q
  · simp [weight, h]
  · simp [weight, h, show q - a = 0 by omega]

lemma weight_prefix (a k m : ℕ) :
    (∑ j ∈ Finset.range m, weight a k j) = (m - a).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : a ≤ m
    · have he : m + 1 - a = (m - a) + 1 := by omega
      simp only [weight, if_pos h, he, Nat.choose_succ_succ']
      exact add_comm _ _
    · have e₁ : m - a = 0 := by omega
      have e₂ : m + 1 - a = 0 := by omega
      simp [weight, h, e₁, e₂]

lemma weight_split (a k q m : ℕ) (hqm : q ≤ m) :
    (∑ j ∈ Finset.range m, if q ≤ j then weight a k j else 0) +
        weight a (k + 1) q = (m - a).choose (k + 1) := by
  have hf :
      (Finset.range m).filter (fun j => j < q) = Finset.range q := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le hqm, h⟩⟩
  have hs : (∑ j ∈ Finset.range m, if j < q then weight a k j else 0) =
      (q - a).choose (k + 1) := by
    rw [← Finset.sum_filter, hf, weight_prefix]
  rw [weight_succ, ← hs, ← Finset.sum_add_distrib, ← weight_prefix a k m]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : q ≤ j
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

lemma shape_card_cut (bs : List (ℕ × ℕ)) (j : ℕ) :
    (∑ q ∈ Finset.range (j + 1), (rowShapes bs q).card) =
      ∑ q ∈ heights bs, if q ≤ j then (rowShapes bs q).card else 0 := by
  let s := (Finset.range (j + 1)).filter (fun q => q ∈ heights bs)
  have he : s = (heights bs).filter (fun q => q ≤ j) := by
    apply Finset.ext
    intro q
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h, hh⟩ => ⟨hh, by omega⟩, fun ⟨hh, h⟩ => ⟨by omega, hh⟩⟩
  calc
    (∑ q ∈ Finset.range (j + 1), (rowShapes bs q).card) =
        ∑ q ∈ s, (rowShapes bs q).card := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hn
      have hh : q ∉ heights bs := fun hh => hn (Finset.mem_filter.mpr ⟨hq, hh⟩)
      simp [shape_out hh]
    _ = _ := by rw [he, Finset.sum_filter]

lemma weighted_swap (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ)
    (ha : b.1 ≤ a) :
    weighted (b :: bs) a k =
      ∑ q ∈ heights bs, (rowShapes bs q).card *
        (∑ j ∈ Finset.range (b.2 + 1), if q ≤ j then weight a k j else 0) := by
  calc
    weighted (b :: bs) a k =
        ∑ j ∈ Finset.range (b.2 + 1), ∑ q ∈ heights bs,
          (rowShapes bs q).card * (if q ≤ j then weight a k j else 0) := by
      change
        (∑ j ∈ Finset.range (b.2 + 1), weight a k j * (rowShapes (b :: bs) j).card) = _
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : a ≤ j
      · have hj' := Finset.mem_range.mp hj
        rw [shape_card_cons b bs j ⟨ha.trans h, by omega⟩,
          shape_card_cut, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q ≤ j <;> simp [hq, Nat.mul_comm]
      · simp [weight, h]
    _ = ∑ q ∈ heights bs, ∑ j ∈ Finset.range (b.2 + 1),
          (rowShapes bs q).card * (if q ≤ j then weight a k j else 0) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]

lemma tail_heights {b : ℕ × ℕ} {bs : List (ℕ × ℕ)}
    (hy : IsYoungInterval (b :: bs)) {q : ℕ} (hq : q ∈ heights bs) : q ≤ b.2 := by
  cases bs with
  | nil =>
    have h : q < 1 := Finset.mem_range.mp hq
    omega
  | cons c cs =>
    have h : q < c.2 + 1 := Finset.mem_range.mp hq
    have hb := ((young_spec _).mp hy).1 0 1 (by omega) (by simp)
    have hu : c.2 ≤ b.2 := hb.2
    omega

lemma weighted_cons (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ)
    (hy : IsYoungInterval (b :: bs)) (ha : b.1 ≤ a) :
    weighted (b :: bs) a k + weighted bs a (k + 1) =
      (b.2 + 1 - a).choose (k + 1) * (intervalRows bs).card := by
  rw [weighted_swap b bs a k ha, weighted, ← Finset.sum_add_distrib,
    interval_card, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hh := tail_heights hy hq
  rw [mul_comm (weight a (k + 1) q), ← mul_add,
    weight_split a k q (b.2 + 1) (by omega), mul_comm]

lemma weighted_nil_succ (a k : ℕ) : weighted [] a (k + 1) = 0 := by
  simp [weighted, heights, Finset.range_one, rowShapes, weight_succ]

lemma weighted_original (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    weighted (b :: bs) b.1 0 = (intervalRows (b :: bs)).card := by
  rw [weighted, interval_card]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : b.1 ≤ j
  · simp [weight, h]
  · have hh : rowShapes (b :: bs) j = ∅ := by
      rcases b with ⟨lo, hi⟩
      simp [rowShapes, h]
    simp [hh]

def entry (bs : List (ℕ × ℕ)) (r c : ℕ) : ℤ :=
  if c ≤ r + 1 then (((bd bs r).2 + 1 - (bd bs c).1).choose (r + 1 - c) : ℤ)
  else 0

def km (bs : List (ℕ × ℕ)) : Matrix (Fin bs.length) (Fin bs.length) ℤ :=
  fun r c => entry bs r.val c.val

def alt (bs : List (ℕ × ℕ)) (a k : ℕ) : Matrix (Fin bs.length) (Fin bs.length) ℤ :=
  fun r c => if c.val = 0 then (((bd bs r.val).2 + 1 - a).choose (k + r.val + 1) : ℤ)
    else entry bs r.val c.val

lemma km_eq (bs : List (ℕ × ℕ)) : km bs = krewerasMatrix bs := by
  funext r c
  simp only [km, entry, krewerasMatrix, List.get_eq_getElem, bd_get]

lemma entry_succ (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (r c : ℕ) :
    entry (b :: bs) (r + 1) (c + 1) = entry bs r c := by
  have h : c + 1 ≤ r + 1 + 1 ↔ c ≤ r + 1 := by omega
  have e : r + 1 + 1 - (c + 1) = r + 1 - c := by omega
  simp only [entry, h, e, bd_cons_succ]

lemma alt_original (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    alt (b :: bs) b.1 0 = km (b :: bs) := by
  funext r c
  by_cases h : c.val = 0
  · simp [alt, km, entry, h]
  · simp [alt, km, h]

lemma alt_zero (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ)
    (r : Fin (b :: bs).length) :
    alt (b :: bs) a k r 0 = (((bd (b :: bs) r.val).2 + 1 - a).choose (k + r.val + 1) : ℤ) := by
  simp [alt]

lemma alt_succ (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ)
    (r : Fin (b :: bs).length) (c : Fin bs.length) :
    alt (b :: bs) a k r c.succ = entry (b :: bs) r.val (c.val + 1) := by
  have hc : c.val + 1 ≠ 0 := by omega
  simp only [alt, Fin.val_succ, if_neg hc]

lemma minor_zero (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ) :
    (alt (b :: bs) a k).submatrix Fin.succ (0 : Fin (b :: bs).length).succAbove = km bs := by
  funext r c
  simp only [Matrix.submatrix_apply, Fin.zero_succAbove, alt_succ, Fin.val_succ,
    entry_succ, km]

lemma minor_one (b c : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ) :
    (alt (b :: c :: bs) a k).submatrix Fin.succ (1 : Fin (b :: c :: bs).length).succAbove =
      alt (c :: bs) a (k + 1) := by
  funext r j
  cases j using Fin.cases with
  | zero =>
    simp only [Matrix.submatrix_apply, Fin.one_succAbove_zero, alt_zero, Fin.val_succ,
      bd_cons_succ]
    rw [show k + (r.val + 1) + 1 = k + 1 + r.val + 1 by omega]
  | succ j =>
    simp only [Matrix.submatrix_apply, Fin.one_succAbove_succ, alt_succ,
      Fin.val_succ, entry_succ]

lemma det_two_terms {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h : ∀ t : Fin n, M 0 t.succ.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one, pow_zero, pow_one,
    one_mul, h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] <;> ring

lemma alt_det_step (b c : ℕ × ℕ) (bs : List (ℕ × ℕ)) (a k : ℕ) :
    (alt (b :: c :: bs) a k).det =
      ((b.2 + 1 - a).choose (k + 1) : ℤ) * (km (c :: bs)).det -
        (alt (c :: bs) a (k + 1)).det := by
  have hz (t : Fin bs.length) : alt (b :: c :: bs) a k 0 t.succ.succ = 0 := by
    simp only [alt_succ, Fin.val_zero, Fin.val_succ]
    unfold entry
    rw [if_neg (by omega)]
  have hone : alt (b :: c :: bs) a k 0 1 = 1 := by
    calc
      alt (b :: c :: bs) a k 0 1 =
          alt (b :: c :: bs) a k 0 (Fin.succ (0 : Fin (c :: bs).length)) := by
        rw [Fin.succ_zero_eq_one]
      _ = 1 := by
        rw [alt_succ]
        simp [entry]
  rw [det_two_terms _ hz, minor_zero, minor_one, alt_zero, hone]
  simp only [Fin.val_zero, bd_cons_zero, Nat.add_zero, one_mul]

set_option maxHeartbeats 1000000 in
lemma det_counts (bs : List (ℕ × ℕ)) (hy : IsYoungInterval bs) :
    (km bs).det = ((intervalRows bs).card : ℤ) ∧
      ∀ a k, (∀ b ∈ bs, b.1 ≤ a) → bs ≠ [] →
        (alt bs a k).det = (weighted bs a k : ℤ) := by
  induction bs with
  | nil =>
    constructor
    · simp [interval_nil]
    · intro a k ha hn
      exact (hn rfl).elim
  | cons b bs ih =>
    have ht := ih (young_tail hy)
    have hw : ∀ a k, (∀ p ∈ b :: bs, p.1 ≤ a) →
        (alt (b :: bs) a k).det = (weighted (b :: bs) a k : ℤ) := by
      intro a k ha
      have hb := ha b (List.mem_cons_self ..)
      have hr := weighted_cons b bs a k hy hb
      have hz : (weighted (b :: bs) a k : ℤ) + (weighted bs a (k + 1) : ℤ) =
          ((b.2 + 1 - a).choose (k + 1) : ℤ) * ((intervalRows bs).card : ℤ) := by
        exact_mod_cast hr
      cases bs with
      | nil =>
        rw [Matrix.det_fin_one, alt_zero]
        simpa [weighted_nil_succ, interval_nil] using hz.symm
      | cons c cs =>
        have ha' : ∀ p ∈ c :: cs, p.1 ≤ a :=
          fun p hp => ha p (List.mem_cons_of_mem _ hp)
        rw [alt_det_step, ht.1, ht.2 a (k + 1) ha' (List.cons_ne_nil _ _)]
        exact (eq_sub_of_add_eq hz).symm
    refine ⟨?_, fun a k ha _ => hw a k ha⟩
    have hb : ∀ p ∈ b :: bs, p.1 ≤ b.1 := by
      intro p hp
      obtain ⟨t, ht', he⟩ := List.mem_iff_getElem.mp hp
      rw [bd_get ht'] at he
      have h := ((young_spec _).mp hy).1 0 t (Nat.zero_le t) ht'
      simpa only [he, bd_cons_zero] using h.1
    rw [← alt_original, hw b.1 0 hb, weighted_original]

lemma kreweras_count (bs : List (ℕ × ℕ)) (hy : IsYoungInterval bs) :
    (krewerasMatrix bs).det = ((intervalRows bs).card : ℤ) := by
  rw [← km_eq]
  exact (det_counts bs hy).1

end OMA.Mo324546Proof

open OMA.Mo324546Proof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324546.main := by
  intro bs hy
  constructor
  · rw [edge_by_shape, interval_sum]
    exact Finset.sum_congr rfl fun j _ => (dp_spec bs j).2.symm
  · change (edgeCount bs : ℤ) = ∑ i ∈ eligible bs, (krewerasMatrix (shiftBounds bs i)).det
    rw [edge_by_eligible, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    rw [marked_card hy hi' hp]
    exact (kreweras_count _ (shift_young hy hi' hp)).symm
