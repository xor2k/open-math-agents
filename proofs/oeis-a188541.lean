import OMAStatements.S_oeis_a188541
open OMA.S_oeis_a188541

namespace A188541

def valid (n : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ ∀ x ∈ l, 0 < x

def good (l : List ℕ) : Prop :=
  ∀ x ∈ l.tail, x ≤ l.headI

def half (l : List ℕ) : Prop :=
  Even l.headI ∧ ∀ x ∈ l.tail, 2 * x ≤ l.headI

def wide : List ℕ → Prop
  | a :: b :: l => b ≤ a + 1 ∧ ∀ x ∈ l, x ≤ a
  | _ => True

def bad : List ℕ → Prop
  | a :: b :: l => b = a + 1 ∧ ∀ x ∈ l, x ≤ a
  | _ => False

def grow : Bool → List ℕ → List ℕ
  | false, a :: l => a :: 1 :: l
  | true, [a] => [a + 1]
  | true, a :: b :: l => a :: (b + 1) :: l
  | _, [] => [1]

def shrink : List ℕ → Bool × List ℕ
  | [] => (false, [])
  | [a] => (true, [a - 1])
  | a :: b :: l => if b = 1 then (false, a :: l) else (true, a :: (b - 1) :: l)

@[local simp] lemma valid_cons (n a : ℕ) (l : List ℕ) :
    valid n (a :: l) ↔ a + l.sum = n ∧ 0 < a ∧ ∀ x ∈ l, 0 < x := by
  simp [valid]

@[local simp] lemma good_cons (a : ℕ) (l : List ℕ) :
    good (a :: l) ↔ ∀ x ∈ l, x ≤ a := Iff.rfl

@[local simp] lemma half_cons (a : ℕ) (l : List ℕ) :
    half (a :: l) ↔ Even a ∧ ∀ x ∈ l, 2 * x ≤ a := Iff.rfl

lemma grow_spec {n : ℕ} (hn : 0 < n) (b : Bool) (l : List ℕ)
    (hv : valid n l) (hg : good l) :
    valid (n + 1) (grow b l) ∧ wide (grow b l) ∧ shrink (grow b l) = (b, l) := by
  cases l with
  | nil => simp [valid] at hv; omega
  | cons a l =>
    cases b <;> cases l <;>
      simp_all [grow, shrink, wide] <;> omega

lemma shrink_spec {n : ℕ} (hn : 0 < n) (l : List ℕ)
    (hv : valid (n + 1) l) (hw : wide l) :
    valid n (shrink l).2 ∧ good (shrink l).2 ∧
      grow (shrink l).1 (shrink l).2 = l := by
  cases l with
  | nil => simp [valid] at hv
  | cons a l =>
    cases l with
    | nil => simp_all [shrink, grow]
    | cons b l =>
      by_cases h : b = 1
      · subst b
        simp_all [shrink, grow, wide]; omega
      · simp_all [shrink, grow, wide]; omega

abbrev counted (n : ℕ) (p : List ℕ → Prop) :=
  {c : Composition n // p c.blocks}

lemma valid_blocks {n : ℕ} (c : Composition n) : valid n c.blocks :=
  ⟨c.blocks_sum, fun _ h => c.blocks_pos h⟩

def pack {n : ℕ} {p : List ℕ → Prop} (l : List ℕ) (hv : valid n l) (hp : p l) :
    counted n p :=
  ⟨⟨l, fun h => hv.2 _ h, hv.1⟩, hp⟩

lemma counted_ext {n : ℕ} {p : List ℕ → Prop} {x y : counted n p}
    (h : x.val.blocks = y.val.blocks) : x = y :=
  Subtype.ext (Composition.ext h)

def extend {n : ℕ} (hn : 0 < n) (x : Bool × counted n good) : counted (n + 1) wide :=
  let h := grow_spec hn x.1 x.2.val.blocks (valid_blocks x.2.val) x.2.property
  pack _ h.1 h.2.1

def contract {n : ℕ} (hn : 0 < n) (x : counted (n + 1) wide) : Bool × counted n good :=
  let h := shrink_spec hn x.val.blocks (valid_blocks x.val) x.property
  ((shrink x.val.blocks).1, pack _ h.1 h.2.1)

def growEquiv {n : ℕ} (hn : 0 < n) : Bool × counted n good ≃ counted (n + 1) wide where
  toFun := extend hn
  invFun := contract hn
  left_inv x := by
    have h := (grow_spec hn x.1 x.2.val.blocks (valid_blocks x.2.val) x.2.property).2.2
    apply Prod.ext
    · exact congrArg (fun z : Bool × List ℕ => z.1) h
    · exact counted_ext (congrArg (fun z : Bool × List ℕ => z.2) h)
  right_inv x := counted_ext
    (shrink_spec hn x.val.blocks (valid_blocks x.val) x.property).2.2

lemma wide_iff (l : List ℕ) : wide l ↔ good l ∨ bad l := by
  cases l with
  | nil => simp [wide, good]
  | cons a l =>
    cases l with
    | nil => simp [wide, bad]
    | cons b l =>
      simp only [wide, bad, good_cons, List.forall_mem_cons, ← or_and_right]
      constructor
      · rintro ⟨h, ht⟩
        exact ⟨by omega, ht⟩
      · rintro ⟨h, ht⟩
        exact ⟨by omega, ht⟩

lemma good_not_bad (l : List ℕ) : good l → ¬ bad l := by
  cases l with
  | nil => simp [bad]
  | cons a l =>
    cases l with
    | nil => simp [bad]
    | cons b l => simp [bad]; omega

def merge : List ℕ → List ℕ
  | a :: _ :: l => (2 * a) :: l
  | _ => []

def splitHead : List ℕ → List ℕ
  | a :: l => (a / 2) :: (a / 2 + 1) :: l
  | [] => []

lemma merge_spec {n : ℕ} (l : List ℕ) (hv : valid (n + 1) l) (hb : bad l) :
    valid n (merge l) ∧ half (merge l) ∧ splitHead (merge l) = l := by
  cases l with
  | nil => simp [bad] at hb
  | cons a l =>
    cases l with
    | nil => simp [bad] at hb
    | cons b l =>
      obtain ⟨rfl, hb⟩ := hb
      simp only [merge, valid_cons, half_cons, splitHead, List.forall_mem_cons, List.sum_cons] at *
      refine ⟨⟨by omega, by omega, hv.2.2.2⟩, ⟨⟨a, by omega⟩, ?_⟩, ?_⟩
      · intro x hx
        have := hb x hx
        omega
      · congr 2 <;> omega

lemma split_spec {n : ℕ} (hn : 0 < n) (l : List ℕ)
    (hv : valid n l) (hh : half l) :
    valid (n + 1) (splitHead l) ∧ bad (splitHead l) ∧ merge (splitHead l) = l := by
  cases l with
  | nil => simp [valid] at hv; omega
  | cons a l =>
    simp only [valid_cons, half_cons, splitHead, bad, merge, List.forall_mem_cons] at *
    obtain ⟨⟨f, hf⟩, hh⟩ := hh
    refine ⟨⟨by simp [List.sum_cons]; omega, by omega, by omega, hv.2.2⟩,
      ⟨trivial, ?_⟩, ?_⟩
    · intro x hx
      have := hh x hx
      omega
    · congr 1
      omega

def mergeEquiv {n : ℕ} (hn : 0 < n) : counted (n + 1) bad ≃ counted n half where
  toFun x :=
    let h := merge_spec x.val.blocks (valid_blocks x.val) x.property
    pack _ h.1 h.2.1
  invFun x :=
    let h := split_spec hn x.val.blocks (valid_blocks x.val) x.property
    pack _ h.1 h.2.1
  left_inv x := counted_ext (merge_spec x.val.blocks (valid_blocks x.val) x.property).2.2
  right_inv x := counted_ext (split_spec hn x.val.blocks (valid_blocks x.val) x.property).2.2

lemma count_split (n : ℕ) :
    Nat.card (counted n wide) = Nat.card (counted n good) + Nat.card (counted n bad) := by
  classical
  let e : counted n good ⊕ counted n bad ≃ counted n wide :=
    { toFun := fun s => match s with
        | .inl x => ⟨x.val, (wide_iff _).2 (Or.inl x.property)⟩
        | .inr x => ⟨x.val, (wide_iff _).2 (Or.inr x.property)⟩
      invFun := fun x => if h : good x.val.blocks then .inl ⟨x.val, h⟩
        else .inr ⟨x.val, ((wide_iff _).1 x.property).resolve_left h⟩
      left_inv := by
        intro x
        cases x with
        | inl x =>
          dsimp
          rw [dif_pos x.property]
        | inr x =>
          have hx : ¬ good x.val.blocks := fun h => good_not_bad _ h x.property
          dsimp
          rw [dif_neg hx]
      right_inv := by
        intro x
        dsimp
        by_cases h : good x.val.blocks
        · rw [dif_pos h]
        · rw [dif_neg h] }
  rw [← Nat.card_congr e, Nat.card_sum]

lemma count_filter (n : ℕ) (p : List ℕ → Prop) [DecidablePred (fun c : Composition n => p c.blocks)] :
    Nat.card (counted n p) = (Finset.univ.filter (fun c : Composition n => p c.blocks)).card := by
  change Nat.card {c : Composition n // p c.blocks} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma count_good (n : ℕ) : Nat.card (counted n good) = a079500 n := by
  classical
  rw [count_filter, a079500]
  congr 1
  ext c
  rw [@Finset.mem_filter, @Finset.mem_filter]
  rfl

lemma count_half (n : ℕ) : Nat.card (counted n half) = evenHeadCount n := by
  classical
  rw [count_filter, evenHeadCount]
  congr 1
  ext c
  rw [@Finset.mem_filter, @Finset.mem_filter]
  rfl

lemma blocks_zero (c : Composition 0) : c.blocks = [] := by
  have h := valid_blocks c
  cases hl : c.blocks with
  | nil => rfl
  | cons a l =>
    rw [hl, valid_cons] at h
    omega

end A188541

theorem OMA.solution : type_of% @OMA.S_oeis_a188541.main := by
  intro n
  cases n with
  | zero =>
    classical
    have h (c : Composition 0) : c.blocks = [] := A188541.blocks_zero c
    let c : Composition 0 := ⟨[], by simp, rfl⟩
    have hu : (Finset.univ : Finset (Composition 0)) = {c} := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Composition.ext (h d)
    have h₀ : a079500 0 = 1 := by simp [a079500, hu, Finset.filter_singleton, c]
    have h₁ : evenHeadCount 0 = 1 := by simp [evenHeadCount, hu, Finset.filter_singleton, c]
    have h₂ : a079500 1 = 1 := by
      let d : Composition 1 := ⟨[1], by simp, rfl⟩
      have hd : (Finset.univ : Finset (Composition 1)) = {d} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Composition.ext
        have hx := A188541.valid_blocks x
        cases hl : x.blocks with
        | nil => simp [hl, A188541.valid] at hx
        | cons a l =>
          rw [hl, A188541.valid_cons] at hx
          cases l with
          | nil => simp at hx; simp [d, hx.1]
          | cons b l =>
            have hb := hx.2.2 b (by simp)
            simp only [List.sum_cons] at hx
            omega
      simp [a079500, hd, Finset.filter_singleton, d]
    simp [a188541, h₀, h₁, h₂]
  | succ k =>
    have hn : 0 < k + 1 := Nat.succ_pos k
    have h := Nat.card_congr (A188541.growEquiv hn)
    rw [Nat.card_prod, A188541.count_split,
      Nat.card_congr (A188541.mergeEquiv hn)] at h
    have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hb, A188541.count_good, A188541.count_good, A188541.count_half] at h
    simp only [a188541]
    omega
