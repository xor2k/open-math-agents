import OMAStatements.S_oeis_a245713
open OMA.S_oeis_a245713

namespace OMA.A245713Proof

lemma exists_enumeration (P : ℕ → Prop) (h : ∀ n, ∃ m, P m ∧ n ≤ m) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, P (f n)) ∧ (∀ x, P x → ∃ n, f n = x) := by
  classical
  let next (n : ℕ) : ℕ := Nat.find (h n)
  have next_spec (n : ℕ) : P (next n) ∧ n ≤ next n := Nat.find_spec (h n)
  have next_le {n x : ℕ} (hx : P x) (hnx : n ≤ x) : next n ≤ x :=
    Nat.find_min' (h n) ⟨hx, hnx⟩
  let f : ℕ → ℕ := Nat.rec (next 0) (fun _ x => next (x + 1))
  have above (n : ℕ) : n ≤ f n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact le_trans (Nat.succ_le_succ ih) (next_spec (f n + 1)).2
  refine ⟨f, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    exact (next_spec (f n + 1)).2
  · intro n
    cases n with
    | zero => exact (next_spec 0).1
    | succ n => exact (next_spec (f n + 1)).1
  · intro x hx
    have cover (n : ℕ) (hn : x ≤ f n) : ∃ k, f k = x := by
      induction n with
      | zero =>
        exact ⟨0, le_antisymm (next_le hx (Nat.zero_le x)) hn⟩
      | succ n ih =>
        rcases le_or_gt x (f n) with hnx | hnx
        · exact ih hnx
        · exact ⟨n + 1, le_antisymm (next_le hx (Nat.succ_le_of_lt hnx)) hn⟩
    exact cover x (above x)

def value (q : PowerPair) : ℕ := q.val.1 ^ q.val.2

lemma base_le_value (q : PowerPair) : q.val.1 ≤ value q := by
  have hb : 0 < q.val.1 := by
    have := q.property.1
    omega
  have hp : 1 ≤ q.val.2 := by
    have := q.property.2
    omega
  simpa [value] using Nat.pow_le_pow_right hb hp

def code (q : PowerPair) : ℕ := value q * value q + q.val.1

lemma code_lt_of_value_lt {q r : PowerPair} (h : value q < value r) : code q < code r := by
  have hs : value q + 1 ≤ value r := h
  have hm := Nat.mul_le_mul hs hs
  have hb := base_le_value q
  unfold code
  nlinarith

lemma code_injective : Function.Injective code := by
  intro q r h
  have hv : value q = value r := by
    apply le_antisymm
    · exact le_of_not_gt (fun hl => (code_lt_of_value_lt hl).ne h.symm)
    · exact le_of_not_gt (fun hl => (code_lt_of_value_lt hl).ne h)
  have hc : q.val.1 = r.val.1 := by
    unfold code at h
    rw [hv] at h
    omega
  have hbase : 1 < r.val.1 := r.property.1
  have hm : StrictMono (fun p : ℕ => r.val.1 ^ p) := pow_right_strictMono₀ hbase
  have he : q.val.2 = r.val.2 := by
    apply hm.injective
    simpa [value, hc] using hv
  exact Subtype.ext (Prod.ext hc he)

lemma code_range_above (n : ℕ) : ∃ m, m ∈ Set.range code ∧ n ≤ m := by
  let q : PowerPair := ⟨(n + 2, 3), by simp⟩
  refine ⟨code q, ⟨q, rfl⟩, ?_⟩
  unfold code
  change n ≤ value q * value q + (n + 2)
  omega

lemma sortedPairs : ∃ e : ℕ ≃ PowerPair, Monotone (fun n => value (e n)) := by
  obtain ⟨enum, hmono, hmem, hsurj⟩ := exists_enumeration (Set.range code) code_range_above
  let f (n : ℕ) : Set.range code := ⟨enum n, hmem n⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hmono.injective (congrArg Subtype.val hij)
    · intro m
      obtain ⟨n, hn⟩ := hsurj m.val m.property
      exact ⟨n, Subtype.ext hn⟩
  let g := Equiv.ofInjective code code_injective
  let e := (Equiv.ofBijective f hf).trans g.symm
  have he (n : ℕ) : code (e n) = enum n :=
    congrArg Subtype.val (g.apply_symm_apply (f n))
  refine ⟨e, ?_⟩
  intro i j hij
  have hcode : code (e i) ≤ code (e j) := by
    rw [he, he]
    exact hmono.monotone hij
  exact le_of_not_gt (fun h => (not_lt_of_ge hcode) (code_lt_of_value_lt h))

def indexEquiv : LaterIndex ≃ ℕ where
  toFun n := n.val - 2
  invFun n := ⟨n + 2, by omega⟩
  left_inv n := by
    apply Subtype.ext
    have := n.property
    change n.val - 2 + 2 = n.val
    omega
  right_inv n := by
    change n + 2 - 2 = n
    omega

end OMA.A245713Proof

open OMA.A245713Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main := by
  obtain ⟨e, he⟩ := sortedPairs
  let w := indexEquiv.trans e
  let a : PositiveIndex → ℕ := fun n =>
    if h : 2 ≤ n.val then value (w ⟨n.val, h⟩) else 1
  refine ⟨a, ?_, w, ?_, ?_⟩
  · change (if h : 2 ≤ (1 : ℕ) then value (w ⟨1, h⟩) else 1) = 1
    rw [dif_neg (by omega)]
  · intro n
    simp [a, n.property, value]
  · intro i j hij
    change i.val ≤ j.val at hij
    by_cases hi : 2 ≤ i.val
    · have hj : 2 ≤ j.val := le_trans hi hij
      simp only [a, dif_pos hi, dif_pos hj]
      apply he
      change i.val - 2 ≤ j.val - 2
      omega
    · by_cases hj : 2 ≤ j.val
      · simp only [a, dif_neg hi, dif_pos hj]
        have hb := (w ⟨j.val, hj⟩).property.1
        exact le_trans (by omega) (base_le_value _)
      · simp [a, hi, hj]
