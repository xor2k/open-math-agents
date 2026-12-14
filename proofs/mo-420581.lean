import OMAStatements.S_mo_420581

open OMA.S_mo_420581

namespace OrderSearch

variable {α β : Type}

lemma found (f : α → Option β) (l : List α) (y : β)
    (h : l.findSome? f = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp [List.findSome?] at h
  | cons a l ih =>
    cases ha : f a with
    | none =>
      simp [List.findSome?, ha] at h
      obtain ⟨x, hx, e⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    | some z => exact ⟨a, by simp, by simpa [List.findSome?, ha] using h⟩

lemma origin (f : ℕ → Option α) (k : ℕ) (x : α)
    (h : throughRound f k = some x) : ∃ t, f t = some x := by
  induction k with
  | zero => exact ⟨1, h⟩
  | succ k ih =>
    rw [throughRound] at h
    cases e : throughRound f k with
    | none => exact ⟨2 ^ (k + 1), by simpa [e] using h⟩
    | some y => exact ih (by simpa [e] using h)

lemma lastMiss (f : ℕ → Option α) (k : ℕ)
    (h : throughRound f k = none) : f (2 ^ k) = none := by
  cases k with
  | zero => simpa [throughRound] using h
  | succ k =>
    rw [throughRound] at h
    cases e : throughRound f k <;> simp [e] at h
    exact h

lemma budget (m T : ℕ) (ht : 0 < T) :
    ∃ k : ℕ, T ≤ 2 ^ k ∧ totalBudget m k ≤ 8 * m * (m + 1) * T := by
  have ex : ∃ k : ℕ, T ≤ 2 ^ k := ⟨T, T.lt_two_pow_self.le⟩
  let k := Nat.find ex
  have upper : 2 ^ k ≤ 2 * T := by
    cases e : k with
    | zero => simp; omega
    | succ i =>
      have hi : i < Nat.find ex := by change i < k; omega
      have := Nat.find_min ex hi
      rw [pow_succ]
      omega
  have bound (j : ℕ) :
      ∑ i ∈ Finset.range (j + 1), ((2 : ℕ) ^ i + 1) ≤ 4 * 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : 0 < (2 : ℕ) ^ j := by positivity
      omega
  refine ⟨k, Nat.find_spec ex, ?_⟩
  unfold totalBudget
  calc
    _ ≤ m * (m + 1) * (8 * T) := Nat.mul_le_mul_left _ (by have := bound k; omega)
    _ = _ := by ring

end OrderSearch

open OrderSearch

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n _hp _hn F _ _ _ hF solver candidates b₀ hb₀ hprim g
  constructor
  · intro k b r hk
    obtain ⟨t, ht⟩ := origin _ _ _ hk
    unfold attempt at ht
    obtain ⟨a, ha, hs⟩ := found _ _ _ ht
    split at hs
    · rename_i hall
      obtain ⟨e, he, hp⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have valid (h : Fˣ) (d : Fin (p ^ n - 1))
          (hd : checkedLog solver t a h = some d) : a ^ d.val = h := by
        simp [checkedLog] at hd
        exact hd.2
      have hsome := List.all_eq_true.mp hall b₀ hb₀
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
      have dvd : orderOf b₀ ∣ orderOf a := by
        rw [← valid b₀ d hd]
        exact orderOf_pow_dvd _
      have oa : orderOf a = p ^ n - 1 := by
        apply le_antisymm
        · rw [← hF, ← Fintype.card_units]
          exact orderOf_le_card_univ
        · rw [← hprim]
          exact Nat.le_of_dvd (orderOf_pos a) dvd
      have og : orderOf g = (p ^ n - 1) / Nat.gcd (p ^ n - 1) e.val := by
        rw [← valid g e he, orderOf_pow, oa]
      rw [← og]
      exact ⟨ha, oa, ⟨⟨orderOf_pos g, pow_orderOf_eq_one g⟩,
        fun _ hx hxg => orderOf_le_of_pow_eq_one hx hxg⟩, Iff.rfl⟩
    · contradiction
  · intro T ht hs
    obtain ⟨k, hk, cost⟩ := budget candidates.length T ht
    have good (h : Fˣ) (hh : h ∈ g :: candidates) :
        ∃ e, checkedLog solver (2 ^ k) b₀ h = some e := by
      obtain ⟨e, he, eq⟩ := hs _ hk h hh
      exact ⟨e, by simp [checkedLog, he, eq]⟩
    have hall : candidates.all (fun h => (checkedLog solver (2 ^ k) b₀ h).isSome) = true := by
      apply List.all_eq_true.mpr
      intro h hh
      exact Option.isSome_iff_exists.mpr (good h (List.mem_cons_of_mem _ hh))
    obtain ⟨e, he⟩ := good g (by simp)
    cases h : throughRound (attempt solver candidates g) k with
    | some z => exact ⟨k, z.1, z.2, h, cost⟩
    | none =>
      have hm := lastMiss _ _ h
      unfold attempt at hm
      simp only [List.findSome?_eq_none_iff] at hm
      have bad := hm b₀ hb₀
      simp [hall, he] at bad
