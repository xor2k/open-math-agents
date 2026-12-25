import OMAStatements.S_mo_306553

namespace OMA.S_mo_306553.Sol1

theorem part1.{u1, u2, u3, u4, u5, u6} {A : ℤ → Type u1} {B : ℤ → Type u2} {C : ℤ → Type u3}
    {A' : ℤ → Type u4} {B' : ℤ → Type u5} {C' : ℤ → Type u6}
      [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
      [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
      {L : LongExactSeq A B C} {L' : LongExactSeq A' B' C'}
      (φ : LESMorphism L L')
      (hB : ∀ i, Function.Bijective (φ.mB i))
      (hC : ∀ i, Function.Bijective (φ.mC i)) :
      ∀ i, Function.Bijective (φ.mA i) := by
  intro i
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (L.g j) (L.d j) (L.f (j + 1)) (L.g (j + 1))
    (L'.g j) (L'.d j) (L'.f (j + 1)) (L'.g (j + 1))
    (φ.mB j) (φ.mC j) (φ.mA (j + 1)) (φ.mB (j + 1)) (φ.mC (j + 1))
    ?_ ?_ ?_ ?_ (L.exact_C j) (L.exact_A j) (L.exact_B (j + 1))
    (L'.exact_C j) (L'.exact_A j) (L'.exact_B (j + 1))
    (hB j).2 (hC j) (hB (j + 1)) (hC (j + 1)).1
  · ext x; simp [φ.comm_g]
  · ext x; simp [φ.comm_d]
  · ext x; simp [φ.comm_f]
  · ext x; simp [φ.comm_g]

theorem part2.{u, v} (k : Type u) [Field k] (n : ℕ)
      (V : ℕ → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, Module.Finite k (V i)]
      (δ : ∀ i, V i →ₗ[k] V (i + 1))
      (h0 : Function.Injective (δ 0))
      (hex : ∀ i, i < n → Function.Exact (δ i) (δ (i + 1)))
      (hn : Function.Surjective (δ n)) :
      ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ) = 0 := by
  have rn : ∀ i, (Module.finrank k (LinearMap.range (δ i)) : ℤ) +
      Module.finrank k (LinearMap.ker (δ i)) = Module.finrank k (V i) := by
    intro i; exact_mod_cast LinearMap.finrank_range_add_finrank_ker (δ i)
  have key : ∀ m, m ≤ n → ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      (Module.finrank k (V i) : ℤ) = (-1) ^ m * Module.finrank k (LinearMap.range (δ m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := rn 0
      rw [LinearMap.ker_eq_bot.2 h0, finrank_bot] at this
      simp [← this]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), ← rn (m + 1)]
      have : LinearMap.ker (δ (m + 1)) = LinearMap.range (δ m) :=
        (hex m (by omega)).linearMap_ker_eq
      rw [this, pow_succ]
      ring
  rw [Finset.sum_range_succ, key n le_rfl, LinearMap.range_eq_top.2 hn, finrank_top, pow_succ]
  ring

end OMA.S_mo_306553.Sol1

open OMA.S_mo_306553.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_306553.main :=
  ⟨fun φ hB hC => part1 φ hB hC, fun k _ n V _ _ _ δ h0 hex hn => part2 k n V δ h0 hex hn⟩
