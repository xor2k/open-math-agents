import OMAStatements.S_mo_365392
import Mathlib

namespace OMA.H365392
open OMA.S_mo_365392 Nat

lemma chain_prime {p s ks} (h : GapChain p s ks) : p.Prime := by
  cases h with
  | single _ hp _ => exact hp
  | step hp _ _ _ _ _ => exact hp

lemma chain_sum {p s ks} (h : GapChain p s ks) : s = p + 2 * ks.sum ∧ ∀ k ∈ ks, 0 < k := by
  induction h with
  | single => simp
  | step hp ho hk he hgap tail ih =>
    refine ⟨?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · intro k hk'
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | h
      · exact hk
      · exact ih.2 k h

lemma chain_twin {p s ks} (h : GapChain p s ks) (h1 : 1 ∈ ks) : ∃ q ≥ p, q.Prime ∧ (q+2).Prime := by
  induction h with
  | single => simp at h1
  | @step p q s k ks hp ho hk he hgap tail ih =>
    simp only [List.mem_cons] at h1
    rcases h1 with h | h
    · refine ⟨p, le_refl _, hp, ?_⟩
      have := chain_prime tail
      subst h; rw [he] at this; simpa using this
    · obtain ⟨q', hq', h2⟩ := ih h
      exact ⟨q', by omega, h2⟩

lemma gw1 : gapWeight 1 = 2 := by simp [gapWeight, nth_prime_zero_eq_two]

lemma gw_odd (k : ℕ) (hk : 2 ≤ k) : Odd (gapWeight k) := by
  unfold gapWeight
  have hp := Nat.prime_nth_prime (k - 1)
  have hlt : nth Nat.Prime 0 < nth Nat.Prime (k - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [nth_prime_zero_eq_two] at hlt
  exact hp.odd_of_ne_two (by omega)

lemma gw_ge (k : ℕ) (hk : 1 ≤ k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have := Nat.add_two_le_nth_prime (k - 1)
  omega

lemma nth_ge (j : ℕ) : 5 + j ≤ nth Nat.Prime (2 + j) := by
  induction j with
  | zero => simp [nth_prime_two_eq_five]
  | succ j ih =>
    have : nth Nat.Prime (2 + j) < nth Nat.Prime (2 + (j+1)) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    omega

lemma gw_ge3 (k : ℕ) (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  unfold gapWeight
  have := nth_ge (k - 3)
  have e : 2 + (k - 3) = k - 1 := by omega
  rw [e] at this
  omega

lemma prod_ge (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) : 1 + L.sum ≤ (L.map gapWeight).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have ha := gw_ge a (hL a (by simp))
    have ih' := ih (fun k hk => hL k (by simp [hk]))
    have := Nat.mul_le_mul ha ih'
    have h2 : 1 + (a + L.sum) ≤ (a + 1) * (1 + L.sum) := by
      have := Nat.zero_le (a * L.sum)
      ring_nf; omega
    omega

lemma prod_odd (L : List ℕ) (hL : ∀ k ∈ L, 2 ≤ k) : Odd (L.map gapWeight).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (gw_odd a (hL a (by simp))).mul (ih (fun k hk => hL k (by simp [hk])))

lemma key (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) (h : (L.map gapWeight).prod = 2 * L.sum) :
    1 ∈ L ∧ L.sum ≤ 3 := by
  have h1 : 1 ∈ L := by
    by_contra hn
    have := prod_odd L (fun k hk => by
      have := hL k hk
      rcases Nat.lt_or_ge k 2 with h' | h'
      · exact absurd (show k = 1 by omega ▸ hk) hn
      · exact h')
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr this) (even_two_mul _)
  refine ⟨h1, ?_⟩
  have hp := List.perm_cons_erase h1
  rw [List.Perm.prod_eq (hp.map gapWeight), List.Perm.sum_eq hp] at h
  have hL' : ∀ k ∈ L.erase 1, 0 < k := fun k hk => hL k (List.mem_of_mem_erase hk)
  rw [List.Perm.sum_eq hp]
  generalize L.erase 1 = M at h hL'
  simp only [List.map_cons, List.prod_cons, List.sum_cons, gw1] at h ⊢
  match M, hL', h with
  | [], _, _ => simp
  | [a], hM, h =>
    simp at h ⊢
    by_contra hc
    have := gw_ge3 a (by omega)
    omega
  | a :: b :: M, hM, h =>
    exfalso
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at h
    have ha := gw_ge a (hM a (by simp))
    have hb := hM b (by simp)
    have ih := prod_ge (b :: M) (fun k hk => hM k (by simp_all))
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at ih
    have ha0 := hM a (by simp)
    have hm := Nat.mul_le_mul ha ih
    have h2 : 1 + (a + (b + M.sum)) < (a + 1) * (1 + (b + M.sum)) := by
      have := Nat.mul_le_mul (show 1 ≤ a by omega) (show 1 ≤ b + M.sum by omega)
      ring_nf; ring_nf at this; omega
    omega

end OMA.H365392

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  open OMA.S_mo_365392 OMA.H365392 in
  constructor
  · intro H N
    obtain ⟨n, hn, h4, hnp, r, hs, hr, hc, hprod⟩ := H (N + 3)
    obtain ⟨hsum, hpos⟩ := chain_sum hc
    have hpr := hr.1.2.1.two_le
    obtain ⟨h1, h3⟩ := key hs hpos (by rw [hprod]; omega)
    obtain ⟨q, hq, h⟩ := chain_twin hc h1
    exact ⟨q, by omega, h⟩
  · intro H N
    obtain ⟨p, hp, hpr, hp2⟩ := H N
    have hp2' : p ≠ 2 := by rintro rfl; norm_num at hp2
    have hodd := hpr.odd_of_ne_two hp2'
    have h3 := hpr.two_le
    have hnp : ¬ (p + 1).Prime := by
      intro h
      have := (h.even_iff).mp (by exact hodd.add_one)
      omega
    refine ⟨p + 1, by omega, by omega, hnp, 1, [1], ⟨⟨by norm_num, by simpa using hpr, by simpa using hp2⟩, fun s hs => hs.1⟩, ?_, by simp [gw1]⟩
    have e1 : p + 1 - 1 = p := by omega
    rw [e1]
    refine GapChain.step hpr (by omega) (by norm_num) (q := p + 2) (by ring) ?_ (GapChain.single _ hp2 (by omega))
    intro j hj1 hj2
    have : j = p + 1 := by omega
    subst this; exact hnp
