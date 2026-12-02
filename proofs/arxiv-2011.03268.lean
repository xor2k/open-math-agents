import OMAStatements.S_arxiv_2011_03268
import Mathlib
open Finset
namespace H2011
def S (n x : ℕ) : ℕ := ∑ i ∈ range n, x ^ i

lemma S_mul (x a b : ℕ) : S (a * b) x = S a x * S b (x ^ a) := by
  induction b with
  | zero => simp [S]
  | succ b ih =>
    unfold S at *
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [pow_add, ← pow_mul]; ring

lemma S_dvd (x a b : ℕ) (h : a ∣ b) : S a x ∣ S b x := by
  obtain ⟨c, rfl⟩ := h; rw [S_mul]; exact dvd_mul_right _ _

lemma L1 (c x : ℕ) (h : (x : ZMod c) = 1) : c ∣ S c x := by
  rw [← ZMod.natCast_eq_zero_iff]; unfold S; push_cast; simp [h]

lemma L2 (c : ℕ) : ∀ j (x : ℕ), (x : ZMod c) = 1 → c ^ j ∣ S (c ^ j) x := by
  intro j; induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x h
    rw [pow_succ', S_mul]
    apply mul_dvd_mul (L1 c x h) (ih _ (by push_cast; simp [h]))

lemma Sgeom (x n : ℕ) (hx : 1 ≤ x) : (x - 1) * S n x = x ^ n - 1 := by
  have := geom_sum_mul (x : ℤ) n
  unfold S
  zify [hx, Nat.one_le_pow _ _ hx]
  linarith
end H2011
open H2011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq _ hqp d N' q' hd _ _ k _
  change N ∣ S _ p
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l v hl hv
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · simp
  have hlN : l ∣ N := (dvd_pow_self l hv0.ne').trans hv
  by_cases hlp : l ∣ p - 1
  · have h1p : 1 ≡ p [MOD l] := (Nat.modEq_iff_dvd' hp1).mpr hlp
    have hql : q ≡ p [MOD l] := Nat.ModEq.of_dvd hlN hqp
    have hlq : l ∣ q - 1 := (Nat.modEq_iff_dvd' hq).mp (h1p.trans hql.symm)
    have hld : l ∣ d := hd ▸ Nat.dvd_gcd hlN hlq
    have h3 : l ^ (v+1) ∣ N * d ^ (k+1) := by
      rw [pow_succ]; exact mul_dvd_mul hv (hld.trans (dvd_pow_self d (by omega)))
    have h4 : l ^ v ∣ Nat.totient (N * d ^ (k+1)) := by
      have := Nat.totient_dvd_of_dvd h3
      rw [Nat.totient_prime_pow_succ hl] at this
      exact (dvd_mul_right _ _).trans this
    refine (L2 l v p ?_).trans (S_dvd p _ _ h4)
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1p
    simpa using this.symm
  · have hc : Nat.Coprime (l ^ v) (p - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlp)
    apply hc.dvd_of_dvd_mul_left
    rw [Sgeom p _ hp1]
    refine hv.trans ?_
    have hf : N.totient ∣ (N * d ^ (k+1)).totient := Nat.totient_dvd_of_dvd (dvd_mul_right _ _)
    obtain ⟨c, hc'⟩ := hf
    have hm : p ^ (N * d ^ (k+1)).totient ≡ 1 [MOD N] := by
      rw [hc', pow_mul]
      simpa using (Nat.ModEq.pow_totient hpN).pow c
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp1)).mp hm.symm
