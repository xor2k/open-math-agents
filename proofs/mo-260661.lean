import OMAStatements.S_mo_260661

namespace OMA.Helper
open OMA.S_mo_260661

noncomputable section

instance : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2

lemma ex (n : ℕ) : ∃ z : L, z ^ (2^n) = algebraMap K L RatFunc.X :=
  IsAlgClosed.exists_pow_nat_eq _ (by positivity)

def xr (n : ℕ) : L := (ex n).choose
lemma xr_spec (n : ℕ) : xr n ^ (2^n) = algebraMap K L RatFunc.X := (ex n).choose_spec

lemma xr_ne (n : ℕ) : xr n ≠ 0 := by
  intro h
  have := xr_spec n
  rw [h, zero_pow (by positivity)] at this
  exact RatFunc.X_ne_zero ((map_eq_zero_iff _ (algebraMap K L).injective).mp this.symm)

lemma xr_fixed (n : ℕ) (σ : L ≃ₐ[K] L) : σ (xr n) = xr n := by
  have h1 : σ (xr n) ^ (2^n) = xr n ^ (2^n) := by
    rw [← map_pow, xr_spec, AlgEquiv.commutes]
  have h2 : (σ (xr n) - xr n) ^ (2^n) = 0 := by
    rw [sub_pow_char_pow, h1, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by positivity)).mp h2)

def xu (n : ℕ) : fixedUnits := ⟨Units.mk0 (xr n) (xr_ne n), fun σ => xr_fixed n σ⟩

lemma intDegree_pow (k : K) (hk : k ≠ 0) (m : ℕ) : (k ^ m).intDegree = m * k.intDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hk) hk, ih]; push_cast; ring

lemma key (n m : ℕ) (h : n < m) (k : K) (hk : k ≠ 0)
    (he : (RatFunc.X : K) = RatFunc.X ^ (2^(m-n)) * k ^ (2^m)) : False := by
  have := congrArg RatFunc.intDegree he
  rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ hk),
    intDegree_pow _ RatFunc.X_ne_zero, intDegree_pow _ hk, RatFunc.intDegree_X] at this
  obtain ⟨a, ha⟩ : ∃ a, m - n = a + 1 := ⟨m - n - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  rw [ha, hb, pow_succ, pow_succ] at this
  push_cast at this
  have h2 : (1:ℤ) = 2 * (2^a + 2^b * k.intDegree) := by linear_combination this
  omega

lemma key2 (n m : ℕ) (h : n < m) (k : K) (hk : k ≠ 0)
    (he : algebraMap K L k * xr n = xr m) : False := by
  apply key n m h k hk
  apply (algebraMap K L).injective
  have e1 : (algebraMap K L k * xr n) ^ (2^m) = xr m ^ (2^m) := by rw [he]
  rw [xr_spec, mul_pow] at e1
  have e2 : xr n ^ (2^m) = algebraMap K L RatFunc.X ^ (2^(m-n)) := by
    rw [← xr_spec, ← pow_mul, ← pow_add]
    congr 1
    congr 1; omega
  rw [map_mul, map_pow, map_pow, ← e2, mul_comm]
  exact e1.symm

end
end OMA.Helper

open OMA.Helper OMA.S_mo_260661 in
theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  have hL : ∀ n m : ℕ, n < m →
      (QuotientGroup.mk (xu n) : fixedUnits ⧸ restriction.range) ≠ QuotientGroup.mk (xu m) := by
    intro n m h he
    rw [QuotientGroup.eq] at he
    obtain ⟨k, hk⟩ := he
    have := congrArg (fun u : fixedUnits => ((u : Lˣ) : L)) hk
    simp [restriction, xu] at this
    apply key2 n m h (k : K) k.ne_zero
    rw [this]
    field_simp [xr_ne n]
  refine Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk (xu n) : fixedUnits ⧸ restriction.range)) ?_
  intro n m he
  rcases lt_trichotomy n m with h | h | h
  · exact absurd he (hL n m h)
  · exact h
  · exact absurd he.symm (hL m n h)
