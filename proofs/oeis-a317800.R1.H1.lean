import OMAReductions.R_oeis_a317800_R1
import Mathlib

/-! Integrality for the generating series of A317800. -/

namespace OMA.A317800Integrality

open PowerSeries
open OMA.S_oeis_a317800

private def integers : Subring ℚ := (Int.castRingHom ℚ).range

private theorem integral_lift {f : PowerSeries ℚ} (h : ∀ i, coeff i f ∈ integers) :
    ∃ L : PowerSeries ℤ, map (Int.castRingHom ℚ) L = f := by
  have hz (i : ℕ) : ∃ z : ℤ, (z : ℚ) = coeff i f := RingHom.mem_range.mp (h i)
  choose z hz using hz
  exact ⟨mk z, PowerSeries.ext fun i => by simpa using hz i⟩

private theorem integral_subst {f b : PowerSeries ℚ} (b₀ : b.constantCoeff = 0)
    (hf : ∀ i, coeff i f ∈ integers) (hb : ∀ i, coeff i b ∈ integers) (i : ℕ) :
    coeff i (subst b f) ∈ integers := by
  obtain ⟨P, rfl⟩ := integral_lift hf
  obtain ⟨Q, rfl⟩ := integral_lift hb
  have q₀ : Q.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply] at b₀ ⊢
    simpa using b₀
  have e : map (Int.castRingHom ℚ) (subst Q P) =
      subst (map (Int.castRingHom ℚ) Q) (map (Int.castRingHom ℚ) P) :=
    map_subst (HasSubst.of_constantCoeff_zero' q₀) P
  rw [← e, coeff_map]
  exact RingHom.mem_range_self _ _

private theorem integral_coeff_X (n : ℕ) : coeff n (X : PowerSeries ℚ) ∈ integers := by
  rw [coeff_X]
  split_ifs
  · exact integers.one_mem
  · exact integers.zero_mem

/-- The coefficient of degree `n` in `s² (1 + 2c)` uses only lower coefficients when `s(0)=0`. -/
private theorem integral_quadratic_coeff {s c : PowerSeries ℚ} {n : ℕ}
    (s₀ : s.constantCoeff = 0) (hs : ∀ i < n, coeff i s ∈ integers)
    (hc : ∀ i < n, coeff i c ∈ integers) :
    coeff n (s ^ 2 * (1 + 2 * c)) ∈ integers := by
  rw [coeff_mul]
  apply integers.sum_mem
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : i = 0
  · subst i
    simp [coeff_zero_eq_constantCoeff, s₀, integers.zero_mem]
  apply integers.mul_mem
  · rw [pow_two, coeff_mul]
    apply integers.sum_mem
    rintro ⟨u, v⟩ huv
    have huv' : u + v = i := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    by_cases hu : u = 0
    · subst u
      simp [coeff_zero_eq_constantCoeff, s₀, integers.zero_mem]
    by_cases hv : v = 0
    · subst v
      simp [coeff_zero_eq_constantCoeff, s₀, integers.zero_mem]
    exact integers.mul_mem (hs u (by omega)) (hs v (by omega))
  · rw [two_mul, map_add, map_add, coeff_one]
    exact integers.add_mem (by split_ifs <;> first | exact integers.one_mem | exact integers.zero_mem)
      (integers.add_mem (hc j (by omega)) (hc j (by omega)))

private noncomputable def below (n : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun i => if i < n then coeff i f else 0

private theorem coeff_below (n i : ℕ) (f : PowerSeries ℚ) :
    coeff i (below n f) = if i < n then coeff i f else 0 := coeff_mk _ _

private theorem integral_below {n : ℕ} {f : PowerSeries ℚ}
    (hf : ∀ i < n, coeff i f ∈ integers) (i : ℕ) : coeff i (below n f) ∈ integers := by
  rw [coeff_below]
  split_ifs with h
  · exact hf i h
  · exact integers.zero_mem

private theorem below_constantCoeff {n : ℕ} {f : PowerSeries ℚ} (hf : f.constantCoeff = 0) :
    (below n f).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_below, coeff_zero_eq_constantCoeff, hf]
  simp

private theorem dvd_sub_below (n : ℕ) (f : PowerSeries ℚ) :
    (X : PowerSeries ℚ) ^ n ∣ f - below n f := by
  rw [X_pow_dvd_iff]
  intro i hi
  simp [coeff_below, hi]

private theorem coeff_pow_lt {b : PowerSeries ℚ} (b₀ : b.constantCoeff = 0) {m k : ℕ}
    (h : m < k) : coeff m (b ^ k) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr b₀) k) m h

private theorem coeff_pow_diagonal {b : PowerSeries ℚ} (b₀ : b.constantCoeff = 0)
    (b₁ : coeff 1 b = 1) (k : ℕ) : coeff k (b ^ k) = 1 := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr b₀
  have hu : u.constantCoeff = 1 := by simpa [coeff_zero_eq_constantCoeff] using b₁
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
  simp [hu]

private theorem coeff_pow_next {b : PowerSeries ℚ} (b₀ : b.constantCoeff = 0)
    (b₁ : coeff 1 b = 1) (k : ℕ) : coeff (k + 1) (b ^ k) = (k : ℚ) * coeff 2 b := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr b₀
  have hu : u.constantCoeff = 1 := by simpa [coeff_zero_eq_constantCoeff] using b₁
  rw [mul_pow, coeff_X_pow_mul', if_pos (by omega), show k + 1 - k = 1 by omega, coeff_one_pow]
  simp [hu, show (2 : ℕ) = 1 + 1 by rfl]

private theorem coeff_subst_range {b : PowerSeries ℚ} (b₀ : b.constantCoeff = 0)
    (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (subst b f) = ∑ k ∈ Finset.range (m + 1), coeff k f * coeff m (b ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' b₀)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
  by_contra! h
  exact hk (by simp [coeff_pow_lt b₀ (show m < k by omega)])

/-- Through degree `n+1`, changing the argument by a term of order `n` affects only
    the linear and quadratic terms of the outer series. -/
private theorem coeff_subst_change_arg {b q f : PowerSeries ℚ} {n m : ℕ}
    (b₀ : b.constantCoeff = 0) (q₀ : q.constantCoeff = 0)
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hm' : m ≤ n + 1)
    (h : (X : PowerSeries ℚ) ^ n ∣ b - q) :
    coeff m (subst b f - subst q f) =
      coeff 1 f * coeff m (b - q) + coeff 2 f * coeff m (b ^ 2 - q ^ 2) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr b₀
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr q₀
  have d : (X : PowerSeries ℚ) ^ (n - 1) ∣ u - v := by
    rw [X_pow_dvd_iff]
    intro i hi
    have e := X_pow_dvd_iff.mp h (i + 1) (by omega)
    simpa [hu, hv] using e
  have hpow (k : ℕ) (hk : 3 ≤ k) : coeff m (b ^ k - q ^ k) = 0 := by
    have hd := mul_dvd_mul (dvd_refl ((X : PowerSeries ℚ) ^ k))
      (d.trans (sub_dvd_pow_sub_pow u v k))
    rw [← pow_add, mul_sub, ← mul_pow, ← mul_pow, ← hu, ← hv] at hd
    exact X_pow_dvd_iff.mp hd m (by omega)
  rw [map_sub, coeff_subst_range b₀, coeff_subst_range q₀, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← map_sub]
  have hs : ({1, 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hs (fun k _ hk => ?_)]
  · simp
  · have h1 : k ≠ 1 := fun e => hk (by simp [e])
    have h2 : k ≠ 2 := fun e => hk (by simp [e])
    by_cases h0 : k = 0
    · simp [h0]
    · simp [hpow k (by omega)]

/-- The first two degrees where truncating both arguments can change a composition. -/
private theorem coeff_subst_truncate {f b : PowerSeries ℚ} {n : ℕ} (hn : 3 ≤ n)
    (f₁ : coeff 1 f = 1) (f₂ : coeff 2 f = 1)
    (b₀ : b.constantCoeff = 0) (b₁ : coeff 1 b = 1) :
    let P := below n f
    let Q := below n b
    coeff n (subst b f - subst Q P) = coeff n f + coeff n b ∧
    coeff (n + 1) (subst b f - subst Q P) =
      coeff (n + 1) f + (n : ℚ) * coeff 2 b * coeff n f +
        coeff (n + 1) b + 2 * coeff n b := by
  let P := below n f
  let Q := below n b
  change coeff n (subst b f - subst Q P) = _ ∧ coeff (n + 1) (subst b f - subst Q P) = _
  have q₀ : Q.constantCoeff = 0 := below_constantCoeff b₀
  have q₁ : coeff 1 Q = 1 := by simp [Q, coeff_below, show 1 < n by omega, b₁]
  have p₁ : coeff 1 P = 1 := by simp [P, coeff_below, show 1 < n by omega, f₁]
  have p₂ : coeff 2 P = 1 := by simp [P, coeff_below, show 2 < n by omega, f₂]
  have hQ : (X : PowerSeries ℚ) ^ n ∣ b - Q := dvd_sub_below n b
  have hsplit : subst b f - subst Q P = subst b (f - P) + (subst b P - subst Q P) := by
    rw [subst_sub (HasSubst.of_constantCoeff_zero' b₀)]
    abel
  have htail (k : ℕ) (hk : n ≤ k) : coeff k (f - P) = coeff k f := by
    simp [P, coeff_below, not_lt.mpr hk]
  have harg (k : ℕ) (hk : n ≤ k) : coeff k (b - Q) = coeff k b := by
    simp [Q, coeff_below, not_lt.mpr hk]
  have hsmall (m : ℕ) : ∑ k ∈ Finset.range n, coeff k (f - P) * coeff m (b ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [P, coeff_below, Finset.mem_range.mp hk]
  have houter₀ : coeff n (subst b (f - P)) = coeff n f := by
    rw [coeff_subst_range b₀, Finset.sum_range_succ, hsmall, zero_add, htail n le_rfl,
      coeff_pow_diagonal b₀ b₁, mul_one]
  have houter₁ : coeff (n + 1) (subst b (f - P)) =
      coeff (n + 1) f + (n : ℚ) * coeff 2 b * coeff n f := by
    rw [coeff_subst_range b₀, Finset.sum_range_succ, Finset.sum_range_succ, hsmall, zero_add,
      htail n le_rfl, htail (n + 1) (by omega), coeff_pow_diagonal b₀ b₁,
      coeff_pow_next b₀ b₁, mul_one]
    ring
  have hQ' := hQ
  obtain ⟨t, ht⟩ := hQ'
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr (show (b + Q).constantCoeff = 0 by simp [b₀, q₀])
  have ht₀ : t.constantCoeff = coeff n b := by
    have e := congrArg (coeff n) ht
    rw [harg n le_rfl, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff] at e
    exact e.symm
  have hu₀ : u.constantCoeff = 2 := by
    have e := congrArg (coeff 1) hu
    rw [map_add, b₁, q₁] at e
    simpa [coeff_zero_eq_constantCoeff, one_add_one_eq_two] using e.symm
  have hsq : b ^ 2 - Q ^ 2 = X ^ (n + 1) * (t * u) := by
    calc
      _ = (b - Q) * (b + Q) := by ring
      _ = _ := by rw [ht, hu, pow_succ]; ring
  have hinner (m : ℕ) (hm : n ≤ m) (hm' : m ≤ n + 1) :
      coeff m (subst b P - subst Q P) = coeff m b + coeff m (b ^ 2 - Q ^ 2) := by
    rw [coeff_subst_change_arg b₀ q₀ (by omega) (by omega) hm' hQ,
      p₁, p₂, one_mul, one_mul, harg m hm]
  constructor
  · rw [hsplit, map_add, houter₀, hinner n le_rfl (by omega), hsq, coeff_X_pow_mul']
    simp [show ¬ n + 1 ≤ n by omega]
  · rw [hsplit, map_add, houter₁, hinner (n + 1) (by omega) le_rfl, hsq,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, ht₀, hu₀]
    ring

/-- Substituting `A` into the even-part identity makes the even part a fixed point
    with an integral coefficient recursion. The compositional square is `X + 2T`
    for this fixed point `T`. -/
private theorem integral_comp_square {A S E : PowerSeries ℚ}
    (a₀ : A.constantCoeff = 0) (a₁ : coeff 1 A = 1)
    (s₀ : S.constantCoeff = 0) (e₀ : E.constantCoeff = 0)
    (parts : S + E = A) (he : E = S ^ 2 * (1 + 2 * E))
    (hinv : subst (S - E) A = X) (n : ℕ) : coeff n (subst A A) ∈ integers := by
  have hA := HasSubst.of_constantCoeff_zero' a₀
  let B := S - E
  have b₀ : B.constantCoeff = 0 := by simp [B, s₀, e₀]
  have hB := HasSubst.of_constantCoeff_zero' b₀
  have au : IsUnit (coeff 1 A) := by simp [a₁]
  let I := A.substInvOfIsUnit au
  have hIA : subst A I = X := subst_substInvOfIsUnit_left A a₀ au
  change subst B A = X at hinv
  have eqB : B = I := by
    calc
      B = subst B X := (subst_X hB).symm
      _ = subst B (subst A I) := by rw [hIA]
      _ = I := by rw [subst_comp_subst_apply hA hB I, hinv, X_subst]
  have hleft : subst A B = X := by rw [eqB, hIA]
  let T : PowerSeries ℚ := subst A E
  have t₀ : T.constantCoeff = 0 := constantCoeff_subst_eq_zero a₀ E e₀
  have hst : subst A S = X + T := by
    change subst A (S - E) = X at hleft
    rw [subst_sub hA] at hleft
    exact sub_eq_iff_eq_add.mp hleft
  have ht : T = (X + T) ^ 2 * (1 + 2 * T) := by
    have e := congrArg (substAlgHom (R := ℚ) hA) he
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, coe_substAlgHom] at e
    rw [hst] at e
    exact e
  have hT (i : ℕ) : coeff i T ∈ integers := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [ht]
      exact integral_quadratic_coeff (by simp [t₀])
        (fun j hj => by
          rw [map_add]
          exact integers.add_mem (integral_coeff_X j) (ih j hj)) ih
  have hsquare : subst A A = X + (T + T) := by
    calc
      subst A A = subst A (S + E) := congrArg (subst A) parts.symm
      _ = X + (T + T) := by rw [subst_add hA, hst, add_assoc]
  rw [hsquare, map_add, map_add]
  exact integers.add_mem (integral_coeff_X n) (integers.add_mem (hT n) (hT n))

private theorem solution_coeff_integral {A : PowerSeries ℚ} (h : IsSol A) (n : ℕ) :
    coeff n A ∈ integers := by
  obtain ⟨a₀, a₁, heq, hinv⟩ := h
  let S := oddPart A
  let E := evenPart A
  let B := S - E
  change E = S ^ 2 * (1 + 2 * E) at heq
  change subst B A = X at hinv
  have hs (i : ℕ) : coeff i S = if Even i then 0 else coeff i A := coeff_mk _ _
  have he (i : ℕ) : coeff i E = if Even i then coeff i A else 0 := coeff_mk _ _
  have a₀' : coeff 0 A = 0 := by simpa [coeff_zero_eq_constantCoeff] using a₀
  have s₀ : S.constantCoeff = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [hs]
  have e₀ : E.constantCoeff = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [he, a₀']
  have s₁ : coeff 1 S = 1 := by simp [hs, a₁]
  have b₀ : B.constantCoeff = 0 := by simp [B, s₀, e₀]
  have hb_even {i : ℕ} (hi : Even i) : coeff i B = -coeff i A := by simp [B, hs, he, hi]
  have hb_odd {i : ℕ} (hi : ¬ Even i) : coeff i B = coeff i A := by simp [B, hs, he, hi]
  have b₁ : coeff 1 B = 1 := by rw [hb_odd (by decide), a₁]
  have a₂ : coeff 2 A = 1 := by
    obtain ⟨U, hU⟩ := X_dvd_iff.mpr s₀
    have u₀ : U.constantCoeff = 1 := by simpa [hU, coeff_zero_eq_constantCoeff] using s₁
    have e₂ : coeff 2 E = coeff 2 A := by simp [he]
    rw [← e₂, heq, hU, mul_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff]
    simp [u₀, e₀]
  have b₂ : coeff 2 B = -1 := by rw [hb_even (by decide), a₂]
  have parts : S + E = A := by
    ext i
    by_cases hi : Even i <;> simp [hs, he, hi]
  have hsquare := integral_comp_square a₀ a₁ s₀ e₀ parts heq hinv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hS (i : ℕ) (hi : i < n) : coeff i S ∈ integers := by
      rw [hs]
      split_ifs
      · exact integers.zero_mem
      · exact ih i hi
    have hE (i : ℕ) (hi : i < n) : coeff i E ∈ integers := by
      rw [he]
      split_ifs
      · exact ih i hi
      · exact integers.zero_mem
    by_cases hne : Even n
    · rw [← show coeff n E = coeff n A by simp [he, hne], heq]
      exact integral_quadratic_coeff s₀ hS hE
    by_cases h1 : n = 1
    · rw [h1, a₁]
      exact integers.one_mem
    have hn : 3 ≤ n := by
      by_contra! hlt
      have hn' : n = 0 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl <;> exact hne (by decide)
    have h2a : 2 * coeff n A ∈ integers := by
      have h := (coeff_subst_truncate (f := A) (b := A) hn a₁ a₂ a₀ a₁).1
      change coeff n (subst A A - subst (below n A) (below n A)) = _ at h
      rw [two_mul, ← h, map_sub]
      exact integers.sub_mem (hsquare n)
        (integral_subst (below_constantCoeff a₀) (integral_below ih) (integral_below ih) n)
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hne
    have hnext : Even (n + 1) := ⟨j + 1, by omega⟩
    have hOddMultiple : (2 - (n : ℚ)) * coeff n A ∈ integers := by
      have h := (coeff_subst_truncate (f := A) (b := B) hn a₁ a₂ b₀ b₁).2
      change coeff (n + 1) (subst B A - subst (below n B) (below n A)) = _ at h
      rw [hinv, hb_even hnext, hb_odd hne, b₂] at h
      have h' : coeff (n + 1) (X - subst (below n B) (below n A)) =
          (2 - (n : ℚ)) * coeff n A := h.trans (by ring)
      rw [← h', map_sub]
      exact integers.sub_mem (integral_coeff_X (n + 1))
        (integral_subst (below_constantCoeff b₀) (integral_below ih)
          (integral_below (fun i hi => by
            rw [show coeff i B = coeff i S - coeff i E by simp [B]]
            exact integers.sub_mem (hS i hi) (hE i hi))) (n + 1))
    have hj' : (n : ℚ) = 2 * (j : ℚ) + 1 := by exact_mod_cast hj
    have hcomb : coeff n A = (2 - (n : ℚ)) * coeff n A + (j : ℚ) * (2 * coeff n A) := by
      rw [hj']
      ring
    rw [hcomb]
    exact integers.add_mem hOddMultiple (integers.mul_mem (natCast_mem integers j) h2a)

end OMA.A317800Integrality

theorem OMA.solution : OMA.R_oeis_a317800_R1.H1 := by
  intro A h
  exact OMA.A317800Integrality.integral_lift (OMA.A317800Integrality.solution_coeff_integral h)
