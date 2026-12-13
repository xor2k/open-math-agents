import OMAStatements.S_mo_343823
import Mathlib

open OMA.S_mo_343823
open Polynomial

namespace BezoutProof

private theorem coeff_power {R : Type*} [CommRing R] (d k : ℕ) :
    (((1 - X : Polynomial R) ^ d).coeff k) = (-1 : R) ^ k * (d.choose k : R) := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ d ih =>
    rw [pow_succ', sub_mul, one_mul, coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_X_mul, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem leading {R : Type} [CommRing R] (d : ℕ) :
    codimFiltration 2 (hypClass (R := R) d - (d : R) • X) := by
  rw [codimFiltration, X_pow_dvd_iff]
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;>
    simp [hypClass, coeff_power, smul_eq_C_mul, coeff_one, Nat.choose_one_right]

private theorem mul_leading {R : Type} [CommRing R] (p q : ℕ)
    (y z : Polynomial R) (a b : R)
    (hy : k0Eq p y (a • X ^ p)) (hz : k0Eq q z (b • X ^ q)) :
    k0Eq (p + q) (y * z) ((a * b) • X ^ (p + q)) := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨v, hv⟩ := hz
  rw [sub_eq_iff_eq_add] at hu hv
  refine ⟨C a * v + C b * u + X * u * v, ?_⟩
  rw [hu, hv]
  simp only [smul_eq_C_mul, map_mul, pow_add, pow_one]
  ring

private theorem product_leading {R : Type} [CommRing R] (r : ℕ) (d : Fin r → ℕ) :
    k0Eq r (∏ i : Fin r, hypClass (R := R) (d i))
      ((∏ i : Fin r, (d i : R)) • X ^ r) := by
  induction r with
  | zero => simp [k0Eq]
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h : k0Eq 1 (hypClass (R := R) (d 0)) ((d 0 : R) • X ^ 1) := by
      simpa only [k0Eq, codimFiltration, pow_one] using (leading (R := R) (d 0))
    simpa only [Nat.one_add] using
      (mul_leading 1 r _ _ _ _ h (ih (fun i => d i.succ)))

private theorem euler_congr (n : ℕ) (p q : Polynomial ℤ) (h : k0Eq n p q) :
    eulerChar n p = eulerChar n q := by
  apply Finset.sum_congr rfl
  intro k hk
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using
    (X_pow_dvd_iff.mp h k (Finset.mem_range.mp hk)))

private theorem euler_monomial (n : ℕ) (a : ℤ) : eulerChar n (a • X ^ n) = a := by
  unfold eulerChar
  rw [Finset.sum_eq_single n]
  · simp [smul_eq_C_mul]
  · intro k _ h
    simp [smul_eq_C_mul, h]
  · simp

private theorem euler_product (n : ℕ) (d : Fin n → ℕ) :
    eulerChar n (∏ i : Fin n, hypClass (R := ℤ) (d i)) = ∏ i : Fin n, (d i : ℤ) :=
  (euler_congr n _ _ (product_leading n d)).trans (euler_monomial n _)

private theorem euler_sub (n : ℕ) (p q : Polynomial ℤ) :
    eulerChar n (p - q) = eulerChar n p - eulerChar n q := by
  simp only [eulerChar, coeff_sub, Finset.sum_sub_distrib]

private theorem euler_shift (n : ℕ) (p : Polynomial ℤ) :
    eulerChar n ((1 - X) * p) = p.coeff n := by
  rw [sub_mul, one_mul, euler_sub]
  unfold eulerChar
  rw [Finset.sum_range_succ (fun k => p.coeff k), Finset.sum_range_succ']
  simp [coeff_X_mul]

private theorem euler_power (n d : ℕ) :
    eulerChar n ((1 - X : Polynomial ℤ) ^ (d + 1)) = (-1 : ℤ) ^ n * (d.choose n : ℤ) := by
  rw [pow_succ', euler_shift, coeff_power]

private theorem torsion {G : Type} [AddCommGroup G] (φ : ℕ × List ℕ → G)
    (ha : ∀ r₁ r₂ ms₁ ms₂, φ (r₁ + r₂, ms₁ ++ ms₂) = φ (r₁, ms₁) + φ (r₂, ms₂))
    (ht : ∀ m : ℕ, 0 < m → φ (1, []) = φ (1, []) + φ (0, [m]))
    (r : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 0 < m) : φ (r, ms) = φ (r, []) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm : φ (0, [m]) = 0 :=
      add_left_cancel ((ht m (h m (by simp))).symm.trans (add_zero _).symm)
    calc
      φ (r, m :: ms) = φ (0, [m]) + φ (r, ms) := by simpa using ha 0 r [m] ms
      _ = φ (r, []) := by
        rw [hm, zero_add]
        exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

end BezoutProof

open BezoutProof in
theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨@leading, @product_leading⟩, ?_, ⟨euler_congr, euler_product, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, @torsion⟩⟩
  · intro R _ n p q h y z rY rZ a b hy hY hz hZ
    subst n
    apply mul_leading
    · simpa [k0Eq, hy, codimFiltration] using hY
    · simpa [k0Eq, hz, codimFiltration] using hZ
  · intro n m hm hmn
    cases m with
    | zero => omega
    | succ d => rw [euler_power, Nat.choose_eq_zero_of_lt (by omega : d < n), Nat.cast_zero, mul_zero]
  · intro n
    simp [euler_power]
  · intro n d hd
    cases d with
    | zero => omega
    | succ d =>
      rw [hypClass, euler_sub, euler_power]
      congr 1
      simp [eulerChar, coeff_one]
  · intro n d hd h
    have hp : (0 : ℤ) < ∏ i : Fin n, (d i : ℤ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hd i)
    have he := (euler_congr n _ _ h).symm.trans (euler_product n d)
    simp [eulerChar] at he
    omega
  · intro m hm
    refine ⟨?_, ZMod.intCast_surjective, ?_⟩
    · intro x y he
      exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hm)) he
    · intro x
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact exists_congr (fun _ => eq_comm)
  · intro m hm
    let : Fact (1 < m) := ⟨hm⟩
    exact zero_ne_one
