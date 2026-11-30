import OMAStatements.S_mo_344252
import Mathlib

namespace OMA.P_mo_344252

open OMA.S_mo_344252

/-- Shift `c` by a multiple of `m` to make it coprime to `d`. -/
lemma exists_coprime_shift (c d m : ℕ) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ d → p ∣ m → False) :
    ∃ k : ℕ, (c + k * m).Coprime d := by
  let ps : Finset ℕ := {p ∈ d.primeFactors | ¬p ∣ c}
  use ps.prod id
  apply Nat.coprime_of_dvd
  intro p pp hp hpd
  by_cases hpc : p ∣ c
  · have h1 := Nat.dvd_sub hp hpc
    rw [add_comm, Nat.add_sub_cancel] at h1
    rcases pp.dvd_mul.mp h1 with h2 | h2
    · have ⟨q, hq, hq'⟩ := (pp.prime.dvd_finsetProd_iff id).mp h2
      rw [Finset.mem_filter, Nat.mem_primeFactors,
        ← (Nat.prime_dvd_prime_iff_eq pp hq.1.1).mp hq'] at hq
      exact hq.2 hpc
    · exact h p pp hpc hpd h2
  · have pps : p ∈ ps := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, hpd, hd⟩, hpc⟩
    have h1 := Nat.dvd_sub hp ((Finset.dvd_prod_of_mem id pps).mul_right m)
    rw [Nat.add_sub_cancel] at h1
    exact hpc h1

/-- The bottom row of a matrix of determinant one mod `m` lifts to a coprime pair. -/
lemma lift_row (m : ℕ) [NeZero m] (M : SL (ZMod m)) :
    ∃ c' d' : ℤ, IsCoprime c' d' ∧ (c' : ZMod m) = M.1 1 0 ∧ (d' : ZMod m) = M.1 1 1 := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (M.1 0 0)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (M.1 0 1)
  have hm : m ≠ 0 := NeZero.ne m
  have hcv : (((M.1 1 0).val : ℕ) : ZMod m) = M.1 1 0 := ZMod.natCast_zmod_val _
  have hdv : ((((M.1 1 1).val + m : ℕ)) : ZMod m) = M.1 1 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  generalize (M.1 1 0).val = c at hcv
  generalize hdd : (M.1 1 1).val + m = d at hdv
  have hd0 : d ≠ 0 := by omega
  have hz : ((a * (d : ℤ) - b * (c : ℤ) - 1 : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [ha, hb, hcv, hdv, hdet, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hprime : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ d → p ∣ m → False := by
    intro p pp hpc hpd hpm
    have h1 : (p : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hpc
    have h2 : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have h3 : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
    have h4 : (p : ℤ) ∣ a * (d : ℤ) - b * (c : ℤ) - (m : ℤ) * k :=
      Dvd.dvd.sub (Dvd.dvd.sub (Dvd.dvd.mul_left h2 a) (Dvd.dvd.mul_left h1 b))
        (Dvd.dvd.mul_right h3 k)
    have h5 : a * (d : ℤ) - b * (c : ℤ) - (m : ℤ) * k = ((1 : ℕ) : ℤ) := by
      push_cast; linarith
    rw [h5, Int.natCast_dvd_natCast] at h4
    exact pp.one_lt.ne' (Nat.dvd_one.mp h4)
  obtain ⟨t, ht⟩ := exists_coprime_shift c d m hd0 hprime
  refine ⟨((c + t * m : ℕ) : ℤ), (d : ℤ), Nat.isCoprime_iff_coprime.mpr ht, ?_, ?_⟩
  · rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hcv]
  · rw [Int.cast_natCast, hdv]

/-- Reduction mod `m` is onto. -/
lemma surj (m : ℕ) [NeZero m] (M : SL (ZMod m)) :
    ∃ A : SL ℤ, Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) A = M := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  obtain ⟨c', d', hcop, hc, hd⟩ := lift_row m M
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (M.1 0 0)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (M.1 0 1)
  obtain ⟨g, hg0, hg1⟩ := hcop.exists_SL2_row 1
  have hg : g.1 0 0 * d' - g.1 0 1 * c' = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    rw [← hg0, ← hg1]; exact this
  generalize g.1 0 0 = a0 at hg
  generalize g.1 0 1 = b0 at hg
  have hgz : (a0 : ZMod m) * M.1 1 1 - (b0 : ZMod m) * M.1 1 0 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod m) hg
    push_cast at this
    rw [hc, hd] at this
    exact this
  refine ⟨(⟨!![a0 + (a0 * b - b0 * a) * c', b0 + (a0 * b - b0 * a) * d'; c', d'], ?_⟩ : SL ℤ), ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hg
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · show ((a0 + (a0 * b - b0 * a) * c' : ℤ) : ZMod m) = M.1 0 0
      push_cast
      rw [ha, hb, hc]
      linear_combination (-(a0 : ZMod m)) * hdet + M.1 0 0 * hgz
    · show ((b0 + (a0 * b - b0 * a) * d' : ℤ) : ZMod m) = M.1 0 1
      push_cast
      rw [ha, hb, hd]
      linear_combination (-(b0 : ZMod m)) * hdet + M.1 0 1 * hgz
    · exact hc
    · exact hd

lemma surj' (m : ℕ+) : Function.Surjective (reduce m) := by
  intro M
  haveI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  exact surj (m : ℕ) M

lemma dense : DenseRange embed := by
  intro B
  rw [mem_closure_iff]
  intro o ho hBo
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ht B.1 hBo
  obtain ⟨A, hA⟩ := surj' (∏ n ∈ I, n) (B.1 (∏ n ∈ I, n))
  refine ⟨embed A, hsub ?_, ⟨A, rfl⟩⟩
  intro n hn
  have hdvd : (n : ℕ) ∣ ((∏ k ∈ I, k : ℕ+) : ℕ) :=
    PNat.dvd_iff.mp (Finset.dvd_prod_of_mem (fun k => k) hn)
  have hval : (embed A).1 n = B.1 n := by
    apply Subtype.ext
    ext i j
    have h := B.2 n (∏ k ∈ I, k) hdvd i j
    rw [← hA] at h
    rw [← h]
    change ((A.1 i j : ℤ) : ZMod (n : ℕ)) =
      ZMod.castHom hdvd (ZMod (n : ℕ)) ((A.1 i j : ℤ) : ZMod ((∏ k ∈ I, k : ℕ+) : ℕ))
    rw [map_intCast]
  rw [hval]
  exact (hu n hn).2

end OMA.P_mo_344252

theorem OMA.solution : type_of% @OMA.S_mo_344252.main :=
  ⟨fun _ => OMA.P_mo_344252.surj', fun _ => OMA.P_mo_344252.dense⟩
