import OMAReductions.R_mo_306499_R1
import Mathlib

open scoped BigOperators

namespace OMA.R_mo_306499_R1

/-- Above the exponent, every positive power of the root exceeds every divisor
of the exponent, and distinct powers contribute separate factors. -/
private lemma prod_union_eq {a g : ℕ} (ha : 1 < a) (hga : g < a) (hg : g ≠ 0) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) =
      (∏ x ∈ g.divisors, x) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisjoint : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have hle : a ^ e ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.dvd_of_mem_divisors hx)
    exact (not_le_of_gt hga) ((Nat.le_pow (Nat.pos_of_mem_properDivisors he)).trans hle)
  rw [Finset.prod_union hdisjoint, Finset.prod_image (Nat.pow_right_injective ha).injOn,
    Finset.prod_pow_eq_pow_sum]

/-- Every prime dividing the exponent occurs in the divisor product with
positive multiplicity less than the exponent. The product divides the factorial. -/
private lemma factorization_prod_divisors {g p : ℕ} (hg : g ≠ 0) (hp : p.Prime)
    (hpg : p ∣ g) :
    0 < (∏ x ∈ g.divisors, x).factorization p ∧ (∏ x ∈ g.divisors, x).factorization p < g := by
  let C := ∏ x ∈ g.divisors, x
  have hC : C ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hx => (Nat.pos_of_mem_divisors hx).ne'
  have hgdvd : g ∣ C := Finset.dvd_prod_of_mem id (Nat.mem_divisors_self g hg)
  have hCfac : C ∣ g.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    exact Finset.prod_dvd_prod_of_subset _ _ id fun x hx =>
      Finset.mem_Ico.mpr
        ⟨Nat.pos_of_mem_divisors hx,
          Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.dvd_of_mem_divisors hx))⟩
  have : Fact p.Prime := ⟨hp⟩
  have hbound : g.factorial.factorization p < g := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial_lt_of_ne_zero p hg
  exact ⟨(hp.dvd_iff_one_le_factorization hC).mp (hpg.trans hgdvd),
    lt_of_le_of_lt ((Nat.factorization_le_iff_dvd hC (Nat.factorial_ne_zero g)).mpr hCfac p) hbound⟩

/-- A nonzero integral sequence with ratio s / g forces g to divide s.
A prime occurring more often in g than in s would give a strictly
decreasing sequence of multiplicities. -/
private lemma dvd_of_mul_recurrence {g s : ℕ} (hg : g ≠ 0) (hs : s ≠ 0)
    {d : ℕ → ℕ} (hd0 : d 0 ≠ 0) (hd : ∀ i, g * d (i + 1) = s * d i) : g ∣ s := by
  have hdne (i : ℕ) : d i ≠ 0 := by
    induction i with
    | zero => exact hd0
    | succ i ih =>
      intro hi
      have h := hd i
      rw [hi, mul_zero] at h
      exact (mul_ne_zero hs ih) h.symm
  apply (Nat.factorization_le_iff_dvd hg hs).mp
  intro p
  apply le_of_not_gt
  intro hp
  apply not_strictAnti_of_wellFoundedLT (fun i => (d i).factorization p)
  apply strictAnti_nat_of_succ_lt
  intro i
  have h := congrArg (fun x : ℕ => x.factorization p) (hd i)
  simp only [Nat.factorization_mul hg (hdne (i + 1)), Nat.factorization_mul hs (hdne i),
    Finsupp.add_apply] at h
  omega

/-- Taking prime multiplicities turns the root recurrence into an affine
recurrence. Distinct initial roots give a nonzero difference at some prime. -/
private lemma no_divisor_recurrence {g : ℕ} (hg : 1 < g) {a : ℕ → ℕ}
    (ha : ∀ i, a i ≠ 0) (hne : a 1 ≠ a 0)
    (hstep : ∀ i, a (i + 1) ^ g = (∏ x ∈ g.divisors, x) * a i ^ (∑ e ∈ g.properDivisors, e)) :
    False := by
  let C := ∏ x ∈ g.divisors, x
  let s := ∑ e ∈ g.properDivisors, e
  have hg0 : g ≠ 0 := by omega
  have hC : C ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hx => (Nat.pos_of_mem_divisors hx).ne'
  have hs : s ≠ 0 :=
    (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hg,
      Nat.one_pos⟩).ne'
  change ∀ i, a (i + 1) ^ g = C * a i ^ s at hstep
  have hval (p i : ℕ) :
      g * (a (i + 1)).factorization p = C.factorization p + s * (a i).factorization p := by
    simpa only [Nat.factorization_mul hC (pow_ne_zero _ (ha i)), Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.add_apply, nsmul_eq_mul, Nat.cast_id] using
      congrArg (fun x : ℕ => x.factorization p) (hstep i)
  obtain ⟨p, hp⟩ : ∃ p, (a 1).factorization p ≠ (a 0).factorization p := by
    by_contra! hall
    exact hne (Nat.eq_of_factorization_eq (ha 1) (ha 0) hall)
  let d (i : ℕ) := Nat.dist ((a (i + 1)).factorization p) ((a i).factorization p)
  have hd (i : ℕ) : g * d (i + 1) = s * d i := by
    simpa only [d, Nat.dist_mul_left, Nat.dist_add_add_left] using
      congrArg₂ Nat.dist (hval p (i + 1)) (hval p i)
  have hgs : g ∣ s := dvd_of_mul_recurrence hg0 hs (fun hz => hp (Nat.eq_of_dist_eq_zero hz)) hd
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  obtain ⟨hqpos, hqlt⟩ := factorization_prod_divisors hg0 hq hqg
  have hqdvd : g ∣ C.factorization q + s * (a 0).factorization q := by
    rw [← hval q 0]
    exact dvd_mul_right _ _
  exact (not_le_of_gt hqlt) (Nat.le_of_dvd hqpos
    ((Nat.dvd_add_iff_left (hgs.mul_right ((a 0).factorization q))).mpr hqdvd))

end OMA.R_mo_306499_R1

open OMA.R_mo_306499_R1 in
theorem OMA.solution : OMA.R_mo_306499_R1.H2 := by
  classical
  intro f hf n _ ⟨K, g, hK⟩
  by_contra hrepeat
  have hne (i j : ℕ) (hij : i < j) : f^[i] n ≠ f^[j] n := by
    intro heq
    exact hrepeat ⟨i, j - i, by omega, by rw [Nat.add_sub_of_le hij.le, heq]⟩
  have hinj : Function.Injective (fun i : ℕ => f^[i] n) := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne _ _ hij heq).elim
    · exact hij
    · exact (hne _ _ hij heq.symm).elim
  have hg : 1 < g := by
    by_contra! hsmall
    obtain ⟨a, ha, he⟩ := hK K le_rfl
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · obtain ⟨b, _, hb⟩ := hK (K + 1) (by omega)
      exact hne K (K + 1) (by omega) (by rw [he, hb, pow_zero, pow_zero])
    · have hfixed : f 1 = 1 := by
        simpa [Nat.divisors_zero, Nat.properDivisors_zero] using hf a 0 ha
      have hnext : f^[K + 1] n = 1 := by
        rw [Function.iterate_succ_apply', he, hf a 1 ha]
        simp [Nat.divisors_one, Nat.properDivisors_one]
      exact hne (K + 1) (K + 1 + 1) (by omega)
        (by rw [Function.iterate_succ_apply' f (K + 1) n, hnext, hfixed])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually_gt_atTop (g ^ g))
  let L := max K N
  have hroots (i : ℕ) : ∃ a : ℕ,
      (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[L + i] n = a ^ g :=
    hK (L + i) ((le_max_left K N).trans (Nat.le_add_right L i))
  choose a ha he using hroots
  have hag (i : ℕ) : g < a i := by
    have h := hN (L + i) ((le_max_right K N).trans (Nat.le_add_right L i))
    change g ^ g < f^[L + i] n at h
    rw [he i] at h
    exact lt_of_not_ge fun hle => (not_le_of_gt h) (Nat.pow_le_pow_left hle g)
  have hstep (i : ℕ) :
      a (i + 1) ^ g = (∏ x ∈ g.divisors, x) * a i ^ (∑ e ∈ g.properDivisors, e) := by
    rw [← he (i + 1), ← Nat.add_assoc, Function.iterate_succ_apply', he i, hf _ _ (ha i)]
    exact prod_union_eq (hg.trans (hag i)) (hag i) (by omega)
  apply no_divisor_recurrence hg (fun i => (lt_of_le_of_lt (Nat.zero_le g) (hag i)).ne') ?_ hstep
  intro h
  apply hne L (L + 1) (by omega)
  have h0 := he 0
  rw [Nat.add_zero] at h0
  rw [h0, he 1, h]
