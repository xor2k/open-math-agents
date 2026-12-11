import OMAReductions.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1
import Mathlib

-- Step H1 of wp-halperin-conjecture-on-rational-serre-spectral-sequences-of-certain-fibrations.R1
-- Complete resolution of Halperin's Conjecture for ranks n = 2 and n = 3 (Lupton 1990)
-- Adapted helper lemmas from PR #121175 by @hulkholden (Apache-2.0)

namespace HalperinBase

open MvPolynomial
open scoped Pointwise

/-- Rank `n = 3` with sorted even positive weights, `D (project (X 0)) = 0`, and
`D (project (X 1)) = 0`. -/
def H1 : Prop :=
  ∀ (weights : Fin 3 → ℕ)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ),
    weights 0 ≤ weights 1 → weights 1 ≤ weights 2 →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin 3) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → drop ≤ weights 2 →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D (project (MvPolynomial.X 0)) = 0 →
      D (project (MvPolynomial.X 1)) = 0 →
      D = 0

/-- Rank `n = 3` with sorted even positive weights, `D (project (X 0)) = 0`, and
`D (project (X 1)) ≠ 0`. -/
def H2 : Prop :=
  ∀ (weights : Fin 3 → ℕ)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ),
    weights 0 ≤ weights 1 → weights 1 ≤ weights 2 →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin 3) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → drop ≤ weights 1 →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D (project (MvPolynomial.X 0)) = 0 →
      D (project (MvPolynomial.X 1)) ≠ 0 →
      D = 0

section

/- ### Part 1: Krull Dimension Obstruction for Regular Sequences -/

private lemma isRegular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (rs : List R) (h : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular S (rs.map e) := by
  refine (e.toAddEquiv.isRegular_congr ?_).mp h
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr ?_
  intro r _ x
  exact map_mul e r x

private lemma isRegular_quotient_step {R : Type*} [CommRing R] (r : R) (rs : List R)
    (h : RingTheory.Sequence.IsRegular R (r :: rs)) :
    r ∈ nonZeroDivisors R ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ideal.span {r})
        (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [RingTheory.Sequence.isRegular_cons_iff'] at h
  refine ⟨?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    exact h.1 (by simpa [smul_eq_mul, mul_comm] using hx)
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isRegular_congr _).mp h.2

private lemma ringKrullDim_quotient_add_length_le_of_isRegular_aux (k : ℕ) :
    ∀ {R : Type*} [CommRing R] (rs : List R), rs.length = k →
      RingTheory.Sequence.IsRegular R rs →
      ringKrullDim (R ⧸ Ideal.ofList rs) + (k : WithBot ℕ∞) ≤ ringKrullDim R := by
  induction k with
  | zero =>
    intro R _ rs hlen _
    cases rs with
    | nil =>
      rw [Ideal.ofList_nil]
      simp only [Nat.cast_zero, add_zero]
      exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).le
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro R _ rs hlen h
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hr, hreg'⟩ := isRegular_quotient_step r rs h
      have hstep := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
      have hih := ih (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) (by simp [hlen]) hreg'
      have hiso : (R ⧸ Ideal.span {r}) ⧸ Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) ≃+*
          R ⧸ Ideal.ofList (r :: rs) := by
        rw [← Ideal.map_ofList]
        exact (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {r}) (Ideal.ofList rs)).trans
          (Ideal.quotEquivOfEq (Ideal.ofList_cons r rs).symm)
      have hdim_eq := ringKrullDim_eq_of_ringEquiv hiso
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← hdim_eq, ← add_assoc]
      exact le_trans (add_le_add hih le_rfl) hstep

private lemma not_le_ker_eval_single {n : ℕ}
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (i : Fin n)
    (hker : ∀ k : Fin n,
      MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
        (relations k) = 0) :
    False := by
  let ev : MvPolynomial (Fin n) ℚ →+* Polynomial ℚ :=
    (MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)).toRingHom
  have hev_surj : Function.Surjective ev := by
    intro p
    refine ⟨Polynomial.aeval (MvPolynomial.X i) p, ?_⟩
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial k a =>
      simp only [ev, Polynomial.aeval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      ext j
      simp only [Polynomial.coeff_monomial]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
  let I := Ideal.ofList (List.ofFn relations)
  have hI_le : I ≤ RingHom.ker ev := by
    change Ideal.span {r | r ∈ List.ofFn relations} ≤ RingHom.ker ev
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hker k
  let liftEv : (MvPolynomial (Fin n) ℚ ⧸ I) →+* Polynomial ℚ :=
    Ideal.Quotient.lift I ev (fun _ h => hI_le h)
  have hlift_surj : Function.Surjective liftEv := by
    intro p
    obtain ⟨q, rfl⟩ := hev_surj p
    exact ⟨Ideal.Quotient.mk I q, rfl⟩
  have h1 : ringKrullDim (Polynomial ℚ) ≤ ringKrullDim (MvPolynomial (Fin n) ℚ ⧸ I) :=
    ringKrullDim_le_of_surjective liftEv hlift_surj
  have hpoly : ringKrullDim (Polynomial ℚ) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  have hmv : ringKrullDim (MvPolynomial (Fin n) ℚ) = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  have hle := ringKrullDim_quotient_add_length_le_of_isRegular_aux n (List.ofFn relations)
    (List.length_ofFn) hreg
  rw [hmv] at hle
  rw [hpoly] at h1
  have hcomb : (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    le_trans (add_le_add h1 le_rfl) hle
  have hnat : ((1 + n : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcomb
  have : 1 + n ≤ n := by exact_mod_cast hnat
  omega

/- ### Part 2: Weighted Homogeneity, Partial Derivatives, and Ideal Elimination -/

private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma derivation_eq_zero_of_X_eq_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) :
    D = 0 := by
  ext a
  simp only [Derivation.zero_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C q =>
    change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) q) = 0
    exact D.map_algebraMap q
  | add p q ihp ihq =>
    rw [map_add, D.map_add, ihp, ihq, add_zero]
  | mul_X p i ihp =>
    rw [map_mul, D.leibniz, ihp, hX i, smul_zero, smul_zero, add_zero]

private lemma pderiv_eq_zero_iff_no_var {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0 := by
  constructor
  · intro hp m hm
    by_contra hmi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', hji]
    have hcoeff := congrArg (fun q => MvPolynomial.coeff m' q) hp
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have : p.coeff m = 0 := by
      have : p.coeff m * ((m' i : ℕ) + 1 : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (m' i)))
    exact hm this
  · intro h
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hzero : p.coeff (m + Finsupp.single i 1) = 0
    · simp [hzero]
    · exfalso
      have hmi := h (m + Finsupp.single i 1) hzero
      simp at hmi

private lemma isWeightedHomogeneous_pderiv_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hlt : d < weights i) :
    MvPolynomial.pderiv i p = 0 := by
  rw [pderiv_eq_zero_iff_no_var]
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m i * weights i ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j * weights j)) (Finset.mem_univ i)
  by_contra hne
  have : 1 ≤ m i := Nat.pos_of_ne_zero hne
  nlinarith

private lemma isWeightedHomogeneous_pderiv_ge {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hle : weights i ≤ d) :
    (MvPolynomial.pderiv i p).IsWeightedHomogeneous weights (d - weights i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hwt := hp hne
  rw [map_add, weight_single, one_mul] at hwt
  omega

private lemma isWeightedHomogeneous_zero_of_lt_min {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (hd : 0 < d) (hlt : ∀ j : Fin n, d < weights j) :
    p = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hwt := hp hne
  rw [weight_eq_sum] at hwt
  have hex : ∃ j : Fin n, m j ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j : Fin n, m j * weights j = 0 := Finset.sum_eq_zero (fun j _ => by simp [hall j])
    omega
  obtain ⟨j, hj⟩ := hex
  have hle : m j * weights j ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k * weights k)) (Finset.mem_univ j)
  have : 1 ≤ m j := Nat.pos_of_ne_zero hj
  have := hlt j
  nlinarith

private lemma isWeightedHomogeneous_const_of_zero {n : ℕ} (weights : Fin n → ℕ)
    (hw : ∀ i, 0 < weights i) {p : MvPolynomial (Fin n) ℚ}
    (hp : p.IsWeightedHomogeneous weights 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hwt := hp hne
    rw [weight_eq_sum] at hwt
    apply hm
    ext j
    have hle : m j * weights j ≤ 0 := by
      rw [← hwt]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k * weights k)) (Finset.mem_univ j)
    have := hw j
    have : m j = 0 := by nlinarith
    simpa using this

private lemma coeff_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    p.coeff 0 = 0 := by
  by_contra hne
  have hwt := hp hne
  simp at hwt
  omega

private lemma no_var_of_isWeightedHomogeneous_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (j : Fin n) (hlt : d < weights j) :
    ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m j = 0 := by
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m j * weights j ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k * weights k)) (Finset.mem_univ j)
  by_contra hne
  have : 1 ≤ m j := Nat.pos_of_ne_zero hne
  nlinarith

private lemma weightedHomogeneousComponent_mul_of_hom {n : ℕ} (weights : Fin n → ℕ)
    (a g : MvPolynomial (Fin n) ℚ) {dg : ℕ} (hg : g.IsWeightedHomogeneous weights dg) (m : ℕ) :
    (m < dg → MvPolynomial.weightedHomogeneousComponent weights m (a * g) = 0) ∧
    (dg ≤ m → MvPolynomial.weightedHomogeneousComponent weights m (a * g) =
      MvPolynomial.weightedHomogeneousComponent weights (m - dg) a * g) := by
  constructor
  · intro hlt
    ext e
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · exfalso
        have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        omega
    · rfl
  · intro hle
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with he
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        have hwt1 : Finsupp.weight weights x.1 = m - dg := by omega
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwt1]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt1
        · exfalso
          have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hwt2 := hg hgx
          have hsum : Finsupp.weight weights e = m := by
            rw [← hadd, map_add, hwt1, hwt2]
            omega
          exact he hsum
        · simp

private lemma mem_span_hom_elim {n k : ℕ} (weights : Fin n → ℕ)
    (g : Fin k → MvPolynomial (Fin n) ℚ) (dg : Fin k → ℕ)
    (hg : ∀ j, (g j).IsWeightedHomogeneous weights (dg j))
    {h : MvPolynomial (Fin n) ℚ} {m : ℕ} (hh : h.IsWeightedHomogeneous weights m)
    (hmem : h ∈ Ideal.ofList (List.ofFn g)) :
    h ∈ Ideal.span {p : MvPolynomial (Fin n) ℚ | ∃ j : Fin k, dg j ≤ m ∧ p = g j} := by
  have hrange : Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
    change Ideal.span {r | r ∈ List.ofFn g} = Ideal.span (Set.range g)
    congr 1
    ext p
    simp [List.mem_ofFn]
  rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hcomp : MvPolynomial.weightedHomogeneousComponent weights m h = h :=
    hh.weightedHomogeneousComponent_same
  rw [← hcomp, ← ha, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  by_cases hjm : dg j ≤ m
  · rw [(weightedHomogeneousComponent_mul_of_hom weights (a j) (g j) (hg j) m).2 hjm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hjm, rfl⟩)
  · rw [(weightedHomogeneousComponent_mul_of_hom weights (a j) (g j) (hg j) m).1 (Nat.lt_of_not_ge hjm)]
    exact Ideal.zero_mem _

private lemma isWeightedHomogeneous_lift_deriv {n : ℕ} (weights : Fin n → ℕ) (drop : ℕ)
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, (weights i < drop ∧ p i = 0) ∨
      (drop ≤ weights i ∧ (p i).IsWeightedHomogeneous weights (weights i - drop)))
    {h : MvPolynomial (Fin n) ℚ} {d : ℕ} (hh : h.IsWeightedHomogeneous weights d) :
    (d < drop → ∑ i : Fin n, p i * MvPolynomial.pderiv i h = 0) ∧
    (drop ≤ d → (∑ i : Fin n, p i * MvPolynomial.pderiv i h).IsWeightedHomogeneous weights (d - drop)) := by
  constructor
  · intro hlt
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, _⟩
    · simp [hp0]
    · rw [isWeightedHomogeneous_pderiv_lt weights hh i (by omega), mul_zero]
  · intro hle
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, hphom⟩
    · rw [hp0, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    · by_cases hdw : d < weights i
      · rw [isWeightedHomogeneous_pderiv_lt weights hh i hdw, mul_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      · have hpd := isWeightedHomogeneous_pderiv_ge weights hh i (Nat.le_of_not_lt hdw)
        have hmul := hphom.mul hpd
        have heq : (weights i - drop) + (d - weights i) = d - drop := by omega
        simpa [heq] using hmul

private lemma eval_lift_deriv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk I (p i))
    (h : MvPolynomial (Fin n) ℚ) :
    D (Ideal.Quotient.mk I h) = Ideal.Quotient.mk I (∑ i : Fin n, p i * MvPolynomial.pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    have h0 : D (Ideal.Quotient.mk I (MvPolynomial.C c)) = 0 := by
      change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) c) = 0
      exact D.map_algebraMap c
    rw [h0]
    simp
  | add f g ihf ihg =>
    rw [map_add, D.map_add, ihf, ihg, ← map_add]
    congr 1
    simp [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X f j ihf =>
    rw [map_mul, D.leibniz, ihf, hp j]
    simp only [smul_eq_mul, ← map_mul, ← map_add]
    congr 1
    have hsum :
        ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
        ∑ i : Fin n, (p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) +
          p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      ring
    rw [hsum, Finset.sum_add_distrib]
    have h1 :
        ∑ i : Fin n, p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) =
        MvPolynomial.X j * ∑ i : Fin n, p i * MvPolynomial.pderiv i f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 :
        ∑ i : Fin n, p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j)) = f * p j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2]
    ring

private lemma eval_single_pderiv {n : ℕ} (i : Fin n) (h : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
      (MvPolynomial.pderiv i h) =
    Polynomial.derivative
      (MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0) h) := by
  let ev : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
  change ev (MvPolynomial.pderiv i h) = Polynomial.derivative (ev h)
  induction h using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f j ihf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add ev, map_mul ev, map_mul ev,
      map_mul ev, Polynomial.derivative_mul, ihf]
    by_cases hji : j = i
    · subst hji
      simp [ev, MvPolynomial.aeval_X]
      ring
    · simp [ev, MvPolynomial.aeval_X, hji]

private lemma polynomial_eq_zero_of_derivative_eq_zero_of_coeff_zero
    {q : Polynomial ℚ} (hd : Polynomial.derivative q = 0) (hc : q.coeff 0 = 0) :
    q = 0 := by
  ext k
  cases k with
  | zero => simpa using hc
  | succ k =>
    have hk := congrArg (fun p : Polynomial ℚ => p.coeff k) hd
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hk
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    simpa [Polynomial.coeff_zero] using (mul_eq_zero.mp hk).resolve_right hne

private lemma eval_single_eval_zero {n : ℕ} (i : Fin n) (h : MvPolynomial (Fin n) ℚ) :
    Polynomial.eval 0
      (MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0) h) =
    h.coeff 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f j ihf =>
    by_cases hji : j = i
    · subst hji
      simp [MvPolynomial.aeval_X, MvPolynomial.coeff_mul_X']
    · simp [MvPolynomial.aeval_X, hji, MvPolynomial.coeff_mul_X']

private lemma eval_single_coeff_zero_of_hom_pos {n : ℕ} (weights : Fin n → ℕ) (i : Fin n)
    {h : MvPolynomial (Fin n) ℚ} {d : ℕ} (hh : h.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    (MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0) h).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_single_eval_zero]
  exact coeff_zero_of_isWeightedHomogeneous_pos weights hh hd

/-- If `pderiv 0` preserves the ideal `I = Ideal.ofList (List.ofFn rels)` generated by a regular
sequence of positive-degree weighted homogeneous polynomials, then every `rels j` lies in the
kernel of `X 0 ↦ Polynomial.X, X_{j>0} ↦ 0`, contradicting Krull dimension. -/
private lemma contradiction_of_pderiv_zero_preserves {n : ℕ} [NeZero n] (weights : Fin n → ℕ)
    (h0_pos : 0 < weights 0)
    (rels : Fin n → MvPolynomial (Fin n) ℚ) (degs : Fin n → ℕ)
    (hdeg_pos : ∀ j, 0 < degs j)
    (hrel_hom : ∀ j, (rels j).IsWeightedHomogeneous weights (degs j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn rels))
    (hpres : ∀ j : Fin n, MvPolynomial.pderiv (0 : Fin n) (rels j) ∈ Ideal.ofList (List.ofFn rels)) :
    False := by
  let ev0 : MvPolynomial (Fin n) ℚ →+* Polynomial ℚ :=
    (MvPolynomial.aeval (fun j : Fin n => if j = 0 then (Polynomial.X : Polynomial ℚ) else 0)).toRingHom
  have hker_all : ∀ d : ℕ, ∀ j : Fin n, degs j ≤ d → ev0 (rels j) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj
      have hpd_mem := hpres j
      have hpd_ev0 : ev0 (MvPolynomial.pderiv 0 (rels j)) = 0 := by
        by_cases hlt : degs j < weights 0
        · rw [isWeightedHomogeneous_pderiv_lt weights (hrel_hom j) 0 hlt, map_zero]
        · have hge : weights 0 ≤ degs j := Nat.le_of_not_lt hlt
          have hpd_hom := isWeightedHomogeneous_pderiv_ge weights (hrel_hom j) 0 hge
          have hspan := mem_span_hom_elim weights rels degs hrel_hom hpd_hom hpd_mem
          have hsub : Ideal.span {p | ∃ l : Fin n, degs l ≤ degs j - weights 0 ∧ p = rels l} ≤
              RingHom.ker ev0 := by
            rw [Ideal.span_le]
            rintro p ⟨l, hl, rfl⟩
            exact ih (degs j - weights 0) (by omega) l hl
          exact hsub hspan
      have hderiv0 : Polynomial.derivative (ev0 (rels j)) = 0 := by
        dsimp only [ev0]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_single_pderiv 0 (rels j)]
        exact hpd_ev0
      have hc0 : (ev0 (rels j)).coeff 0 = 0 :=
        eval_single_coeff_zero_of_hom_pos weights 0 (hrel_hom j) (hdeg_pos j)
      exact polynomial_eq_zero_of_derivative_eq_zero_of_coeff_zero hderiv0 hc0
  exact not_le_ker_eval_single rels hreg 0 (fun j => hker_all (degs j) j le_rfl)

/- ### Part 3: Formal Antiderivative in `X 0` and Weight-Preserving Straightening -/

private lemma exists_antideriv_zero {n : ℕ} [NeZero n] (weights : Fin n → ℕ)
    (q : MvPolynomial (Fin n) ℚ) (dq : ℕ) (hq : q.IsWeightedHomogeneous weights dq) :
    ∃ G : MvPolynomial (Fin n) ℚ,
      G.IsWeightedHomogeneous weights (dq + weights 0) ∧
      MvPolynomial.pderiv 0 G = q ∧
      (∀ j : Fin n, j ≠ 0 → (∀ m, q.coeff m ≠ 0 → m j = 0) → (∀ m, G.coeff m ≠ 0 → m j = 0)) := by
  let G : MvPolynomial (Fin n) ℚ :=
    ∑ m ∈ q.support, MvPolynomial.monomial (m + Finsupp.single 0 1) (q.coeff m / ((m 0 : ℚ) + 1))
  refine ⟨G, ?_, ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    have hwt : Finsupp.weight weights m = dq := hq (MvPolynomial.mem_support_iff.mp hm)
    refine MvPolynomial.isWeightedHomogeneous_monomial weights (m + Finsupp.single 0 1)
      (q.coeff m / ((m 0 : ℚ) + 1)) ?_
    rw [map_add, hwt, weight_single, one_mul]
  · ext e
    rw [MvPolynomial.coeff_pderiv]
    have hcoeffG :
        G.coeff (e + Finsupp.single 0 1) =
          q.coeff e / ((e 0 : ℚ) + 1) := by
      dsimp only [G]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ q.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro m _ hme
          have hne : m + Finsupp.single (0 : Fin n) 1 ≠ e + Finsupp.single 0 1 := by
            intro heq
            exact hme (add_right_cancel heq)
          rw [if_neg hne]
        · intro hne; exact (hne he).elim
      · have hq0 : q.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using he
        rw [hq0, zero_div]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hme : m ≠ e := fun h => he (h ▸ hm)
        have hne : m + Finsupp.single (0 : Fin n) 1 ≠ e + Finsupp.single 0 1 := fun heq =>
          hme (add_right_cancel heq)
        rw [if_neg hne]
    rw [hcoeffG]
    have hpos : ((e 0 : ℚ) + 1) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hpos
  · intro j hj0 hqj e he
    dsimp only [G] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hme
    · rw [← hme, Finsupp.add_apply, Finsupp.single_eq_of_ne hj0, add_zero]
      exact hqj m (MvPolynomial.mem_support_iff.mp hm)
    · exact (hne rfl).elim

private lemma algHom_comp_aeval {n : ℕ}
    (f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ)
    (v : Fin n → MvPolynomial (Fin n) ℚ) (p : MvPolynomial (Fin n) ℚ) :
    f (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | mul_X a j iha => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, iha]

private lemma isWeightedHomogeneous_aeval {n : ℕ} (weights : Fin n → ℕ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (hv : ∀ i : Fin n, (v i).IsWeightedHomogeneous weights (weights i))
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) :
    (MvPolynomial.aeval v p).IsWeightedHomogeneous weights d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hwt : Finsupp.weight weights m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (m.prod fun i k => v i ^ k).IsWeightedHomogeneous weights d := by
    rw [Finsupp.prod, ← hwt, Finsupp.weight_apply, Finsupp.sum]
    have hgen : ∀ s : Finset (Fin n),
        (∏ i ∈ s, v i ^ m i).IsWeightedHomogeneous weights (∑ i ∈ s, m i * weights i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ weights
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : (v a ^ m a).IsWeightedHomogeneous weights (m a * weights a) := by
          simpa [smul_eq_mul] using (hv a).pow (m a)
        exact hpow.mul ih
    simpa [smul_eq_mul] using hgen m.support
  have hc : (MvPolynomial.C (p.coeff m)).IsWeightedHomogeneous weights 0 :=
    MvPolynomial.isWeightedHomogeneous_C weights (p.coeff m)
  simpa using hc.mul hprod

private lemma aeval_eq_of_no_var {n : ℕ} (v w : Fin n → MvPolynomial (Fin n) ℚ)
    (p : MvPolynomial (Fin n) ℚ)
    (hagree : ∀ i : Fin n, v i ≠ w i → ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0) :
    MvPolynomial.aeval v p = MvPolynomial.aeval w p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  by_cases hvw : v i = w i
  · rw [hvw]
  · exfalso
    exact hmi (hagree i hvw m (MvPolynomial.mem_support_iff.mp hm))

private lemma deriv_comp_aeval {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (h : MvPolynomial (Fin n) ℚ) :
    ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v h) =
    ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k h) *
      (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
    rw [ihf, ihg]
  | mul_X f j ihf =>
    rw [map_mul, MvPolynomial.aeval_X]
    have hL :
        ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
        v j * (∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
          ∑ i : Fin n, (v j * (p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
            MvPolynomial.aeval v f * (p i * MvPolynomial.pderiv i (v j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR :
        ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
        v j * (∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
            (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
          ∑ k : Fin n, (v j * (MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
            MvPolynomial.aeval v f * MvPolynomial.aeval v (MvPolynomial.pderiv k (MvPolynomial.X (R := ℚ) j)) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.aeval_X]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hL, hR, ihf]

/- ### Part 4: Rank `n = 2` Complete Resolution (Sorted Weights) -/

private lemma halperin_rank_two_sorted
    (weights : Fin 2 → ℕ) (hsort : weights 0 ≤ weights 1)
    (relations : Fin 2 → MvPolynomial (Fin 2) ℚ)
    (hw : ∀ i, 0 < weights i)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop)
    (D : Derivation ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin 2) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin 2) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q)) :
    D = 0 := by
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  choose degs hdeg_pos hrel_hom using hrel
  have hexp : ∀ i : Fin 2, ∃ pi : MvPolynomial (Fin 2) ℚ,
      D (project (MvPolynomial.X i)) = project pi ∧
      ((weights i < drop ∧ pi = 0) ∨
        (drop ≤ weights i ∧ pi.IsWeightedHomogeneous weights (weights i - drop))) := by
    intro i
    by_cases hlt : weights i < drop
    · exact ⟨0, by rw [(hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 hlt, map_zero],
        Or.inl ⟨hlt, rfl⟩⟩
    · have hle := Nat.le_of_not_lt hlt
      obtain ⟨q, hqh, hqe⟩ := (hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle
      exact ⟨q, hqe, Or.inr ⟨hle, hqh⟩⟩
  choose p hp_eq hp_hom using hexp
  have hrel_mem_I : ∀ j : Fin 2, relations j ∈ I := fun j =>
    Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hlift_mem : ∀ j : Fin 2, ∑ i : Fin 2, p i * MvPolynomial.pderiv i (relations j) ∈ I := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change project (∑ i : Fin 2, p i * MvPolynomial.pderiv i (relations j)) = 0
    rw [← eval_lift_deriv I D p hp_eq (relations j)]
    have hzero : project (relations j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel_mem_I j)
    rw [hzero, map_zero]
  have hw0_le : ∀ j : Fin 2, weights 0 ≤ weights j := fun j => by
    fin_cases j
    · exact le_rfl
    · exact hsort
  have hp0_const : ∃ c0 : ℚ, p 0 = MvPolynomial.C c0 ∧ (c0 ≠ 0 → drop = weights 0) := by
    rcases hp_hom 0 with ⟨_, h0⟩ | ⟨hle, hhom⟩
    · exact ⟨0, by simp [h0], fun h => (h rfl).elim⟩
    · by_cases heq : drop = weights 0
      · have hhom0 : (p 0).IsWeightedHomogeneous weights 0 := by
          simpa [heq] using hhom
        exact ⟨(p 0).coeff 0, isWeightedHomogeneous_const_of_zero weights hw hhom0, fun _ => heq⟩
      · have hpos : 0 < weights 0 - drop := by omega
        have h0 : p 0 = 0 := isWeightedHomogeneous_zero_of_lt_min weights hhom hpos (fun j => by
          have := hw0_le j; omega)
        exact ⟨0, by simp [h0], fun h => (h rfl).elim⟩
  obtain ⟨c0, hp0_eq, hc0_drop⟩ := hp0_const
  have hp1_no1 : ∀ m : Fin 2 →₀ ℕ, (p 1).coeff m ≠ 0 → m 1 = 0 := by
    rcases hp_hom 1 with ⟨_, h0⟩ | ⟨hle, hhom⟩
    · intro m hm; simp [h0] at hm
    · exact no_var_of_isWeightedHomogeneous_lt weights hhom 1 (by omega)
  by_cases hc0 : c0 = 0
  · -- Case 1: p 0 = 0, so δ = p 1 * pderiv 1
    have hp0_zero : p 0 = 0 := by simp [hp0_eq, hc0]
    refine derivation_eq_zero_of_X_eq_zero I D fun i => ?_
    fin_cases i
    · change D (project (MvPolynomial.X 0)) = 0
      rw [hp_eq 0, hp0_zero, map_zero]
    · change D (project (MvPolynomial.X 1)) = 0
      by_cases hp1z : p 1 = 0
      · rw [hp_eq 1, hp1z, map_zero]
      · rcases hp_hom 1 with ⟨_, h0⟩ | ⟨hle1, hp1_hom⟩
        · exact (hp1z h0).elim
        have hex_m : ∃ e : Fin 2 →₀ ℕ, (p 1).coeff e ≠ 0 := by
          by_contra hall; push Not at hall; apply hp1z; ext e; exact hall e
        obtain ⟨e1, he1⟩ := hex_m
        let m : ℕ := e1 0
        let c1 : ℚ := (p 1).coeff e1
        have he1_1 : e1 1 = 0 := hp1_no1 e1 he1
        have hm_wt : m * weights 0 = weights 1 - drop := by
          have hwt := hp1_hom he1
          rw [weight_eq_sum, Fin.sum_univ_two, he1_1, zero_mul, add_zero] at hwt
          exact hwt
        have hp1_mono : p 1 = MvPolynomial.C c1 * (MvPolynomial.X 0) ^ m := by
          ext e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
          by_cases hme : e = Finsupp.single 0 m
          · subst hme
            have he1_eq : e1 = Finsupp.single 0 m := by
              ext j; fin_cases j <;> simp [m, he1_1]
            rw [if_pos rfl, mul_one, ← he1_eq]
          · rw [if_neg (Ne.symm hme), mul_zero]
            by_contra hne
            have he_1 : e 1 = 0 := hp1_no1 e hne
            have hwt := hp1_hom hne
            rw [weight_eq_sum, Fin.sum_univ_two, he_1, zero_mul, add_zero] at hwt
            have he_0 : e 0 = m := Nat.eq_of_mul_eq_mul_right (hw 0) (hwt.trans hm_wt.symm)
            apply hme
            ext j; fin_cases j <;> simp [he_0, he_1]
        let j0 : Fin 2 := if degs 0 ≤ degs 1 then 0 else 1
        let j1 : Fin 2 := if degs 0 ≤ degs 1 then 1 else 0
        have hj01 : degs j0 ≤ degs j1 := by
          dsimp only [j0, j1]; split_ifs <;> omega
        have hj_cases : ∀ j : Fin 2, j = j0 ∨ j = j1 := by
          intro j; dsimp only [j0, j1]; fin_cases j <;> split_ifs <;> simp
        have hdel0 : p 1 * MvPolynomial.pderiv 1 (relations j0) = 0 := by
          have hmem := hlift_mem j0
          rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at hmem
          by_cases hlt : degs j0 < drop
          · have h0 := (isWeightedHomogeneous_lift_deriv weights drop p hp_hom (hrel_hom j0)).1 hlt
            rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at h0
            exact h0
          · have hge := Nat.le_of_not_lt hlt
            have hhom_d := (isWeightedHomogeneous_lift_deriv weights drop p hp_hom (hrel_hom j0)).2 hge
            rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at hhom_d
            have hspan := mem_span_hom_elim weights relations degs hrel_hom hhom_d hmem
            have hempty : {q : MvPolynomial (Fin 2) ℚ |
                ∃ l : Fin 2, degs l ≤ degs j0 - drop ∧ q = relations l} = ∅ := by
              ext q
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
              intro l hl
              rcases hj_cases l with rfl | rfl <;> omega
            rw [hempty, Ideal.span_empty, Ideal.mem_bot] at hspan
            exact hspan
        have hpd1_j0 : MvPolynomial.pderiv 1 (relations j0) = 0 :=
          (mul_eq_zero.mp hdel0).resolve_left hp1z
        have hj0_no1 : ∀ e : Fin 2 →₀ ℕ, (relations j0).coeff e ≠ 0 → e 1 = 0 :=
          (pderiv_eq_zero_iff_no_var 1 (relations j0)).mp hpd1_j0
        have hj0_ne : relations j0 ≠ 0 := by
          intro hzero
          have h00 : relations 0 = 0 ∨ relations 1 = 0 := by
            by_cases hd01 : degs 0 ≤ degs 1
            · left; simpa [j0, hd01] using hzero
            · right; simpa [j0, hd01] using hzero
          have hlist : List.ofFn relations = [relations 0, relations 1] := by
            simp [List.ofFn_succ]
          rw [hlist] at hreg
          rcases h00 with h0 | h1
          · have hsm := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp hreg).1
            exact one_ne_zero (hsm (by simp [h0]))
          · obtain ⟨_, hreg1⟩ := isRegular_quotient_step (relations 0) [relations 1] hreg
            simp only [List.map_cons, List.map_nil, h1, map_zero] at hreg1
            have hsm := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp hreg1).1
            have hnt : Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {relations 0}) := by
              rw [Ideal.Quotient.nontrivial_iff]
              intro heq
              have h1mem : (1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {relations 0} := by
                rw [heq]; trivial
              rw [Ideal.mem_span_singleton] at h1mem
              obtain ⟨q, hq⟩ := h1mem
              have hc := congrArg MvPolynomial.constantCoeff hq
              rw [map_one, map_mul] at hc
              have h0c : MvPolynomial.constantCoeff (relations 0) = 0 :=
                coeff_zero_of_isWeightedHomogeneous_pos weights (hrel_hom 0) (hdeg_pos 0)
              rw [h0c, zero_mul] at hc
              exact one_ne_zero hc
            exact one_ne_zero (hsm (by simp))
        have hex_r : ∃ e : Fin 2 →₀ ℕ, (relations j0).coeff e ≠ 0 := by
          by_contra hall; push Not at hall; apply hj0_ne; ext e; exact hall e
        obtain ⟨er, her⟩ := hex_r
        let r : ℕ := er 0
        let a0 : ℚ := (relations j0).coeff er
        have her_1 : er 1 = 0 := hj0_no1 er her
        have hr_wt : r * weights 0 = degs j0 := by
          have hwt := hrel_hom j0 her
          rw [weight_eq_sum, Fin.sum_univ_two, her_1, zero_mul, add_zero] at hwt
          exact hwt
        have hr_pos : 0 < r := by
          have := hdeg_pos j0
          by_contra h0; have : r = 0 := by omega
          rw [this, zero_mul] at hr_wt; omega
        have hj0_mono : relations j0 = MvPolynomial.C a0 * (MvPolynomial.X 0) ^ r := by
          ext e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
          by_cases hme : e = Finsupp.single 0 r
          · subst hme
            have her_eq : er = Finsupp.single 0 r := by
              ext j; fin_cases j <;> simp [r, her_1]
            rw [if_pos rfl, mul_one, ← her_eq]
          · rw [if_neg (Ne.symm hme), mul_zero]
            by_contra hne
            have he_1 : e 1 = 0 := hj0_no1 e hne
            have hwt := hrel_hom j0 hne
            rw [weight_eq_sum, Fin.sum_univ_two, he_1, zero_mul, add_zero] at hwt
            have he_0 : e 0 = r := Nat.eq_of_mul_eq_mul_right (hw 0) (hwt.trans hr_wt.symm)
            apply hme
            ext j; fin_cases j <;> simp [he_0, he_1]
        by_cases hrm : r ≤ m
        · have hp1_mem : p 1 ∈ I := by
            have hmul_eq : p 1 = MvPolynomial.C (c1 * a0⁻¹) * (MvPolynomial.X 0) ^ (m - r) * relations j0 := by
              rw [hp1_mono, hj0_mono]
              calc (MvPolynomial.C c1 * (MvPolynomial.X (0 : Fin 2)) ^ m : MvPolynomial (Fin 2) ℚ)
                  = MvPolynomial.C (c1 * a0⁻¹ * a0) *
                      ((MvPolynomial.X (0 : Fin 2)) ^ (m - r) * (MvPolynomial.X (0 : Fin 2)) ^ r) := by
                    rw [mul_assoc, inv_mul_cancel₀ her, mul_one, ← pow_add, Nat.sub_add_cancel hrm]
                _ = MvPolynomial.C (c1 * a0⁻¹) * (MvPolynomial.X (0 : Fin 2)) ^ (m - r) *
                      (MvPolynomial.C a0 * (MvPolynomial.X (0 : Fin 2)) ^ r) := by
                    rw [map_mul]; ring
            rw [hmul_eq]
            exact Ideal.mul_mem_left _ _ (hrel_mem_I j0)
          rw [hp_eq 1]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hp1_mem
        · exfalso
          have hmr : m < r := Nat.lt_of_not_ge hrm
          let ev1 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
            (MvPolynomial.aeval (fun j : Fin 2 => if j = 1 then (Polynomial.X : Polynomial ℚ) else 0)).toRingHom
          have hev1_j0 : ev1 (relations j0) = 0 := by
            rw [hj0_mono, map_mul, map_pow]
            have : ev1 (MvPolynomial.X 0) = 0 := by simp [ev1, MvPolynomial.aeval_X]
            rw [this, zero_pow (Nat.ne_of_gt hr_pos), mul_zero]
          have hdel1_dvd : ∃ q : MvPolynomial (Fin 2) ℚ,
              p 1 * MvPolynomial.pderiv 1 (relations j1) = q * relations j0 := by
            have hmem := hlift_mem j1
            rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at hmem
            by_cases hlt : degs j1 < drop
            · have h0 := (isWeightedHomogeneous_lift_deriv weights drop p hp_hom (hrel_hom j1)).1 hlt
              rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at h0
              exact ⟨0, by simp [h0]⟩
            · have hge := Nat.le_of_not_lt hlt
              have hhom_d := (isWeightedHomogeneous_lift_deriv weights drop p hp_hom (hrel_hom j1)).2 hge
              rw [Fin.sum_univ_two, hp0_zero, zero_mul, zero_add] at hhom_d
              have hspan := mem_span_hom_elim weights relations degs hrel_hom hhom_d hmem
              have hsub : {u : MvPolynomial (Fin 2) ℚ |
                  ∃ l : Fin 2, degs l ≤ degs j1 - drop ∧ u = relations l} ⊆ {relations j0} := by
                rintro u ⟨l, hl, rfl⟩
                rcases hj_cases l with rfl | rfl
                · rfl
                · omega
              have hmem_sing : p 1 * MvPolynomial.pderiv 1 (relations j1) ∈ Ideal.span {relations j0} :=
                Ideal.span_mono hsub hspan
              rw [Ideal.mem_span_singleton] at hmem_sing
              obtain ⟨q, hq⟩ := hmem_sing
              exact ⟨q, by rw [hq, mul_comm]⟩
          obtain ⟨q, hq⟩ := hdel1_dvd
          rw [hp1_mono, hj0_mono] at hq
          have hcancel :
              MvPolynomial.C c1 * MvPolynomial.pderiv 1 (relations j1) =
              q * MvPolynomial.C a0 * (MvPolynomial.X 0) ^ (r - m) := by
            have hne : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ m) ≠ 0 :=
              pow_ne_zero m (MvPolynomial.X_ne_zero 0)
            apply mul_right_cancel₀ hne
            calc MvPolynomial.C c1 * MvPolynomial.pderiv 1 (relations j1) * (MvPolynomial.X 0) ^ m
                = MvPolynomial.C c1 * (MvPolynomial.X 0) ^ m * MvPolynomial.pderiv 1 (relations j1) := by ring
              _ = q * (MvPolynomial.C a0 * (MvPolynomial.X 0) ^ r) := hq
              _ = q * MvPolynomial.C a0 * ((MvPolynomial.X 0) ^ (r - m) * (MvPolynomial.X 0) ^ m) := by
                  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hmr)]; ring
              _ = q * MvPolynomial.C a0 * (MvPolynomial.X 0) ^ (r - m) * (MvPolynomial.X 0) ^ m := by ring
          have hev1_pd : ev1 (MvPolynomial.pderiv 1 (relations j1)) = 0 := by
            have h1 := congrArg ev1 hcancel
            simp only [map_mul, map_pow] at h1
            have hX0 : ev1 (MvPolynomial.X 0) = 0 := by simp [ev1, MvPolynomial.aeval_X]
            rw [hX0, zero_pow (by omega : r - m ≠ 0), mul_zero] at h1
            have hc1_ne : ev1 (MvPolynomial.C c1) ≠ 0 := by
              simpa [ev1, MvPolynomial.aeval_C] using he1
            exact (mul_eq_zero.mp h1).resolve_left hc1_ne
          have hev1_j1 : ev1 (relations j1) = 0 := by
            have hderiv0 : Polynomial.derivative (ev1 (relations j1)) = 0 := by
              dsimp only [ev1]
              rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_single_pderiv 1 (relations j1)]
              exact hev1_pd
            have hc0' : (ev1 (relations j1)).coeff 0 = 0 :=
              eval_single_coeff_zero_of_hom_pos weights 1 (hrel_hom j1) (hdeg_pos j1)
            exact polynomial_eq_zero_of_derivative_eq_zero_of_coeff_zero hderiv0 hc0'
          exact not_le_ker_eval_single relations hreg 1 (fun k => by
            rcases hj_cases k with rfl | rfl
            · exact hev1_j0
            · exact hev1_j1)
  · -- Case 2: c0 ≠ 0, so drop = weights 0. Straighten δ via weight-preserving automorphism!
    exfalso
    have hdrop_eq : drop = weights 0 := hc0_drop hc0
    have hp1_hom' : (p 1).IsWeightedHomogeneous weights (weights 1 - weights 0) := by
      rcases hp_hom 1 with ⟨hlt, _⟩ | ⟨_, hhom⟩
      · omega
      · simpa [hdrop_eq] using hhom
    have hq1_hom : (MvPolynomial.C c0⁻¹ * p 1).IsWeightedHomogeneous weights (weights 1 - weights 0) := by
      simpa using (MvPolynomial.isWeightedHomogeneous_C weights c0⁻¹).mul hp1_hom'
    obtain ⟨G1, hG1_hom, hG1_pd, hG1_no1⟩ := exists_antideriv_zero weights (MvPolynomial.C c0⁻¹ * p 1)
      (weights 1 - weights 0) hq1_hom
    have hG1_hom' : G1.IsWeightedHomogeneous weights (weights 1) := by
      have heq : weights 1 - weights 0 + weights 0 = weights 1 := Nat.sub_add_cancel hsort
      simpa [heq] using hG1_hom
    have hG1_no1' : ∀ m : Fin 2 →₀ ℕ, G1.coeff m ≠ 0 → m 1 = 0 := by
      refine hG1_no1 1 (by decide) fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul] at hm
      exact hp1_no1 m (fun h0 => by simp [h0] at hm)
    let vφ : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1 + G1]
    let vψ : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1 - G1]
    let φhom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval vφ
    let ψhom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval vψ
    have hφG1 : φhom G1 = G1 := by
      calc φhom G1 = MvPolynomial.aeval MvPolynomial.X G1 :=
            aeval_eq_of_no_var vφ MvPolynomial.X G1 fun i hi => by
              fin_cases i
              · exact (hi rfl).elim
              · exact hG1_no1'
        _ = G1 := MvPolynomial.aeval_X_left_apply G1
    have hψG1 : ψhom G1 = G1 := by
      calc ψhom G1 = MvPolynomial.aeval MvPolynomial.X G1 :=
            aeval_eq_of_no_var vψ MvPolynomial.X G1 fun i hi => by
              fin_cases i
              · exact (hi rfl).elim
              · exact hG1_no1'
        _ = G1 := MvPolynomial.aeval_X_left_apply G1
    have hφψ : ∀ f, φhom (ψhom f) = f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add a b iha ihb => rw [map_add, map_add, iha, ihb]
      | mul_X a j iha =>
        rw [map_mul, map_mul, iha]
        congr 1
        fin_cases j
        · change φhom (ψhom (MvPolynomial.X 0)) = MvPolynomial.X 0
          simp [φhom, ψhom, vφ, vψ]
        · change φhom (ψhom (MvPolynomial.X 1)) = MvPolynomial.X 1
          have h1 : ψhom (MvPolynomial.X 1) = MvPolynomial.X 1 - G1 := by simp [ψhom, vψ]
          have h2 : φhom (MvPolynomial.X 1) = MvPolynomial.X 1 + G1 := by simp [φhom, vφ]
          rw [h1, map_sub, h2, hφG1]
          ring
    have hψφ : ∀ f, ψhom (φhom f) = f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add a b iha ihb => rw [map_add, map_add, iha, ihb]
      | mul_X a j iha =>
        rw [map_mul, map_mul, iha]
        congr 1
        fin_cases j
        · change ψhom (φhom (MvPolynomial.X 0)) = MvPolynomial.X 0
          simp [φhom, ψhom, vφ, vψ]
        · change ψhom (φhom (MvPolynomial.X 1)) = MvPolynomial.X 1
          have h1 : φhom (MvPolynomial.X 1) = MvPolynomial.X 1 + G1 := by simp [φhom, vφ]
          have h2 : ψhom (MvPolynomial.X 1) = MvPolynomial.X 1 - G1 := by simp [ψhom, vψ]
          rw [h1, map_add, h2, hψG1]
          ring
    let eφ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      AlgEquiv.ofAlgHom φhom ψhom (AlgHom.ext hφψ) (AlgHom.ext hψφ)
    have hrel'_hom : ∀ j : Fin 2, (φhom (relations j)).IsWeightedHomogeneous weights (degs j) := by
      intro j
      refine isWeightedHomogeneous_aeval weights vφ ?_ (hrel_hom j)
      intro i
      fin_cases i
      · simpa [vφ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
      · simpa [vφ] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 1).add hG1_hom'
    have hrel'_reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ)
        (List.ofFn (fun j => φhom (relations j))) := by
      have hmap : List.ofFn (fun j => φhom (relations j)) = (List.ofFn relations).map eφ.toRingEquiv := by
        rw [List.map_ofFn]
        rfl
      rw [hmap]
      exact isRegular_map_ringEquiv eφ.toRingEquiv (List.ofFn relations) hreg
    have hδψ0 : ∑ i : Fin 2, p i * MvPolynomial.pderiv i (vψ 0) = MvPolynomial.C c0 := by
      rw [Fin.sum_univ_two]
      simp [vψ, hp0_eq]
    have hδψ1 : ∑ i : Fin 2, p i * MvPolynomial.pderiv i (vψ 1) = 0 := by
      rw [Fin.sum_univ_two]
      have hpd1_G1 : MvPolynomial.pderiv 1 G1 = 0 :=
        (pderiv_eq_zero_iff_no_var 1 G1).mpr hG1_no1'
      simp only [vψ, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, hp0_eq, hG1_pd, hpd1_G1,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        zero_sub, sub_zero, mul_one]
      calc MvPolynomial.C c0 * -(MvPolynomial.C c0⁻¹ * p 1) + p 1
          = -(MvPolynomial.C (c0 * c0⁻¹) * p 1) + p 1 := by rw [map_mul]; ring
        _ = 0 := by rw [mul_inv_cancel₀ hc0, map_one, one_mul]; ring
    have hconj : ∀ f : MvPolynomial (Fin 2) ℚ,
        φhom (∑ i : Fin 2, p i * MvPolynomial.pderiv i (ψhom f)) =
        MvPolynomial.C c0 * MvPolynomial.pderiv 0 f := by
      intro f
      rw [deriv_comp_aeval p vψ f, Fin.sum_univ_two, hδψ0, hδψ1, mul_zero, add_zero]
      change φhom (ψhom (MvPolynomial.pderiv 0 f) * MvPolynomial.C c0) = _
      rw [map_mul, hφψ, show φhom (MvPolynomial.C c0) = MvPolynomial.C c0 by simp, mul_comm]
    have hpres : ∀ j : Fin 2,
        MvPolynomial.pderiv 0 (φhom (relations j)) ∈
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
      intro j
      have hmap_I : Ideal.map eφ.toRingHom I =
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
        rw [Ideal.map_ofList, List.map_ofFn]
        rfl
      have hmem1 : φhom (∑ i : Fin 2, p i * MvPolynomial.pderiv i (relations j)) ∈
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
        rw [← hmap_I]
        exact Ideal.mem_map_of_mem eφ.toRingHom (hlift_mem j)
      have hrel_eq : relations j = ψhom (φhom (relations j)) := (hψφ (relations j)).symm
      rw [hrel_eq, hconj (φhom (relations j))] at hmem1
      have hmul := Ideal.mul_mem_left _ (MvPolynomial.C c0⁻¹) hmem1
      simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0] using hmul
    exact contradiction_of_pderiv_zero_preserves weights (hw 0)
      (fun j => φhom (relations j)) degs hdeg_pos hrel'_hom hrel'_reg hpres

/- ### Part 5: Rank `n = 3` Minimum-Weight Generator Vanishing (Sorted Weights) -/

private lemma halperin_rank_three_min_var_zero
    (weights : Fin 3 → ℕ) (h01 : weights 0 ≤ weights 1) (h12 : weights 1 ≤ weights 2)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hw : ∀ i, 0 < weights i)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop)
    (D : Derivation ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q)) :
    D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (MvPolynomial.X 0)) = 0 := by
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  choose degs hdeg_pos hrel_hom using hrel
  have hexp : ∀ i : Fin 3, ∃ pi : MvPolynomial (Fin 3) ℚ,
      D (project (MvPolynomial.X i)) = project pi ∧
      ((weights i < drop ∧ pi = 0) ∨
        (drop ≤ weights i ∧ pi.IsWeightedHomogeneous weights (weights i - drop))) := by
    intro i
    by_cases hlt : weights i < drop
    · exact ⟨0, by rw [(hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 hlt, map_zero],
        Or.inl ⟨hlt, rfl⟩⟩
    · have hle := Nat.le_of_not_lt hlt
      obtain ⟨q, hqh, hqe⟩ := (hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle
      exact ⟨q, hqe, Or.inr ⟨hle, hqh⟩⟩
  choose p hp_eq hp_hom using hexp
  have hrel_mem_I : ∀ j : Fin 3, relations j ∈ I := fun j =>
    Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hlift_mem : ∀ j : Fin 3, ∑ i : Fin 3, p i * MvPolynomial.pderiv i (relations j) ∈ I := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change project (∑ i : Fin 3, p i * MvPolynomial.pderiv i (relations j)) = 0
    rw [← eval_lift_deriv I D p hp_eq (relations j)]
    have hzero : project (relations j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel_mem_I j)
    rw [hzero, map_zero]
  have hw0_le : ∀ j : Fin 3, weights 0 ≤ weights j := fun j => by
    fin_cases j
    · exact le_rfl
    · exact h01
    · exact le_trans h01 h12
  have hp0_const : ∃ c0 : ℚ, p 0 = MvPolynomial.C c0 ∧ (c0 ≠ 0 → drop = weights 0) := by
    rcases hp_hom 0 with ⟨_, h0⟩ | ⟨hle, hhom⟩
    · exact ⟨0, by simp [h0], fun h => (h rfl).elim⟩
    · by_cases heq : drop = weights 0
      · have hhom0 : (p 0).IsWeightedHomogeneous weights 0 := by simpa [heq] using hhom
        exact ⟨(p 0).coeff 0, isWeightedHomogeneous_const_of_zero weights hw hhom0, fun _ => heq⟩
      · have hpos : 0 < weights 0 - drop := by omega
        have h0 : p 0 = 0 := isWeightedHomogeneous_zero_of_lt_min weights hhom hpos (fun j => by
          have := hw0_le j; omega)
        exact ⟨0, by simp [h0], fun h => (h rfl).elim⟩
  obtain ⟨c0, hp0_eq, hc0_drop⟩ := hp0_const
  by_cases hc0 : c0 = 0
  · change D (project (MvPolynomial.X 0)) = 0
    rw [hp_eq 0, hp0_eq, hc0, map_zero, map_zero]
  · exfalso
    have hdrop_eq : drop = weights 0 := hc0_drop hc0
    have hp1_hom' : (p 1).IsWeightedHomogeneous weights (weights 1 - weights 0) := by
      rcases hp_hom 1 with ⟨hlt, _⟩ | ⟨_, hhom⟩
      · omega
      · simpa [hdrop_eq] using hhom
    have hp2_hom' : (p 2).IsWeightedHomogeneous weights (weights 2 - weights 0) := by
      rcases hp_hom 2 with ⟨hlt, _⟩ | ⟨_, hhom⟩
      · omega
      · simpa [hdrop_eq] using hhom
    have hp1_no1 : ∀ m : Fin 3 →₀ ℕ, (p 1).coeff m ≠ 0 → m 1 = 0 :=
      no_var_of_isWeightedHomogeneous_lt weights hp1_hom' 1 (by omega)
    have hp1_no2 : ∀ m : Fin 3 →₀ ℕ, (p 1).coeff m ≠ 0 → m 2 = 0 :=
      no_var_of_isWeightedHomogeneous_lt weights hp1_hom' 2 (by omega)
    have hp2_no2 : ∀ m : Fin 3 →₀ ℕ, (p 2).coeff m ≠ 0 → m 2 = 0 :=
      no_var_of_isWeightedHomogeneous_lt weights hp2_hom' 2 (by omega)
    have hq1_hom : (MvPolynomial.C c0⁻¹ * p 1).IsWeightedHomogeneous weights (weights 1 - weights 0) := by
      simpa using (MvPolynomial.isWeightedHomogeneous_C weights c0⁻¹).mul hp1_hom'
    obtain ⟨G1, hG1_hom, hG1_pd, hG1_novar⟩ := exists_antideriv_zero weights (MvPolynomial.C c0⁻¹ * p 1)
      (weights 1 - weights 0) hq1_hom
    have hG1_hom' : G1.IsWeightedHomogeneous weights (weights 1) := by
      have heq : weights 1 - weights 0 + weights 0 = weights 1 := Nat.sub_add_cancel h01
      simpa [heq] using hG1_hom
    have hG1_no1 : ∀ m : Fin 3 →₀ ℕ, G1.coeff m ≠ 0 → m 1 = 0 := by
      refine hG1_novar 1 (by decide) fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul] at hm
      exact hp1_no1 m (fun h0 => by simp [h0] at hm)
    have hG1_no2 : ∀ m : Fin 3 →₀ ℕ, G1.coeff m ≠ 0 → m 2 = 0 := by
      refine hG1_novar 2 (by decide) fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul] at hm
      exact hp1_no2 m (fun h0 => by simp [h0] at hm)
    let vshiftP : Fin 3 → MvPolynomial (Fin 3) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1 + G1, 0]
    let vshiftM : Fin 3 → MvPolynomial (Fin 3) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1 - G1, 0]
    let q2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vshiftP (p 2)
    have hq2_hom : q2.IsWeightedHomogeneous weights (weights 2 - weights 0) := by
      refine isWeightedHomogeneous_aeval weights vshiftP ?_ hp2_hom'
      intro i
      fin_cases i
      · simpa [vshiftP] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
      · simpa [vshiftP] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 1).add hG1_hom'
      · simpa [vshiftP] using MvPolynomial.isWeightedHomogeneous_zero ℚ weights (weights 2)
    have hq2_no2 : ∀ m : Fin 3 →₀ ℕ, q2.coeff m ≠ 0 → m 2 = 0 :=
      no_var_of_isWeightedHomogeneous_lt weights hq2_hom 2 (by omega)
    have hcq2_hom : (MvPolynomial.C c0⁻¹ * q2).IsWeightedHomogeneous weights (weights 2 - weights 0) := by
      simpa using (MvPolynomial.isWeightedHomogeneous_C weights c0⁻¹).mul hq2_hom
    obtain ⟨H, hH_hom, hH_pd, hH_novar⟩ := exists_antideriv_zero weights (MvPolynomial.C c0⁻¹ * q2)
      (weights 2 - weights 0) hcq2_hom
    have hH_hom' : H.IsWeightedHomogeneous weights (weights 2) := by
      have heq : weights 2 - weights 0 + weights 0 = weights 2 := Nat.sub_add_cancel (le_trans h01 h12)
      simpa [heq] using hH_hom
    have hH_no2 : ∀ m : Fin 3 →₀ ℕ, H.coeff m ≠ 0 → m 2 = 0 := by
      refine hH_novar 2 (by decide) fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul] at hm
      exact hq2_no2 m (fun h0 => by simp [h0] at hm)
    let Htilde : MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vshiftM H
    let vφ : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 + G1, MvPolynomial.X 2 + H]
    let vψ : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 - G1, MvPolynomial.X 2 - Htilde]
    let φhom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vφ
    let ψhom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vψ
    have hφG1 : φhom G1 = G1 := by
      calc φhom G1 = MvPolynomial.aeval MvPolynomial.X G1 :=
            aeval_eq_of_no_var vφ MvPolynomial.X G1 fun i hi => by
              fin_cases i
              · exact (hi rfl).elim
              · exact hG1_no1
              · exact hG1_no2
        _ = G1 := MvPolynomial.aeval_X_left_apply G1
    have hψG1 : ψhom G1 = G1 := by
      calc ψhom G1 = MvPolynomial.aeval MvPolynomial.X G1 :=
            aeval_eq_of_no_var vψ MvPolynomial.X G1 fun i hi => by
              fin_cases i
              · exact (hi rfl).elim
              · exact hG1_no1
              · exact hG1_no2
        _ = G1 := MvPolynomial.aeval_X_left_apply G1
    have hshiftM_G1 : MvPolynomial.aeval vshiftM G1 = G1 := by
      calc MvPolynomial.aeval vshiftM G1 = MvPolynomial.aeval MvPolynomial.X G1 :=
            aeval_eq_of_no_var vshiftM MvPolynomial.X G1 fun i hi => by
              fin_cases i
              · exact (hi rfl).elim
              · exact hG1_no1
              · exact hG1_no2
        _ = G1 := MvPolynomial.aeval_X_left_apply G1
    have hφX0 : φhom (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [φhom, vφ]
    have hφX1 : φhom (MvPolynomial.X 1) = MvPolynomial.X 1 + G1 := by simp [φhom, vφ]
    have hφX2 : φhom (MvPolynomial.X 2) = MvPolynomial.X 2 + H := by simp [φhom, vφ]
    have hψX0 : ψhom (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψhom, vψ]
    have hψX1 : ψhom (MvPolynomial.X 1) = MvPolynomial.X 1 - G1 := by simp [ψhom, vψ]
    have hψX2 : ψhom (MvPolynomial.X 2) = MvPolynomial.X 2 - Htilde := by simp [ψhom, vψ]
    have hφHtilde : φhom Htilde = H := by
      have hcomp : φhom Htilde = MvPolynomial.aeval (fun i => φhom (vshiftM i)) H :=
        algHom_comp_aeval φhom vshiftM H
      rw [hcomp]
      calc MvPolynomial.aeval (fun i => φhom (vshiftM i)) H
          = MvPolynomial.aeval MvPolynomial.X H :=
            aeval_eq_of_no_var _ MvPolynomial.X H fun i hi => by
              fin_cases i
              · exfalso; apply hi; exact hφX0
              · exfalso; apply hi
                change φhom (MvPolynomial.X 1 - G1) = MvPolynomial.X 1
                rw [map_sub, hφX1, hφG1]; ring
              · exact hH_no2
        _ = H := MvPolynomial.aeval_X_left_apply H
    have hψH : ψhom H = Htilde := by
      exact aeval_eq_of_no_var vψ vshiftM H fun i hi => by
        fin_cases i
        · exact (hi rfl).elim
        · exact (hi rfl).elim
        · exact hH_no2
    have hφψ_alg : φhom.comp ψhom = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      fin_cases j
      · change φhom (ψhom (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hψX0, hφX0]
      · change φhom (ψhom (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [hψX1, map_sub, hφX1, hφG1]; ring
      · change φhom (ψhom (MvPolynomial.X 2)) = MvPolynomial.X 2
        rw [hψX2, map_sub, hφX2, hφHtilde]; ring
    have hψφ_alg : ψhom.comp φhom = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      fin_cases j
      · change ψhom (φhom (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hφX0, hψX0]
      · change ψhom (φhom (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [hφX1, map_add, hψX1, hψG1]; ring
      · change ψhom (φhom (MvPolynomial.X 2)) = MvPolynomial.X 2
        rw [hφX2, map_add, hψX2, hψH]; ring
    have hφψ : ∀ f, φhom (ψhom f) = f := fun f => AlgHom.congr_fun hφψ_alg f
    have hψφ : ∀ f, ψhom (φhom f) = f := fun f => AlgHom.congr_fun hψφ_alg f
    let eφ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
      AlgEquiv.ofAlgHom φhom ψhom hφψ_alg hψφ_alg
    have hrel'_hom : ∀ j : Fin 3, (φhom (relations j)).IsWeightedHomogeneous weights (degs j) := by
      intro j
      refine isWeightedHomogeneous_aeval weights vφ ?_ (hrel_hom j)
      intro i
      fin_cases i
      · simpa [vφ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
      · simpa [vφ] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 1).add hG1_hom'
      · simpa [vφ] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 2).add hH_hom'
    have hrel'_reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
        (List.ofFn (fun j => φhom (relations j))) := by
      have hmap : List.ofFn (fun j => φhom (relations j)) = (List.ofFn relations).map eφ.toRingEquiv := by
        rw [List.map_ofFn]
        rfl
      rw [hmap]
      exact isRegular_map_ringEquiv eφ.toRingEquiv (List.ofFn relations) hreg
    have hδψ0 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vψ 0) = MvPolynomial.C c0 := by
      rw [Fin.sum_univ_three]
      simp [vψ, hp0_eq]
    have hδψ1 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vψ 1) = 0 := by
      rw [Fin.sum_univ_three]
      have hpd1_G1 : MvPolynomial.pderiv 1 G1 = 0 := (pderiv_eq_zero_iff_no_var 1 G1).mpr hG1_no1
      have hpd2_G1 : MvPolynomial.pderiv 2 G1 = 0 := (pderiv_eq_zero_iff_no_var 2 G1).mpr hG1_no2
      simp only [vψ, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, hp0_eq, hG1_pd,
        hpd1_G1, hpd2_G1, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        zero_sub, sub_zero, mul_one, mul_zero, add_zero]
      calc MvPolynomial.C c0 * -(MvPolynomial.C c0⁻¹ * p 1) + p 1
          = -(MvPolynomial.C (c0 * c0⁻¹) * p 1) + p 1 := by rw [map_mul]; ring
        _ = 0 := by rw [mul_inv_cancel₀ hc0, map_one, one_mul]; ring
    have hδHtilde : ∑ i : Fin 3, p i * MvPolynomial.pderiv i Htilde = p 2 := by
      dsimp only [Htilde]
      rw [deriv_comp_aeval p vshiftM H, Fin.sum_univ_three]
      have hs0 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vshiftM 0) = MvPolynomial.C c0 := hδψ0
      have hs1 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vshiftM 1) = 0 := hδψ1
      have hs2 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vshiftM 2) = 0 := by simp [vshiftM]
      rw [hs0, hs1, hs2, mul_zero, mul_zero, add_zero, add_zero, hH_pd, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hshift_q2 : MvPolynomial.aeval vshiftM q2 = p 2 := by
        dsimp only [q2]
        rw [algHom_comp_aeval]
        calc MvPolynomial.aeval (fun i => MvPolynomial.aeval vshiftM (vshiftP i)) (p 2)
            = MvPolynomial.aeval MvPolynomial.X (p 2) :=
              aeval_eq_of_no_var _ MvPolynomial.X (p 2) fun i hi => by
                fin_cases i
                · exfalso; apply hi; simp [vshiftP, vshiftM]
                · exfalso; apply hi
                  change MvPolynomial.aeval vshiftM (MvPolynomial.X 1 + G1) = MvPolynomial.X 1
                  rw [map_add, MvPolynomial.aeval_X, hshiftM_G1]
                  change MvPolynomial.X 1 - G1 + G1 = MvPolynomial.X 1
                  ring
                · exact hp2_no2
          _ = p 2 := MvPolynomial.aeval_X_left_apply (p 2)
      rw [hshift_q2]
      calc MvPolynomial.C c0⁻¹ * p 2 * MvPolynomial.C c0
          = MvPolynomial.C (c0⁻¹ * c0) * p 2 := by rw [map_mul]; ring
        _ = p 2 := by rw [inv_mul_cancel₀ hc0, map_one, one_mul]
    have hδψ2 : ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vψ 2) = 0 := by
      have hsub :
          ∑ i : Fin 3, p i * MvPolynomial.pderiv i (vψ 2) =
          (∑ i : Fin 3, p i * MvPolynomial.pderiv i (MvPolynomial.X 2)) -
          (∑ i : Fin 3, p i * MvPolynomial.pderiv i Htilde) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [vψ, map_sub, mul_sub]
      rw [hsub, hδHtilde, Fin.sum_univ_three]
      simp
    have hconj : ∀ f : MvPolynomial (Fin 3) ℚ,
        φhom (∑ i : Fin 3, p i * MvPolynomial.pderiv i (ψhom f)) =
        MvPolynomial.C c0 * MvPolynomial.pderiv 0 f := by
      intro f
      rw [deriv_comp_aeval p vψ f, Fin.sum_univ_three, hδψ0, hδψ1, hδψ2,
        mul_zero, mul_zero, add_zero, add_zero]
      change φhom (ψhom (MvPolynomial.pderiv 0 f) * MvPolynomial.C c0) = _
      rw [map_mul, hφψ, show φhom (MvPolynomial.C c0) = MvPolynomial.C c0 by simp, mul_comm]
    have hpres : ∀ j : Fin 3,
        MvPolynomial.pderiv 0 (φhom (relations j)) ∈
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
      intro j
      have hmap_I : Ideal.map eφ.toRingHom I =
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
        rw [Ideal.map_ofList, List.map_ofFn]
        rfl
      have hmem1 : φhom (∑ i : Fin 3, p i * MvPolynomial.pderiv i (relations j)) ∈
          Ideal.ofList (List.ofFn (fun l => φhom (relations l))) := by
        rw [← hmap_I]
        exact Ideal.mem_map_of_mem eφ.toRingHom (hlift_mem j)
      have hrel_eq : relations j = ψhom (φhom (relations j)) := (hψφ (relations j)).symm
      rw [hrel_eq, hconj (φhom (relations j))] at hmem1
      have hmul := Ideal.mul_mem_left _ (MvPolynomial.C c0⁻¹) hmem1
      simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0] using hmul
    exact contradiction_of_pderiv_zero_preserves weights (hw 0)
      (fun j => φhom (relations j)) degs hdeg_pos hrel'_hom hrel'_reg hpres

/- ### Part 6: Transport Along Variable Permutations and Main Reduction -/

private lemma isWeightedHomogeneous_rename_equiv {n : ℕ} (weights : Fin n → ℕ)
    (σ : Fin n ≃ Fin n) {p : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : p.IsWeightedHomogeneous weights d) :
    (MvPolynomial.rename σ.symm p).IsWeightedHomogeneous (weights ∘ σ) d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hwt : Finsupp.weight weights m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial (weights ∘ σ) (Finsupp.mapDomain σ.symm m) (p.coeff m) ?_
  rw [weight_eq_sum, ← hwt, weight_eq_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  simp [Finsupp.mapDomain_equiv_apply]

private lemma halperin_transport_perm {n : ℕ} (σ : Fin n ≃ Fin n)
    (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hw : ∀ i, 0 < weights i ∧ Even (weights i))
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (drop : ℕ)
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q))
    (hperm :
      (∀ i, 0 < (weights ∘ σ) i ∧ Even ((weights ∘ σ) i)) →
      (∀ i, ∃ d : ℕ, 0 < d ∧ (MvPolynomial.rename σ.symm (relations i)).IsWeightedHomogeneous (weights ∘ σ) d) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ)
        (List.ofFn (fun i => MvPolynomial.rename σ.symm (relations i))) →
      ∀ D' : Derivation ℚ
          (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn (fun i => MvPolynomial.rename σ.symm (relations i))))
          (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn (fun i => MvPolynomial.rename σ.symm (relations i)))),
        (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
          p.IsWeightedHomogeneous (weights ∘ σ) degree →
          (degree < drop → D' (Ideal.Quotient.mk _ p) = 0) ∧
          (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
            q.IsWeightedHomogeneous (weights ∘ σ) (degree - drop) ∧
            D' (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q)) →
        D' = 0) :
    D = 0 := by
  let e : MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] MvPolynomial (Fin n) ℚ := MvPolynomial.renameEquiv ℚ σ.symm
  let weights' := weights ∘ σ
  let relations' := fun i => MvPolynomial.rename σ.symm (relations i)
  let I := Ideal.ofList (List.ofFn relations)
  let I' := Ideal.ofList (List.ofFn relations')
  have hmapI : Ideal.map e.toRingHom I = I' := by
    dsimp only [I, I', relations', e]
    rw [Ideal.map_ofList, List.map_ofFn]
    rfl
  let qEquiv : (MvPolynomial (Fin n) ℚ ⧸ I) ≃ₐ[ℚ] (MvPolynomial (Fin n) ℚ ⧸ I') :=
    Ideal.quotientEquivAlg I I' e hmapI.symm
  let D' : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I') (MvPolynomial (Fin n) ℚ ⧸ I') :=
    { toFun := fun a => qEquiv (D (qEquiv.symm a))
      map_add' := fun a b => by simp [map_add, D.map_add]
      map_smul' := fun c a => by simp [map_smul, D.map_smul]
      map_one_eq_zero' := by
        change qEquiv (D (qEquiv.symm 1)) = 0
        rw [map_one, D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change qEquiv (D (qEquiv.symm (a * b))) =
          a • qEquiv (D (qEquiv.symm b)) + b • qEquiv (D (qEquiv.symm a))
        rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }
  have hw' : ∀ i, 0 < weights' i ∧ Even (weights' i) := fun i => hw (σ i)
  have hrel' : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations' i).IsWeightedHomogeneous weights' d := by
    intro i
    obtain ⟨d, hd, hhom⟩ := hrel i
    exact ⟨d, hd, isWeightedHomogeneous_rename_equiv weights σ hhom⟩
  have hreg' : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations') := by
    have hmap : List.ofFn relations' = (List.ofFn relations).map e.toRingEquiv := by
      rw [List.map_ofFn]
      rfl
    rw [hmap]
    exact isRegular_map_ringEquiv e.toRingEquiv (List.ofFn relations) hreg
  have hqEquiv_mk : ∀ p : MvPolynomial (Fin n) ℚ,
      qEquiv (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I' (e p) := fun _ => rfl
  have hqEquiv_symm_mk : ∀ p : MvPolynomial (Fin n) ℚ,
      qEquiv.symm (Ideal.Quotient.mk I' p) = Ideal.Quotient.mk I (e.symm p) := by
    intro p
    apply qEquiv.injective
    rw [AlgEquiv.apply_symm_apply, hqEquiv_mk, AlgEquiv.apply_symm_apply]
  have hD' : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights' degree →
      (degree < drop → D' (Ideal.Quotient.mk I' p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights' (degree - drop) ∧
        D' (Ideal.Quotient.mk I' p) = Ideal.Quotient.mk I' q) := by
    intro degree p hp
    have hp_orig : (e.symm p).IsWeightedHomogeneous weights degree := by
      have heq : weights = weights' ∘ σ.symm := by
        funext i; simp [weights']
      rw [heq]
      exact isWeightedHomogeneous_rename_equiv weights' σ.symm hp
    constructor
    · intro hlt
      change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' p))) = 0
      rw [hqEquiv_symm_mk, (hD degree (e.symm p) hp_orig).1 hlt, map_zero]
    · intro hle
      obtain ⟨q, hq_hom, hq_eq⟩ := (hD degree (e.symm p) hp_orig).2 hle
      refine ⟨e q, isWeightedHomogeneous_rename_equiv weights σ hq_hom, ?_⟩
      change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' p))) = Ideal.Quotient.mk I' (e q)
      rw [hqEquiv_symm_mk, hq_eq, hqEquiv_mk]
  have hD'0 : D' = 0 := hperm hw' hrel' hreg' D' hD'
  ext a
  simp only [Derivation.zero_apply]
  apply qEquiv.injective
  rw [map_zero]
  have := congrArg (fun f => f (qEquiv a)) hD'0
  simpa [D'] using this

private lemma exists_sort_fin2 (w : Fin 2 → ℕ) :
    ∃ σ : Fin 2 ≃ Fin 2, w (σ 0) ≤ w (σ 1) := by
  by_cases h : w 0 ≤ w 1
  · exact ⟨Equiv.refl _, h⟩
  · exact ⟨Equiv.swap 0 1, by simp; omega⟩

private lemma exists_sort_fin3 (w : Fin 3 → ℕ) :
    ∃ σ : Fin 3 ≃ Fin 3, w (σ 0) ≤ w (σ 1) ∧ w (σ 1) ≤ w (σ 2) := by
  by_cases h01 : w 0 ≤ w 1
  · by_cases h12 : w 1 ≤ w 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : w 0 ≤ w 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          rw [h0, h1]; exact h02
        · have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h1, h2]; omega
      · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 2 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          rw [h0, h1]; omega
        · have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 1 := by decide
          rw [h1, h2]; exact h01
  · by_cases h02 : w 0 ≤ w 2
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
        have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        rw [h0, h1]; omega
      · have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        rw [h1, h2]; exact h02
    · by_cases h12 : w 1 ≤ w 2
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 0 = 1 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          rw [h0, h1]; exact h12
        · have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 2 = 0 := by decide
          rw [h1, h2]; omega
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          rw [h0, h1]; omega
        · have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h1, h2]; omega

private lemma main_reduction : H1 → H2 →
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1.H1 := by
  intro h1 h2 n weights relations hn hw hrel
  dsimp only
  intro hreg drop hdrop heven hex D hD
  rcases hn with rfl | rfl
  · obtain ⟨σ, hsort⟩ := exists_sort_fin2 weights
    refine halperin_transport_perm σ weights relations hw hrel hreg drop D hD ?_
    intro hw' hrel' hreg' D' hD'
    exact halperin_rank_two_sorted (weights ∘ σ) hsort _ (fun i => (hw' i).1) hrel' hreg' drop hdrop D' hD'
  · obtain ⟨σ, h01, h12⟩ := exists_sort_fin3 weights
    refine halperin_transport_perm σ weights relations hw hrel hreg drop D hD ?_
    intro hw' hrel' hreg' D' hD'
    have hdrop2 : drop ≤ (weights ∘ σ) 2 := by
      obtain ⟨i, hi⟩ := hex
      have hle_max : ∀ j : Fin 3, weights (σ j) ≤ weights (σ 2) := fun j => by
        fin_cases j
        · exact le_trans h01 h12
        · exact h12
        · exact le_rfl
      have hstep := hle_max (σ.symm i)
      rw [Equiv.apply_symm_apply] at hstep
      exact le_trans hi hstep
    have hX0 : D' (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = 0 :=
      halperin_rank_three_min_var_zero (weights ∘ σ) h01 h12 _ (fun i => (hw' i).1)
        hrel' hreg' drop hdrop D' hD'
    by_cases hX1 : D' (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = 0
    · exact h1 (weights ∘ σ) _ h01 h12 hw' hrel' hreg' drop hdrop heven hdrop2 D' hD' hX0 hX1
    · have hdrop1 : drop ≤ (weights ∘ σ) 1 := by
        by_contra hlt
        exact hX1 ((hD' _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ _ 1)).1 (Nat.lt_of_not_ge hlt))
      exact h2 (weights ∘ σ) _ h01 h12 hw' hrel' hreg' drop hdrop heven hdrop1 D' hD' hX0 hX1

end

end HalperinBase

namespace HalperinCaseA
open MvPolynomial
open scoped Pointwise


private lemma isRegular_quotient_step {R : Type*} [CommRing R] (r : R) (rs : List R)
    (h : RingTheory.Sequence.IsRegular R (r :: rs)) :
    r ∈ nonZeroDivisors R ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ideal.span {r})
        (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [RingTheory.Sequence.isRegular_cons_iff'] at h
  refine ⟨?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    exact h.1 (by simpa [smul_eq_mul, mul_comm] using hx)
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isRegular_congr _).mp h.2

private lemma ringKrullDim_quotient_add_length_le_of_isRegular_aux (k : ℕ) :
    ∀ {R : Type*} [CommRing R] (rs : List R), rs.length = k →
      RingTheory.Sequence.IsRegular R rs →
      ringKrullDim (R ⧸ Ideal.ofList rs) + (k : WithBot ℕ∞) ≤ ringKrullDim R := by
  induction k with
  | zero =>
    intro R _ rs hlen _
    cases rs with
    | nil =>
      rw [Ideal.ofList_nil]
      simp only [Nat.cast_zero, add_zero]
      exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).le
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro R _ rs hlen h
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hr, hreg'⟩ := isRegular_quotient_step r rs h
      have hstep := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
      have hih := ih (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) (by simp [hlen]) hreg'
      have hiso : (R ⧸ Ideal.span {r}) ⧸ Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) ≃+*
          R ⧸ Ideal.ofList (r :: rs) := by
        rw [← Ideal.map_ofList]
        exact (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {r}) (Ideal.ofList rs)).trans
          (Ideal.quotEquivOfEq (Ideal.ofList_cons r rs).symm)
      have hdim_eq := ringKrullDim_eq_of_ringEquiv hiso
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← hdim_eq, ← add_assoc]
      exact le_trans (add_le_add hih le_rfl) hstep

private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma derivation_eq_zero_of_X_eq_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) :
    D = 0 := by
  ext a
  simp only [Derivation.zero_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C q =>
    change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) q) = 0
    exact D.map_algebraMap q
  | add p q ihp ihq =>
    rw [map_add, D.map_add, ihp, ihq, add_zero]
  | mul_X p i ihp =>
    rw [map_mul, D.leibniz, ihp, hX i, smul_zero, smul_zero, add_zero]

private lemma coeff_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    p.coeff 0 = 0 := by
  by_contra hne
  have hwt := hp hne
  simp at hwt
  omega

private lemma weightedHomogeneousComponent_mul_of_hom {n : ℕ} (weights : Fin n → ℕ)
    (a g : MvPolynomial (Fin n) ℚ) {dg : ℕ} (hg : g.IsWeightedHomogeneous weights dg) (m : ℕ) :
    (m < dg → MvPolynomial.weightedHomogeneousComponent weights m (a * g) = 0) ∧
    (dg ≤ m → MvPolynomial.weightedHomogeneousComponent weights m (a * g) =
      MvPolynomial.weightedHomogeneousComponent weights (m - dg) a * g) := by
  constructor
  · intro hlt
    ext e
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · exfalso
        have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        omega
    · rfl
  · intro hle
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with he
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        have hwt1 : Finsupp.weight weights x.1 = m - dg := by omega
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwt1]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt1
        · exfalso
          have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hwt2 := hg hgx
          have hsum : Finsupp.weight weights e = m := by
            rw [← hadd, map_add, hwt1, hwt2]
            omega
          exact he hsum
        · simp

/- --- New Case A Lemmas --- -/

private def IsWHomZ {n : ℕ} (weights : Fin n → ℕ) (z : ℤ) (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ e : Fin n →₀ ℕ, p.coeff e ≠ 0 → (Finsupp.weight weights e : ℤ) = z

private noncomputable def wCompZ {n : ℕ} (weights : Fin n → ℕ) (z : ℤ)
    (p : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  if z < 0 then 0 else MvPolynomial.weightedHomogeneousComponent weights z.toNat p

private lemma isWHomZ_zero {n : ℕ} (weights : Fin n → ℕ) (z : ℤ) :
    IsWHomZ weights z 0 := by
  intro e he; simp at he

private lemma isWHomZ_of_nat {n : ℕ} (weights : Fin n → ℕ) {d : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (hp : p.IsWeightedHomogeneous weights d) : IsWHomZ weights (d : ℤ) p := by
  intro e he; exact_mod_cast hp he

private lemma isWeightedHomogeneous_of_isWHomZ {n : ℕ} (weights : Fin n → ℕ) {d : ℕ}
    {p : MvPolynomial (Fin n) ℚ} (hp : IsWHomZ weights (d : ℤ) p) :
    p.IsWeightedHomogeneous weights d := by
  intro e he; exact_mod_cast hp e he

private lemma isWHomZ_eq_zero_of_neg {n : ℕ} (weights : Fin n → ℕ) {z : ℤ} (hz : z < 0)
    {p : MvPolynomial (Fin n) ℚ} (hp : IsWHomZ weights z p) : p = 0 := by
  ext e
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have h := hp e hne
  omega

private lemma isWHomZ_wCompZ {n : ℕ} (weights : Fin n → ℕ) (z : ℤ) (p : MvPolynomial (Fin n) ℚ) :
    IsWHomZ weights z (wCompZ weights z p) := by
  unfold wCompZ
  split_ifs with hz
  · exact isWHomZ_zero weights z
  · intro e he
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he
    split_ifs at he with hwt
    · omega
    · exact (he rfl).elim

private lemma wCompZ_add {n : ℕ} (weights : Fin n → ℕ) (z : ℤ)
    (p q : MvPolynomial (Fin n) ℚ) :
    wCompZ weights z (p + q) = wCompZ weights z p + wCompZ weights z q := by
  unfold wCompZ
  split_ifs
  · simp
  · exact map_add _ p q

private lemma wCompZ_sub {n : ℕ} (weights : Fin n → ℕ) (z : ℤ)
    (p q : MvPolynomial (Fin n) ℚ) :
    wCompZ weights z (p - q) = wCompZ weights z p - wCompZ weights z q := by
  unfold wCompZ
  split_ifs
  · simp
  · exact map_sub _ p q

private lemma wCompZ_zero {n : ℕ} (weights : Fin n → ℕ) (z : ℤ) :
    wCompZ weights z 0 = 0 := by
  unfold wCompZ
  split_ifs <;> simp

private lemma wCompZ_eq_self_of_isWHomZ {n : ℕ} (weights : Fin n → ℕ) {z : ℤ}
    {p : MvPolynomial (Fin n) ℚ} (hp : IsWHomZ weights z p) :
    wCompZ weights z p = p := by
  unfold wCompZ
  split_ifs with hz
  · symm; exact isWHomZ_eq_zero_of_neg weights hz hp
  · have hd : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_not_gt hz)
    have hp' : p.IsWeightedHomogeneous weights z.toNat := by
      intro e he
      have := hp e he
      omega
    exact hp'.weightedHomogeneousComponent_same

private lemma wCompZ_mul_hom_left {n : ℕ} (weights : Fin n → ℕ)
    {g : MvPolynomial (Fin n) ℚ} {dg : ℕ} (hg : g.IsWeightedHomogeneous weights dg)
    (a : MvPolynomial (Fin n) ℚ) (z : ℤ) :
    wCompZ weights z (g * a) = g * wCompZ weights (z - (dg : ℤ)) a := by
  rw [mul_comm g a, mul_comm g]
  unfold wCompZ
  by_cases hz : z < 0
  · have hz2 : z - (dg : ℤ) < 0 := by omega
    rw [if_pos hz, if_pos hz2, zero_mul]
  · rw [if_neg hz]
    by_cases hsub : z - (dg : ℤ) < 0
    · rw [if_pos hsub, zero_mul]
      have hlt : z.toNat < dg := by omega
      exact (weightedHomogeneousComponent_mul_of_hom weights a g hg z.toNat).1 hlt
    · rw [if_neg hsub]
      have hge : dg ≤ z.toNat := by omega
      have heq : z.toNat - dg = (z - (dg : ℤ)).toNat := by omega
      rw [(weightedHomogeneousComponent_mul_of_hom weights a g hg z.toNat).2 hge, heq]

private lemma eq_sum_weightedHomogeneousComponent {n : ℕ} (weights : Fin n → ℕ)
    (f : MvPolynomial (Fin n) ℚ) :
    f = ∑ d ∈ f.support.image (Finsupp.weight weights),
      MvPolynomial.weightedHomogeneousComponent weights d f := by
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.weight weights e)]
    · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
    · intro d _ hde
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg (Ne.symm hde)]
    · intro hmem
      exact (hmem (Finset.mem_image_of_mem _ he)).elim
  · have hf0 : f.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using he
    rw [hf0]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs <;> simp [hf0]

/- --- Nilpotency of X_i via Homogeneous Core and Zero Krull Dimension --- -/

private lemma ringKrullDim_quotient_le_zero {n : ℕ}
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations)) :
    ringKrullDim (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations)) ≤ 0 := by
  have hmv : ringKrullDim (MvPolynomial (Fin n) ℚ) = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  have hle := ringKrullDim_quotient_add_length_le_of_isRegular_aux n (List.ofFn relations)
    (List.length_ofFn) hreg
  rw [hmv] at hle
  generalize ringKrullDim (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations)) = d at hle ⊢
  cases d with
  | bot => exact bot_le
  | coe a =>
    cases a with
    | top =>
      change ((⊤ : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) at hle
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        change (((⊤ : ℕ∞) + (n : ℕ∞) : ℕ∞) : WithBot ℕ∞) = _
        simp
      rw [htop] at hle
      have h1 : (⊤ : ℕ∞) ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hle
      exact absurd (top_le_iff.mp h1) (ENat.natCast_ne_top n)
    | coe k =>
      have hnat : ((k + n : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
        simpa [Nat.cast_add] using hle
      have hk : k + n ≤ n := by exact_mod_cast hnat
      have hk0 : k = 0 := by omega
      subst hk0
      rfl

private lemma eq_of_le_of_isPrime_of_ringKrullDim_le_zero {A : Type*} [CommRing A]
    (hdim : ringKrullDim A ≤ 0) {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime) (hle : P ≤ Q) :
    P = Q := by
  by_contra hne
  let x : PrimeSpectrum A := ⟨P, hP⟩
  let y : PrimeSpectrum A := ⟨Q, hQ⟩
  have hlt : x < y := lt_of_le_of_ne hle (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
  let s : LTSeries (PrimeSpectrum A) := RelSeries.snoc (RelSeries.singleton _ x) y hlt
  have hs : (s.length : WithBot ℕ∞) ≤ ringKrullDim A :=
    le_iSup (fun (t : LTSeries (PrimeSpectrum A)) => (t.length : WithBot ℕ∞)) s
  have hlen : s.length = 1 := rfl
  rw [hlen] at hs
  have h10 : (1 : WithBot ℕ∞) ≤ 0 := le_trans hs hdim
  exact absurd h10 (by decide)

private noncomputable def homCore {n : ℕ} (weights : Fin n → ℕ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) : Ideal (MvPolynomial (Fin n) ℚ) where
  carrier := { f | ∀ d : ℕ, MvPolynomial.weightedHomogeneousComponent weights d f ∈ P }
  zero_mem' := by intro d; simp
  add_mem' := fun {a b} ha hb d => by rw [map_add]; exact P.add_mem (ha d) (hb d)
  smul_mem' := fun c {x} hx d => by
    rw [smul_eq_mul, eq_sum_weightedHomogeneousComponent weights c, Finset.sum_mul, map_sum]
    refine P.sum_mem fun k _ => ?_
    have hck : (MvPolynomial.weightedHomogeneousComponent weights k c).IsWeightedHomogeneous weights k :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k c
    rw [mul_comm]
    by_cases hdk : d < k
    · rw [(weightedHomogeneousComponent_mul_of_hom weights x _ hck d).1 hdk]
      exact P.zero_mem
    · rw [(weightedHomogeneousComponent_mul_of_hom weights x _ hck d).2 (Nat.le_of_not_lt hdk)]
      exact P.mul_mem_right _ (hx (d - k))

private lemma homCore_le {n : ℕ} (weights : Fin n → ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) :
    homCore weights P ≤ P := by
  intro f hf
  rw [eq_sum_weightedHomogeneousComponent weights f]
  exact P.sum_mem fun d _ => hf d

private lemma homCore_isPrime {n : ℕ} (weights : Fin n → ℕ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [hP : P.IsPrime] :
    (homCore weights P).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) ℚ) ∈ homCore weights P := by rw [htop]; trivial
    have h10 := h1 0
    have hc1 : MvPolynomial.weightedHomogeneousComponent weights 0 (1 : MvPolynomial (Fin n) ℚ) = 1 :=
      (MvPolynomial.isWeightedHomogeneous_one ℚ weights).weightedHomogeneousComponent_same
    rw [hc1] at h10
    exact hP.ne_top (P.eq_top_of_isUnit_mem h10 isUnit_one)
  · intro f g hfg
    by_contra hnot
    push Not at hnot
    obtain ⟨hf, hg⟩ := hnot
    have hex_f : ∃ d : ℕ, MvPolynomial.weightedHomogeneousComponent weights d f ∉ P := by
      by_contra hall; push Not at hall; exact hf hall
    have hex_g : ∃ d : ℕ, MvPolynomial.weightedHomogeneousComponent weights d g ∉ P := by
      by_contra hall; push Not at hall; exact hg hall
    classical
    let d1 := Nat.find hex_f
    let d2 := Nat.find hex_g
    have hd1 : MvPolynomial.weightedHomogeneousComponent weights d1 f ∉ P := Nat.find_spec hex_f
    have hd2 : MvPolynomial.weightedHomogeneousComponent weights d2 g ∉ P := Nat.find_spec hex_g
    have hlt1 : ∀ a < d1, MvPolynomial.weightedHomogeneousComponent weights a f ∈ P :=
      fun a ha => Decidable.byContradiction (Nat.find_min hex_f ha)
    have hlt2 : ∀ b < d2, MvPolynomial.weightedHomogeneousComponent weights b g ∈ P :=
      fun b hb => Decidable.byContradiction (Nat.find_min hex_g hb)
    let Sf := f.support.image (Finsupp.weight weights)
    let Sg := g.support.image (Finsupp.weight weights)
    let f_lt := ∑ a ∈ Sf.filter (· < d1), MvPolynomial.weightedHomogeneousComponent weights a f
    let f_ge := ∑ a ∈ Sf.filter (d1 ≤ ·), MvPolynomial.weightedHomogeneousComponent weights a f
    let g_lt := ∑ b ∈ Sg.filter (· < d2), MvPolynomial.weightedHomogeneousComponent weights b g
    let g_ge := ∑ b ∈ Sg.filter (d2 ≤ ·), MvPolynomial.weightedHomogeneousComponent weights b g
    have hf_split : f = f_lt + f_ge := by
      have hge_eq : Sf.filter (d1 ≤ ·) = Sf.filter (fun a => ¬ a < d1) := by ext a; simp
      dsimp only [f_lt, f_ge]
      rw [hge_eq, Finset.sum_filter_add_sum_filter_not]
      exact eq_sum_weightedHomogeneousComponent weights f
    have hg_split : g = g_lt + g_ge := by
      have hge_eq : Sg.filter (d2 ≤ ·) = Sg.filter (fun b => ¬ b < d2) := by ext b; simp
      dsimp only [g_lt, g_ge]
      rw [hge_eq, Finset.sum_filter_add_sum_filter_not]
      exact eq_sum_weightedHomogeneousComponent weights g
    have hcomp_idem : ∀ (a k : ℕ) (p : MvPolynomial (Fin n) ℚ),
        MvPolynomial.weightedHomogeneousComponent weights k
          (MvPolynomial.weightedHomogeneousComponent weights a p) =
        if k = a then MvPolynomial.weightedHomogeneousComponent weights a p else 0 := by
      intro a k p
      by_cases hka : k = a
      · subst hka
        rw [if_pos rfl]
        exact (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p).weightedHomogeneousComponent_same
      · rw [if_neg hka]
        ext e
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with h1
        · rw [MvPolynomial.coeff_weightedHomogeneousComponent,
            if_neg (fun h2 => hka (h1.symm.trans h2))]
        · rfl
    have hflt_mem : f_lt ∈ homCore weights P := by
      intro k
      dsimp only [f_lt]
      rw [map_sum]
      refine P.sum_mem fun a ha => ?_
      rw [hcomp_idem]
      split_ifs with hka
      · exact hlt1 a (Finset.mem_filter.mp ha).2
      · exact P.zero_mem
    have hglt_mem : g_lt ∈ homCore weights P := by
      intro k
      dsimp only [g_lt]
      rw [map_sum]
      refine P.sum_mem fun b hb => ?_
      rw [hcomp_idem]
      split_ifs with hkb
      · exact hlt2 b (Finset.mem_filter.mp hb).2
      · exact P.zero_mem
    have hfge_gge_mem : f_ge * g_ge ∈ homCore weights P := by
      have heq : f_ge * g_ge = f * g - f_lt * g - f_ge * g_lt := by
        rw [hf_split, hg_split]; ring
      rw [heq]
      exact (homCore weights P).sub_mem
        ((homCore weights P).sub_mem hfg ((homCore weights P).mul_mem_right g hflt_mem))
        ((homCore weights P).mul_mem_left f_ge hglt_mem)
    have hprod_comp :
        MvPolynomial.weightedHomogeneousComponent weights (d1 + d2) (f_ge * g_ge) =
        MvPolynomial.weightedHomogeneousComponent weights d1 f *
          MvPolynomial.weightedHomogeneousComponent weights d2 g := by
      dsimp only [f_ge, g_ge]
      rw [Finset.sum_mul_sum, map_sum]
      have h1 : d1 ∈ Sf.filter (d1 ≤ ·) := by
        rw [Finset.mem_filter]
        refine ⟨?_, le_rfl⟩
        by_contra hno
        apply hd1
        have hzero : MvPolynomial.weightedHomogeneousComponent weights d1 f = 0 := by
          ext e
          rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs with hwt
          · by_contra hne
            exact hno (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hwt⟩)
          · rfl
        rw [hzero]; exact P.zero_mem
      have h2 : d2 ∈ Sg.filter (d2 ≤ ·) := by
        rw [Finset.mem_filter]
        refine ⟨?_, le_rfl⟩
        by_contra hno
        apply hd2
        have hzero : MvPolynomial.weightedHomogeneousComponent weights d2 g = 0 := by
          ext e
          rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs with hwt
          · by_contra hne
            exact hno (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hwt⟩)
          · rfl
        rw [hzero]; exact P.zero_mem
      rw [Finset.sum_eq_single d1]
      · rw [map_sum, Finset.sum_eq_single d2]
        · have hhom1 : (MvPolynomial.weightedHomogeneousComponent weights d1 f).IsWeightedHomogeneous weights d1 :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d1 f
          have hhom2 : (MvPolynomial.weightedHomogeneousComponent weights d2 g).IsWeightedHomogeneous weights d2 :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d2 g
          exact (hhom1.mul hhom2).weightedHomogeneousComponent_same
        · intro b hb hbd2
          have hhom1 : (MvPolynomial.weightedHomogeneousComponent weights d1 f).IsWeightedHomogeneous weights d1 :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d1 f
          have hhom2 : (MvPolynomial.weightedHomogeneousComponent weights b g).IsWeightedHomogeneous weights b :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous b g
          have hhom_mul := hhom1.mul hhom2
          have hb_ge := (Finset.mem_filter.mp hb).2
          have hne_deg : d1 + d2 ≠ d1 + b := by omega
          ext e
          rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs with hwt
          · by_contra hne
            exact hne_deg (hwt.symm.trans (hhom_mul hne))
          · rfl
        · intro hno; exact (hno h2).elim
      · intro a ha had1
        rw [map_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hhom1 : (MvPolynomial.weightedHomogeneousComponent weights a f).IsWeightedHomogeneous weights a :=
          MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous a f
        have hhom2 : (MvPolynomial.weightedHomogeneousComponent weights b g).IsWeightedHomogeneous weights b :=
          MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous b g
        have hhom_mul := hhom1.mul hhom2
        have ha_ge := (Finset.mem_filter.mp ha).2
        have hb_ge := (Finset.mem_filter.mp hb).2
        have hne_deg : d1 + d2 ≠ a + b := by omega
        ext e
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt
        · by_contra hne
          exact hne_deg (hwt.symm.trans (hhom_mul hne))
        · rfl
      · intro hno; exact (hno h1).elim
    have hmemP := hfge_gge_mem (d1 + d2)
    rw [hprod_comp] at hmemP
    rcases hP.mem_or_mem hmemP with h | h
    · exact hd1 h
    · exact hd2 h

private lemma map_quotient_isPrime_of_le {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ≤ J) (hJ : J.IsPrime) :
    (Ideal.map (Ideal.Quotient.mk I) J).IsPrime := by
  have hcomap : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) J) = J := by
    rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIJ]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) J) := by
      rw [htop]; trivial
    rw [hcomap] at h1
    exact hJ.ne_top (J.eq_top_of_isUnit_mem h1 isUnit_one)
  · intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hab' : a * b ∈ J := by
      rw [← hcomap, Ideal.mem_comap, map_mul]
      exact hab
    rcases hJ.mem_or_mem hab' with ha | hb
    · left; exact Ideal.mem_map_of_mem _ ha
    · right; exact Ideal.mem_map_of_mem _ hb

private lemma exists_X_pow_mem_of_isRegular {n : ℕ} (weights : Fin n → ℕ)
    (hw : ∀ i, 0 < weights i)
    (relations : Fin n → MvPolynomial (Fin n) ℚ) (degs : Fin n → ℕ)
    (hdeg_pos : ∀ j, 0 < degs j)
    (hrel_hom : ∀ j, (relations j).IsWeightedHomogeneous weights (degs j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (i : Fin n) :
    ∃ N : ℕ, 1 ≤ N ∧ (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ N ∈
      Ideal.ofList (List.ofFn relations) := by
  let R := MvPolynomial (Fin n) ℚ
  let I := Ideal.ofList (List.ofFn relations)
  let M : Ideal R := RingHom.ker MvPolynomial.constantCoeff
  have hM_prime : M.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ M := by rw [htop]; trivial
      change MvPolynomial.constantCoeff (1 : R) = 0 at h1
      simp at h1
    · intro a b hab
      change MvPolynomial.constantCoeff (a * b) = 0 at hab
      rw [map_mul] at hab
      rcases mul_eq_zero.mp hab with ha | hb
      · left; exact ha
      · right; exact hb
  have hI_le_M : I ≤ M := by
    change Ideal.span {r | r ∈ List.ofFn relations} ≤ M
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    change MvPolynomial.constantCoeff (relations j) = 0
    rw [MvPolynomial.constantCoeff_eq]
    exact coeff_zero_of_isWeightedHomogeneous_pos weights (hrel_hom j) (hdeg_pos j)
  have hI_le_core : ∀ P : Ideal R, I ≤ P → I ≤ homCore weights P := by
    intro P hIP
    change Ideal.span {r | r ∈ List.ofFn relations} ≤ homCore weights P
    rw [Ideal.span_le]
    intro p hp d
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    by_cases hdj : d = degs j
    · subst hdj
      rw [(hrel_hom j).weightedHomogeneousComponent_same]
      exact hIP (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩))
    · have hzero : MvPolynomial.weightedHomogeneousComponent weights d (relations j) = 0 := by
        ext e
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt
        · by_contra hne
          exact hdj (hwt.symm.trans (hrel_hom j hne))
        · rfl
      rw [hzero]
      exact P.zero_mem
  have hcore_le_M : ∀ P : Ideal R, P.IsPrime → homCore weights P ≤ M := by
    intro P hP f hf
    change MvPolynomial.constantCoeff f = 0
    rw [MvPolynomial.constantCoeff_eq]
    by_contra hne
    have h0 := hf 0
    have hc0 : MvPolynomial.weightedHomogeneousComponent weights 0 f = MvPolynomial.C (f.coeff 0) := by
      ext e
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg (Ne.symm he)]
        split_ifs with hwt
        · exfalso
          rw [weight_eq_sum] at hwt
          apply he; ext k
          have hle : e k * weights k ≤ 0 := by
            rw [← hwt]
            exact Finset.single_le_sum (f := fun l => e l * weights l)
              (fun l _ => Nat.zero_le _) (Finset.mem_univ k)
          have := hw k
          have : e k = 0 := by nlinarith
          simpa using this
        · rfl
    rw [hc0] at h0
    have h1 : (1 : R) ∈ P := by
      have hm := P.mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) h0
      rwa [← map_mul, inv_mul_cancel₀ hne, map_one] at hm
    exact hP.ne_top (P.eq_top_of_isUnit_mem h1 isUnit_one)
  have hdim0 : ringKrullDim (R ⧸ I) ≤ 0 := ringKrullDim_quotient_le_zero relations hreg
  have hXi_rad : (MvPolynomial.X i : R) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP_prime⟩
    let P' := homCore weights P
    have hP'_prime : P'.IsPrime := @homCore_isPrime n weights P hP_prime
    have hIP' : I ≤ P' := hI_le_core P hIP
    have hP'_q := map_quotient_isPrime_of_le hIP' hP'_prime
    have hP_q := map_quotient_isPrime_of_le hIP hP_prime
    have hM_q := map_quotient_isPrime_of_le hI_le_M hM_prime
    have heq1 : Ideal.map (Ideal.Quotient.mk I) P' = Ideal.map (Ideal.Quotient.mk I) P :=
      eq_of_le_of_isPrime_of_ringKrullDim_le_zero hdim0 hP'_q hP_q (Ideal.map_mono (homCore_le weights P))
    have heq2 : Ideal.map (Ideal.Quotient.mk I) P' = Ideal.map (Ideal.Quotient.mk I) M :=
      eq_of_le_of_isPrime_of_ringKrullDim_le_zero hdim0 hP'_q hM_q
        (Ideal.map_mono (hcore_le_M P hP_prime))
    have hPM_map : Ideal.map (Ideal.Quotient.mk I) P = Ideal.map (Ideal.Quotient.mk I) M :=
      heq1.symm.trans heq2
    have hPM : P = M := by
      have hc1 : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) P) = P := by
        rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIP]
      have hc2 : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) M) = M := by
        rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI_le_M]
      rw [← hc1, hPM_map, hc2]
    rw [hPM]
    change MvPolynomial.constantCoeff (MvPolynomial.X i : R) = 0
    simp
  obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp hXi_rad
  cases N with
  | zero =>
    exfalso
    rw [pow_zero] at hN
    have h1M := hI_le_M hN
    change MvPolynomial.constantCoeff (1 : R) = 0 at h1M
    simp at h1M
  | succ k => exact ⟨k + 1, Nat.succ_pos k, hN⟩

/- --- 3-Variable Koszul Complex and Socle Degree --- -/

private def koszul1 {R : Type*} [CommRing R] (g u : Fin 3 → R) : R :=
  g 0 * u 0 + g 1 * u 1 + g 2 * u 2

private def koszul2 {R : Type*} [CommRing R] (g v : Fin 3 → R) (i : Fin 3) : R :=
  if i = 0 then g 1 * v 2 - g 2 * v 1
  else if i = 1 then g 2 * v 0 - g 0 * v 2
  else g 0 * v 1 - g 1 * v 0

private def koszul3 {R : Type*} [CommRing R] (g : Fin 3 → R) (w : R) (i : Fin 3) : R :=
  g i * w

private lemma koszul1_koszul2 {R : Type*} [CommRing R] (g v : Fin 3 → R) :
    koszul1 g (koszul2 g v) = 0 := by
  dsimp only [koszul1, koszul2]
  simp only [↓reduceIte, Fin.isValue]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h10, h20, h21, ↓reduceIte]
  ring

private lemma koszul2_koszul3 {R : Type*} [CommRing R] (g : Fin 3 → R) (w : R) :
    koszul2 g (koszul3 g w) = 0 := by
  funext i
  fin_cases i <;> dsimp only [koszul2, koszul3, Pi.zero_apply] <;> simp <;> ring

private lemma ofList_ne_top_of_hom_pos {n : ℕ} (weights : Fin n → ℕ)
    (g : Fin n → MvPolynomial (Fin n) ℚ) (dg : Fin n → ℕ)
    (hdg_pos : ∀ j, 0 < dg j)
    (hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j)) :
    Ideal.ofList (List.ofFn g) ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin n) ℚ) ∈ Ideal.ofList (List.ofFn g) := by
    rw [htop]; trivial
  have hle : Ideal.ofList (List.ofFn g) ≤ RingHom.ker MvPolynomial.constantCoeff := by
    change Ideal.span {r | r ∈ List.ofFn g} ≤ _
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    change MvPolynomial.constantCoeff (g j) = 0
    rw [MvPolynomial.constantCoeff_eq]
    exact coeff_zero_of_isWeightedHomogeneous_pos weights (hg_hom j) (hdg_pos j)
  have h0 : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin n) ℚ) = 0 := hle h1
  simp at h0

private lemma isWeaklyRegular_cons_of_nonZeroDivisor {R : Type*} [CommRing R] (r : R) (rs : List R)
    (hr : ∀ x : R, r * x = 0 → x = 0)
    (hrs : RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.span {r})
      (rs.map (Ideal.Quotient.mk (Ideal.span {r})))) :
    RingTheory.Sequence.IsWeaklyRegular R (r :: rs) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff']
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero]
    apply hr
    have hmul : r * x = r * y := by simpa [smul_eq_mul] using hxy
    linear_combination hmul
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isWeaklyRegular_congr _).mpr hrs

private lemma weaklyRegular2_pack {R : Type*} [CommRing R] (g : Fin 2 → R)
    (h0 : ∀ x : R, g 0 * x = 0 → x = 0)
    (h1 : ∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0}) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn g) := by
  have hlist : List.ofFn g = [g 0, g 1] := by simp [List.ofFn_succ]
  rw [hlist]
  refine isWeaklyRegular_cons_of_nonZeroDivisor (g 0) [g 1] h0 ?_
  simp only [List.map_cons, List.map_nil]
  refine isWeaklyRegular_cons_of_nonZeroDivisor _ [] ?_ (RingTheory.Sequence.IsWeaklyRegular.nil _ _)
  intro xbar hxbar
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply h1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact hxbar

private lemma regular3_pack {R : Type*} [CommRing R] (g : Fin 3 → R)
    (h0 : ∀ x : R, g 0 * x = 0 → x = 0)
    (h1 : ∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0})
    (h2 : ∀ x : R, g 2 * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1})
    (hne_top : Ideal.ofList (List.ofFn g) ≠ ⊤) :
    RingTheory.Sequence.IsRegular R (List.ofFn g) := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · have hlist : List.ofFn g = [g 0, g 1, g 2] := by simp [List.ofFn_succ]
    rw [hlist]
    refine isWeaklyRegular_cons_of_nonZeroDivisor (g 0) [g 1, g 2] h0 ?_
    have hmap : [g 1, g 2].map (Ideal.Quotient.mk (Ideal.span {g 0})) =
        List.ofFn ![Ideal.Quotient.mk (Ideal.span {g 0}) (g 1),
          Ideal.Quotient.mk (Ideal.span {g 0}) (g 2)] := by
      simp [List.ofFn_succ]
    rw [hmap]
    refine weaklyRegular2_pack _ ?_ ?_
    · intro xbar hxbar
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      simp only [Matrix.cons_val_zero] at hxbar
      rw [Ideal.Quotient.eq_zero_iff_mem]
      apply h1
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hxbar
    · intro xbar hxbar
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxbar ⊢
      rw [Ideal.mem_span_singleton] at hxbar ⊢
      obtain ⟨bbar, hb⟩ := hxbar
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
      have hdiff : g 2 * x - g 1 * b ∈ Ideal.span {g 0} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hb, sub_self]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hdiff
      have hx_mem : x ∈ Ideal.span {g 0, g 1} := by
        apply h2
        rw [Ideal.mem_span_pair]
        exact ⟨a, b, by linear_combination -ha⟩
      obtain ⟨a', b', hx_eq⟩ := Ideal.mem_span_pair.mp hx_mem
      refine ⟨Ideal.Quotient.mk _ b', ?_⟩
      rw [← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨-a', by linear_combination hx_eq⟩
  · rw [smul_eq_mul, Ideal.mul_top]
    exact hne_top.symm

private lemma regular3_unpack {R : Type*} [CommRing R] (g : Fin 3 → R)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn g)) :
    (∀ x : R, g 0 * x = 0 → x = 0) ∧
    (∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0}) ∧
    (∀ x : R, g 2 * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1}) := by
  have hlist : List.ofFn g = [g 0, g 1, g 2] := by simp [List.ofFn_succ]
  rw [hlist] at hreg
  obtain ⟨hg0, hreg1⟩ := isRegular_quotient_step (g 0) [g 1, g 2] hreg
  simp only [List.map_cons, List.map_nil] at hreg1
  obtain ⟨hg1, hreg2⟩ := isRegular_quotient_step (Ideal.Quotient.mk (Ideal.span {g 0}) (g 1))
    [Ideal.Quotient.mk (Ideal.span {g 0}) (g 2)] hreg1
  simp only [List.map_cons, List.map_nil] at hreg2
  obtain ⟨hg2, _⟩ := isRegular_quotient_step _ [] hreg2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (mem_nonZeroDivisors_iff_right.mp hg0) x (by rw [mul_comm]; exact hx)
  · intro x hx
    have hmk : Ideal.Quotient.mk (Ideal.span {g 0}) (g 1) *
        Ideal.Quotient.mk (Ideal.span {g 0}) x = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    have h0 := (mem_nonZeroDivisors_iff_right.mp hg1) _ (by rw [mul_comm]; exact hmk)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro x hx
    let q0 := Ideal.Quotient.mk (Ideal.span {g 0})
    let J1 : Ideal (R ⧸ Ideal.span {g 0}) := Ideal.span {q0 (g 1)}
    have hmemJ1 : q0 (g 2 * x) ∈ J1 := by
      rw [Ideal.mem_span_pair] at hx
      obtain ⟨a, b, hab⟩ := hx
      rw [← hab, map_add, map_mul, map_mul]
      have hq0 : q0 (g 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hq0, mul_zero, zero_add, Ideal.mem_span_singleton]
      exact ⟨q0 b, mul_comm _ _⟩
    have hmk2 : Ideal.Quotient.mk J1 (q0 (g 2)) * Ideal.Quotient.mk J1 (q0 x) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hmemJ1
    have h0 := (mem_nonZeroDivisors_iff_right.mp hg2) _ (by rw [mul_comm]; exact hmk2)
    have hxJ1 : q0 x ∈ J1 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hxJ1
    obtain ⟨bbar, hb⟩ := hxJ1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
    have hdiff : x - g 1 * b ∈ Ideal.span {g 0} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, sub_self]
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨a, ha⟩ := hdiff
    rw [Ideal.mem_span_pair]
    refine ⟨a, b, ?_⟩
    linear_combination -ha

private lemma koszul3_hom_exact1 {weights : Fin 3 → ℕ}
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ)
    (hg_hom : ∀ i, (g i).IsWeightedHomogeneous weights (dg i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g))
    (z : ℤ) (u : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hu_hom : ∀ i, IsWHomZ weights (z - (dg i : ℤ)) (u i))
    (hker : koszul1 g u = 0) :
    ∃ v : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ k : Fin 3, IsWHomZ weights (z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg k : ℤ)) (v k)) ∧
      koszul2 g v = u := by
  obtain ⟨hr0, hr1, hr2⟩ := regular3_unpack g hreg
  have hu2_mem : g 2 * u 2 ∈ Ideal.span {g 0, g 1} := by
    rw [Ideal.mem_span_pair]
    refine ⟨-u 0, -u 1, ?_⟩
    dsimp only [koszul1] at hker
    linear_combination -hker
  have hu2_span := hr2 (u 2) hu2_mem
  rw [Ideal.mem_span_pair] at hu2_span
  obtain ⟨v1_raw, v0_neg, hv2_eq⟩ := hu2_span
  let v0_raw := -v0_neg
  have hu2_eq : u 2 = g 0 * v1_raw - g 1 * v0_raw := by
    dsimp only [v0_raw]; linear_combination -hv2_eq
  have hu1_mem : g 1 * (u 1 - g 2 * v0_raw) ∈ Ideal.span {g 0} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨-(u 0 + g 2 * v1_raw), ?_⟩
    dsimp only [koszul1] at hker
    linear_combination hker - g 2 * hu2_eq
  have hu1_span := hr1 (u 1 - g 2 * v0_raw) hu1_mem
  rw [Ideal.mem_span_singleton] at hu1_span
  obtain ⟨v2_neg, hv1_eq⟩ := hu1_span
  let v2_raw := -v2_neg
  have hu1_eq : u 1 = g 2 * v0_raw - g 0 * v2_raw := by
    dsimp only [v2_raw]; linear_combination hv1_eq
  have hu0_eq : u 0 = g 1 * v2_raw - g 2 * v1_raw := by
    rw [← sub_eq_zero]
    apply hr0
    dsimp only [koszul1] at hker
    linear_combination hker - g 1 * hu1_eq - g 2 * hu2_eq
  let v : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    fun k => wCompZ weights (z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg k : ℤ))
      (if k = 0 then v0_raw else if k = 1 then v1_raw else v2_raw)
  refine ⟨v, fun k => isWHomZ_wCompZ weights _ _, ?_⟩
  funext i
  fin_cases i
  · change g 1 * v 2 - g 2 * v 1 = u 0
    have hcomp := congrArg (wCompZ weights (z - (dg 0 : ℤ))) hu0_eq
    rw [wCompZ_eq_self_of_isWHomZ weights (hu_hom 0), wCompZ_sub,
      wCompZ_mul_hom_left weights (hg_hom 1), wCompZ_mul_hom_left weights (hg_hom 2)] at hcomp
    have e2 : z - (dg 0 : ℤ) - (dg 1 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 2 : ℤ) := by omega
    have e1 : z - (dg 0 : ℤ) - (dg 2 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 1 : ℤ) := by omega
    rw [e2, e1] at hcomp
    exact hcomp.symm
  · change g 2 * v 0 - g 0 * v 2 = u 1
    have hcomp := congrArg (wCompZ weights (z - (dg 1 : ℤ))) hu1_eq
    rw [wCompZ_eq_self_of_isWHomZ weights (hu_hom 1), wCompZ_sub,
      wCompZ_mul_hom_left weights (hg_hom 2), wCompZ_mul_hom_left weights (hg_hom 0)] at hcomp
    have e0 : z - (dg 1 : ℤ) - (dg 2 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 0 : ℤ) := by omega
    have e2 : z - (dg 1 : ℤ) - (dg 0 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 2 : ℤ) := by omega
    rw [e0, e2] at hcomp
    exact hcomp.symm
  · change g 0 * v 1 - g 1 * v 0 = u 2
    have hcomp := congrArg (wCompZ weights (z - (dg 2 : ℤ))) hu2_eq
    rw [wCompZ_eq_self_of_isWHomZ weights (hu_hom 2), wCompZ_sub,
      wCompZ_mul_hom_left weights (hg_hom 0), wCompZ_mul_hom_left weights (hg_hom 1)] at hcomp
    have e1 : z - (dg 2 : ℤ) - (dg 0 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 1 : ℤ) := by omega
    have e0 : z - (dg 2 : ℤ) - (dg 1 : ℤ) = z - (dg 0 + dg 1 + dg 2 : ℤ) + (dg 0 : ℤ) := by omega
    rw [e1, e0] at hcomp
    exact hcomp.symm

private lemma koszul3_hom_exact2 {weights : Fin 3 → ℕ}
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ)
    (hg_hom : ∀ i, (g i).IsWeightedHomogeneous weights (dg i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g))
    (z : ℤ) (v : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hv_hom : ∀ k, IsWHomZ weights (z + (dg k : ℤ)) (v k))
    (hker : koszul2 g v = 0) :
    ∃ w : MvPolynomial (Fin 3) ℚ, IsWHomZ weights z w ∧ koszul3 g w = v := by
  obtain ⟨hr0, hr1, _⟩ := regular3_unpack g hreg
  have hk1 : g 2 * v 0 - g 0 * v 2 = 0 := congrFun hker 1
  have hk2 : g 0 * v 1 - g 1 * v 0 = 0 := congrFun hker 2
  have hv0_mem : g 1 * v 0 ∈ Ideal.span {g 0} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨v 1, by linear_combination -hk2⟩
  have hv0_span := hr1 (v 0) hv0_mem
  rw [Ideal.mem_span_singleton] at hv0_span
  obtain ⟨w_raw, hw0⟩ := hv0_span
  have hw1 : v 1 = g 1 * w_raw := by
    rw [← sub_eq_zero]; apply hr0; linear_combination hk2 + g 1 * hw0
  have hw2 : v 2 = g 2 * w_raw := by
    rw [← sub_eq_zero]; apply hr0; linear_combination -hk1 + g 2 * hw0
  let w := wCompZ weights z w_raw
  refine ⟨w, isWHomZ_wCompZ weights z w_raw, ?_⟩
  funext k
  fin_cases k
  · change g 0 * w = v 0
    have hc := congrArg (wCompZ weights (z + (dg 0 : ℤ))) hw0
    rw [wCompZ_eq_self_of_isWHomZ weights (hv_hom 0), wCompZ_mul_hom_left weights (hg_hom 0)] at hc
    have ez : z + (dg 0 : ℤ) - (dg 0 : ℤ) = z := by omega
    rw [ez] at hc; exact hc.symm
  · change g 1 * w = v 1
    have hc := congrArg (wCompZ weights (z + (dg 1 : ℤ))) hw1
    rw [wCompZ_eq_self_of_isWHomZ weights (hv_hom 1), wCompZ_mul_hom_left weights (hg_hom 1)] at hc
    have ez : z + (dg 1 : ℤ) - (dg 1 : ℤ) = z := by omega
    rw [ez] at hc; exact hc.symm
  · change g 2 * w = v 2
    have hc := congrArg (wCompZ weights (z + (dg 2 : ℤ))) hw2
    rw [wCompZ_eq_self_of_isWHomZ weights (hv_hom 2), wCompZ_mul_hom_left weights (hg_hom 2)] at hc
    have ez : z + (dg 2 : ℤ) - (dg 2 : ℤ) = z := by omega
    rw [ez] at hc; exact hc.symm

private lemma coeff_X_mul_eq {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) (e : Fin n →₀ ℕ) :
    (MvPolynomial.X i * p).coeff e =
      if e i = 0 then 0 else p.coeff (e - Finsupp.single i 1) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hi : e i = 0
  · have hns : i ∉ e.support := by simp [Finsupp.mem_support_iff, hi]
    rw [if_neg hns, if_pos hi]
  · have hs : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
    rw [if_pos hs, if_neg hi]

private lemma isRegular_vars_fin3 :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ))) := by
  refine regular3_pack (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ)) ?_ ?_ ?_
    (ofList_ne_top_of_hom_pos (fun _ => 1) _ (fun _ => 1) (fun _ => Nat.one_pos)
      (fun i => MvPolynomial.isWeightedHomogeneous_X ℚ _ i))
  · intro f hf
    exact (mul_eq_zero.mp hf).resolve_left (MvPolynomial.X_ne_zero 0)
  · intro p hxp
    rw [Ideal.mem_span_singleton] at hxp ⊢
    obtain ⟨q, hq⟩ := hxp
    let q' : MvPolynomial (Fin 3) ℚ :=
      ∑ e ∈ p.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (p.coeff e)
    refine ⟨q', ?_⟩
    ext e
    rw [coeff_X_mul_eq]
    by_cases he : p.coeff e = 0
    · rw [he]
      split_ifs with h0
      · rfl
      · dsimp only [q']
        rw [MvPolynomial.coeff_sum]
        symm
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hme
        · exfalso
          have hm0 : m = e := by
            ext j; by_cases hj : j = 0
            · subst hj
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hme
              simp at this
              have hpos : 0 < m 0 := by
                by_contra hz
                have hm_zero : m 0 = 0 := by omega
                have hc := congrArg (MvPolynomial.coeff (Finsupp.single 1 1 + m)) hq
                rw [MvPolynomial.coeff_X_mul, coeff_X_mul_eq] at hc
                simp [hm_zero] at hc
                exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
              omega
            · have := congrArg (fun f : Fin 3 →₀ ℕ => f j) hme
              simpa [hj] using this
          exact (MvPolynomial.mem_support_iff.mp hm) (hm0 ▸ he)
        · rfl
    · have hpos0 : 0 < e 0 := by
        by_contra hz
        have he0 : e 0 = 0 := by omega
        have hc := congrArg (MvPolynomial.coeff (Finsupp.single 1 1 + e)) hq
        rw [MvPolynomial.coeff_X_mul, coeff_X_mul_eq] at hc
        simp [he0] at hc
        exact he (by simpa using hc)
      dsimp only [q']
      rw [if_neg (Nat.ne_of_gt hpos0), MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro m hm hme
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hsub
        · exfalso
          have hm0 : 0 < m 0 := by
            by_contra hz
            have hm_z : m 0 = 0 := by omega
            have hc := congrArg (MvPolynomial.coeff (Finsupp.single 1 1 + m)) hq
            rw [MvPolynomial.coeff_X_mul, coeff_X_mul_eq] at hc
            simp [hm_z] at hc
            exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
          apply hme
          ext j
          have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
          by_cases hj0 : j = 0
          · subst hj0; simp at hj; omega
          · simpa [hj0] using hj
        · rfl
      · intro hno; exact (hno (MvPolynomial.mem_support_iff.mpr he)).elim
  · intro p hxp
    rw [Ideal.mem_span_pair] at hxp ⊢
    obtain ⟨a, b, hab⟩ := hxp
    have ha : MvPolynomial.X 2 * p - MvPolynomial.X 1 * b = MvPolynomial.X 0 * a := by
      linear_combination -hab
    let p0 : MvPolynomial (Fin 3) ℚ :=
      ∑ e ∈ p.support.filter (fun e => 0 < e 0),
        MvPolynomial.monomial (e - Finsupp.single 0 1) (p.coeff e)
    let p1 : MvPolynomial (Fin 3) ℚ :=
      ∑ e ∈ p.support.filter (fun e => e 0 = 0 ∧ 0 < e 1),
        MvPolynomial.monomial (e - Finsupp.single 1 1) (p.coeff e)
    refine ⟨p0, p1, ?_⟩
    have hgoal : p - MvPolynomial.X 1 * p1 = MvPolynomial.X 0 * p0 := by
      ext e
      rw [MvPolynomial.coeff_sub, coeff_X_mul_eq, coeff_X_mul_eq]
      by_cases he0 : 0 < e 0
      · rw [if_neg (Nat.ne_of_gt he0)]
        have h_p1 : (if e 1 = 0 then 0 else p1.coeff (e - Finsupp.single 1 1)) = 0 := by
          split_ifs with he1
          · rfl
          · dsimp only [p1]
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hme
            · exfalso
              have hm0 : m 0 = 0 := (Finset.mem_filter.mp hm).2.1
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hme
              simp [hm0] at this
              omega
            · rfl
        rw [h_p1, sub_zero]
        dsimp only [p0]
        rw [MvPolynomial.coeff_sum]
        by_cases hep : e ∈ p.support
        · rw [Finset.sum_eq_single e]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
          · intro m hm hme
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hsub
            · exfalso
              have hm0 : 0 < m 0 := (Finset.mem_filter.mp hm).2
              apply hme; ext j
              have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
              by_cases hj0 : j = 0
              · subst hj0; simp at hj; omega
              · simpa [hj0] using hj
            · rfl
          · intro hno; exact (hno (Finset.mem_filter.mpr ⟨hep, he0⟩)).elim
        · have hpz : p.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using hep
          rw [hpz]; symm
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hsub
          · exfalso
            have hm0 : 0 < m 0 := (Finset.mem_filter.mp hm).2
            have hme : m = e := by
              ext j
              have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
              by_cases hj0 : j = 0
              · subst hj0; simp at hj; omega
              · simpa [hj0] using hj
            exact hep (hme ▸ (Finset.mem_filter.mp hm).1)
          · rfl
      · have he0_z : e 0 = 0 := by omega
        rw [if_pos he0_z]
        by_cases he1 : 0 < e 1
        · rw [if_neg (Nat.ne_of_gt he1)]
          dsimp only [p1]
          rw [MvPolynomial.coeff_sum]
          by_cases hep : e ∈ p.support
          · rw [Finset.sum_eq_single e]
            · rw [MvPolynomial.coeff_monomial, if_pos rfl, sub_self]
            · intro m hm hme
              rw [MvPolynomial.coeff_monomial]
              split_ifs with hsub
              · exfalso
                have hm1 : 0 < m 1 := (Finset.mem_filter.mp hm).2.2
                apply hme; ext j
                have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
                by_cases hj1 : j = 1
                · subst hj1; simp at hj; omega
                · simpa [hj1] using hj
              · rfl
            · intro hno; exact (hno (Finset.mem_filter.mpr ⟨hep, he0_z, he1⟩)).elim
          · have hpz : p.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using hep
            rw [hpz, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hsub
            · exfalso
              have hm1 : 0 < m 1 := (Finset.mem_filter.mp hm).2.2
              have hme : m = e := by
                ext j
                have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
                by_cases hj1 : j = 1
                · subst hj1; simp at hj; omega
                · simpa [hj1] using hj
              exact hep (hme ▸ (Finset.mem_filter.mp hm).1)
            · rfl
        · have he1_z : e 1 = 0 := by omega
          rw [if_pos he1_z, sub_zero]
          have hc := congrArg (MvPolynomial.coeff (Finsupp.single 2 1 + e)) ha
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul,
            coeff_X_mul_eq, coeff_X_mul_eq] at hc
          simpa [he0_z, he1_z] using hc
    linear_combination -hgoal

private lemma mem_koszul1_vars_of_pos {weights : Fin 3 → ℕ}
    {a : MvPolynomial (Fin 3) ℚ} {z : ℤ} (hz : 0 < z) (ha : IsWHomZ weights z a) :
    ∃ b : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ r : Fin 3, IsWHomZ weights (z - (weights r : ℤ)) (b r)) ∧
      a = koszul1 (fun r => MvPolynomial.X r) b := by
  let S0 := a.support.filter (fun e => 0 < e 0)
  let S1 := a.support.filter (fun e => e 0 = 0 ∧ 0 < e 1)
  let S2 := a.support.filter (fun e => e 0 = 0 ∧ e 1 = 0 ∧ 0 < e 2)
  let b0_raw := ∑ e ∈ S0, MvPolynomial.monomial (e - Finsupp.single 0 1) (a.coeff e)
  let b1_raw := ∑ e ∈ S1, MvPolynomial.monomial (e - Finsupp.single 1 1) (a.coeff e)
  let b2_raw := ∑ e ∈ S2, MvPolynomial.monomial (e - Finsupp.single 2 1) (a.coeff e)
  have ha_eq : a = MvPolynomial.X 0 * b0_raw + MvPolynomial.X 1 * b1_raw + MvPolynomial.X 2 * b2_raw := by
    have hmul_sum : ∀ (i : Fin 3) (S : Finset (Fin 3 →₀ ℕ)),
        (∀ e ∈ S, 0 < e i) →
        MvPolynomial.X i * (∑ e ∈ S, MvPolynomial.monomial (e - Finsupp.single i 1) (a.coeff e)) =
        ∑ e ∈ S, MvPolynomial.monomial e (a.coeff e) := by
      intro i S hS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hpos := hS e he
      have hadd : Finsupp.single i 1 + (e - Finsupp.single i 1) = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]
    rw [hmul_sum 0 S0 (fun e he => (Finset.mem_filter.mp he).2),
      hmul_sum 1 S1 (fun e he => (Finset.mem_filter.mp he).2.2),
      hmul_sum 2 S2 (fun e he => (Finset.mem_filter.mp he).2.2.2)]
    conv_lhs => rw [a.as_sum]
    have hunion : a.support = (S0 ∪ S1) ∪ S2 := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2]
      constructor
      · intro he
        by_cases h0 : 0 < e 0
        · exact Or.inl (Or.inl ⟨he, h0⟩)
        · have he0 : e 0 = 0 := by omega
          by_cases h1 : 0 < e 1
          · exact Or.inl (Or.inr ⟨he, he0, h1⟩)
          · have he1 : e 1 = 0 := by omega
            have h2 : 0 < e 2 := by
              by_contra hle2
              have he2 : e 2 = 0 := by omega
              have hez : e = 0 := by ext j; fin_cases j <;> simp [he0, he1, he2]
              subst hez
              have hwt := ha 0 (MvPolynomial.mem_support_iff.mp he)
              simp at hwt; omega
            exact Or.inr ⟨he, he0, he1, h2⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro e h0 h1
      have := (Finset.mem_filter.mp h0).2
      have := (Finset.mem_filter.mp h1).2.1
      omega
    have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro e h01 h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2
        have := (Finset.mem_filter.mp h2).2.1
        omega
      · have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2.1
        omega
    rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  let b : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    fun r => wCompZ weights (z - (weights r : ℤ)) (![b0_raw, b1_raw, b2_raw] r)
  refine ⟨b, fun r => isWHomZ_wCompZ weights _ _, ?_⟩
  have hc := congrArg (wCompZ weights z) ha_eq
  rw [wCompZ_eq_self_of_isWHomZ weights ha, wCompZ_add, wCompZ_add,
    wCompZ_mul_hom_left weights (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0),
    wCompZ_mul_hom_left weights (MvPolynomial.isWeightedHomogeneous_X ℚ weights 1),
    wCompZ_mul_hom_left weights (MvPolynomial.isWeightedHomogeneous_X ℚ weights 2)] at hc
  exact hc

private lemma socle_mem_ideal_of_ne_formal_dim {weights : Fin 3 → ℕ}
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ) (degs : Fin 3 → ℕ)
    (hrel_hom : ∀ j, (relations j).IsWeightedHomogeneous weights (degs j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    {s : MvPolynomial (Fin 3) ℚ} {m : ℕ} (hs : s.IsWeightedHomogeneous weights m)
    (hsoc : ∀ i : Fin 3, MvPolynomial.X i * s ∈ Ideal.ofList (List.ofFn relations))
    (hne : (m : ℤ) ≠ ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2)) :
    s ∈ Ideal.ofList (List.ofFn relations) := by
  let Xv : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => MvPolynomial.X i
  have hX_hom : ∀ i : Fin 3, (Xv i).IsWeightedHomogeneous weights (weights i) :=
    fun i => MvPolynomial.isWeightedHomogeneous_X ℚ weights i
  have hX_reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn Xv) := isRegular_vars_fin3
  have hexM : ∀ i : Fin 3, ∃ Mi : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ j : Fin 3, IsWHomZ weights ((m : ℤ) + (weights i : ℤ) - (degs j : ℤ)) (Mi j)) ∧
      Xv i * s = koszul1 relations Mi := by
    intro i
    have hmem := hsoc i
    have hspan : Ideal.ofList (List.ofFn relations) = Ideal.span (Set.range relations) := by
      change Ideal.span {r | r ∈ List.ofFn relations} = Ideal.span (Set.range relations)
      congr 1; ext p
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun h => List.mem_ofFn.mp h, fun ⟨j, hj⟩ => List.mem_ofFn.mpr ⟨j, hj⟩⟩
    rw [hspan, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨u, hu⟩ := hmem
    rw [Fin.sum_univ_three] at hu
    have hu' : Xv i * s = relations 0 * u 0 + relations 1 * u 1 + relations 2 * u 2 := by
      dsimp only [Xv]; linear_combination -hu
    refine ⟨fun j => wCompZ weights ((m : ℤ) + (weights i : ℤ) - (degs j : ℤ)) (u j),
      fun j => isWHomZ_wCompZ weights _ _, ?_⟩
    have hc := congrArg (wCompZ weights ((m : ℤ) + (weights i : ℤ))) hu'
    have hXs : IsWHomZ weights ((m : ℤ) + (weights i : ℤ)) (Xv i * s) := by
      have := (hX_hom i).mul hs
      simpa [Nat.cast_add, add_comm] using isWHomZ_of_nat weights this
    rw [wCompZ_eq_self_of_isWHomZ weights hXs, wCompZ_add, wCompZ_add,
      wCompZ_mul_hom_left weights (hrel_hom 0),
      wCompZ_mul_hom_left weights (hrel_hom 1),
      wCompZ_mul_hom_left weights (hrel_hom 2)] at hc
    exact hc
  choose M hM_hom hM_eq using hexM
  let Wsum : ℤ := (weights 0 : ℤ) + weights 1 + weights 2
  let Dsum : ℤ := (degs 0 : ℤ) + degs 1 + degs 2
  let C : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ := fun r j => koszul2 Xv (fun i => M i j) r
  have hmulX_hom : ∀ (r : Fin 3) {p : MvPolynomial (Fin 3) ℚ} {z : ℤ}, IsWHomZ weights z p →
      IsWHomZ weights (z + (weights r : ℤ)) (Xv r * p) := by
    intro r p z hp e he
    dsimp only [Xv] at he
    rw [coeff_X_mul_eq] at he
    split_ifs at he with her
    · exact (he rfl).elim
    · have hwt := hp _ he
      have hpos : 0 < e r := Nat.pos_of_ne_zero her
      have hadd : e - Finsupp.single r 1 + Finsupp.single r 1 = e := by
        ext l; by_cases hl : l = r
        · subst hl; simp; omega
        · simp [hl]
      have hwe : Finsupp.weight weights (e - Finsupp.single r 1) + weights r = Finsupp.weight weights e := by
        conv_rhs => rw [← hadd]
        rw [map_add, weight_single, one_mul]
      omega
  have hsub_hom : ∀ {z : ℤ} {p q : MvPolynomial (Fin 3) ℚ},
      IsWHomZ weights z p → IsWHomZ weights z q → IsWHomZ weights z (p - q) := by
    intro z p q hp hq e he
    rw [MvPolynomial.coeff_sub] at he
    by_cases hp0 : p.coeff e ≠ 0
    · exact hp e hp0
    · push Not at hp0; rw [hp0, zero_sub, neg_ne_zero] at he; exact hq e he
  have hC_hom : ∀ r j : Fin 3, IsWHomZ weights ((m : ℤ) + Wsum - (weights r : ℤ) - (degs j : ℤ)) (C r j) := by
    intro r j
    fin_cases r
    · change IsWHomZ weights ((m : ℤ) + Wsum - (weights 0 : ℤ) - (degs j : ℤ)) (Xv 1 * M 2 j - Xv 2 * M 1 j)
      have h1 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 0 : ℤ) - (degs j : ℤ)) (Xv 1 * M 2 j) := by
        intro e he; have := hmulX_hom 1 (hM_hom 2 j) e he; dsimp only [Wsum]; omega
      have h2 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 0 : ℤ) - (degs j : ℤ)) (Xv 2 * M 1 j) := by
        intro e he; have := hmulX_hom 2 (hM_hom 1 j) e he; dsimp only [Wsum]; omega
      exact hsub_hom h1 h2
    · change IsWHomZ weights ((m : ℤ) + Wsum - (weights 1 : ℤ) - (degs j : ℤ)) (Xv 2 * M 0 j - Xv 0 * M 2 j)
      have h1 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 1 : ℤ) - (degs j : ℤ)) (Xv 2 * M 0 j) := by
        intro e he; have := hmulX_hom 2 (hM_hom 0 j) e he; dsimp only [Wsum]; omega
      have h2 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 1 : ℤ) - (degs j : ℤ)) (Xv 0 * M 2 j) := by
        intro e he; have := hmulX_hom 0 (hM_hom 2 j) e he; dsimp only [Wsum]; omega
      exact hsub_hom h1 h2
    · change IsWHomZ weights ((m : ℤ) + Wsum - (weights 2 : ℤ) - (degs j : ℤ)) (Xv 0 * M 1 j - Xv 1 * M 0 j)
      have h1 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 2 : ℤ) - (degs j : ℤ)) (Xv 0 * M 1 j) := by
        intro e he; have := hmulX_hom 0 (hM_hom 1 j) e he; dsimp only [Wsum]; omega
      have h2 : IsWHomZ weights ((m : ℤ) + Wsum - (weights 2 : ℤ) - (degs j : ℤ)) (Xv 1 * M 0 j) := by
        intro e he; have := hmulX_hom 1 (hM_hom 0 j) e he; dsimp only [Wsum]; omega
      exact hsub_hom h1 h2
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hC_ker : ∀ r : Fin 3, koszul1 relations (C r) = 0 := by
    intro r
    have e0 := hM_eq 0; have e1 := hM_eq 1; have e2 := hM_eq 2
    dsimp only [koszul1] at e0 e1 e2
    fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      change relations 0 * koszul2 Xv (fun i => M i 0) _ +
        relations 1 * koszul2 Xv (fun i => M i 1) _ +
        relations 2 * koszul2 Xv (fun i => M i 2) _ = 0
    · dsimp only [koszul2]; simp only [↓reduceIte]
      linear_combination -Xv 1 * e2 + Xv 2 * e1
    · dsimp only [koszul2]; simp only [h10, ↓reduceIte]
      linear_combination -Xv 2 * e0 + Xv 0 * e2
    · dsimp only [koszul2]; simp only [h20, h21, ↓reduceIte]
      linear_combination -Xv 0 * e1 + Xv 1 * e0
  have hexN : ∀ r : Fin 3, ∃ Nr : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ k : Fin 3, IsWHomZ weights ((m : ℤ) + Wsum - (weights r : ℤ) - Dsum + (degs k : ℤ)) (Nr k)) ∧
      koszul2 relations Nr = C r :=
    fun r => koszul3_hom_exact1 relations degs hrel_hom hreg ((m : ℤ) + Wsum - (weights r : ℤ))
      (C r) (hC_hom r) (hC_ker r)
  choose N hN_hom hN_eq using hexN
  let v : Fin 3 → MvPolynomial (Fin 3) ℚ := fun k => koszul1 Xv (fun r => N r k)
  have hv_hom : ∀ k : Fin 3, IsWHomZ weights ((m : ℤ) + Wsum - Dsum + (degs k : ℤ)) (v k) := by
    intro k
    have h0 := hmulX_hom 0 (hN_hom 0 k)
    have h1 := hmulX_hom 1 (hN_hom 1 k)
    have h2 := hmulX_hom 2 (hN_hom 2 k)
    intro e he
    dsimp only [v, koszul1] at he
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
    by_cases hc0 : (Xv 0 * N 0 k).coeff e ≠ 0
    · have := h0 e hc0; omega
    · push Not at hc0; rw [hc0, zero_add] at he
      by_cases hc1 : (Xv 1 * N 1 k).coeff e ≠ 0
      · have := h1 e hc1; omega
      · push Not at hc1; rw [hc1, zero_add] at he
        have := h2 e he; omega
  have hv_ker : koszul2 relations v = 0 := by
    funext j
    have n0 := congrFun (hN_eq 0) j
    have n1 := congrFun (hN_eq 1) j
    have n2 := congrFun (hN_eq 2) j
    have kX := koszul1_koszul2 Xv (fun i => M i j)
    fin_cases j
    · change koszul2 relations v 0 = 0
      change koszul2 relations (N 0) 0 = koszul2 Xv (fun i => M i 0) 0 at n0
      change koszul2 relations (N 1) 0 = koszul2 Xv (fun i => M i 0) 1 at n1
      change koszul2 relations (N 2) 0 = koszul2 Xv (fun i => M i 0) 2 at n2
      change koszul1 Xv (koszul2 Xv (fun i => M i 0)) = 0 at kX
      dsimp only [v, koszul1, koszul2] at n0 n1 n2 kX ⊢
      simp only [h10, h20, h21, ↓reduceIte] at n0 n1 n2 kX ⊢
      linear_combination Xv 0 * n0 + Xv 1 * n1 + Xv 2 * n2 + kX
    · change koszul2 relations v 1 = 0
      change koszul2 relations (N 0) 1 = koszul2 Xv (fun i => M i 1) 0 at n0
      change koszul2 relations (N 1) 1 = koszul2 Xv (fun i => M i 1) 1 at n1
      change koszul2 relations (N 2) 1 = koszul2 Xv (fun i => M i 1) 2 at n2
      change koszul1 Xv (koszul2 Xv (fun i => M i 1)) = 0 at kX
      dsimp only [v, koszul1, koszul2] at n0 n1 n2 kX ⊢
      simp only [h10, h20, h21, ↓reduceIte] at n0 n1 n2 kX ⊢
      linear_combination Xv 0 * n0 + Xv 1 * n1 + Xv 2 * n2 + kX
    · change koszul2 relations v 2 = 0
      change koszul2 relations (N 0) 2 = koszul2 Xv (fun i => M i 2) 0 at n0
      change koszul2 relations (N 1) 2 = koszul2 Xv (fun i => M i 2) 1 at n1
      change koszul2 relations (N 2) 2 = koszul2 Xv (fun i => M i 2) 2 at n2
      change koszul1 Xv (koszul2 Xv (fun i => M i 2)) = 0 at kX
      dsimp only [v, koszul1, koszul2] at n0 n1 n2 kX ⊢
      simp only [h10, h20, h21, ↓reduceIte] at n0 n1 n2 kX ⊢
      linear_combination Xv 0 * n0 + Xv 1 * n1 + Xv 2 * n2 + kX
  obtain ⟨a, ha_hom, ha_eq⟩ := koszul3_hom_exact2 relations degs hrel_hom hreg
    ((m : ℤ) + Wsum - Dsum) v hv_hom hv_ker
  have hex_b : ∃ b : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ r : Fin 3, IsWHomZ weights ((m : ℤ) + Wsum - Dsum - (weights r : ℤ)) (b r)) ∧
      a = koszul1 Xv b := by
    by_cases hneg : (m : ℤ) + Wsum - Dsum < 0
    · refine ⟨fun _ => 0, fun _ => isWHomZ_zero weights _, ?_⟩
      rw [isWHomZ_eq_zero_of_neg weights hneg ha_hom]
      simp [koszul1]
    · have hpos : 0 < (m : ℤ) + Wsum - Dsum := by dsimp only [Wsum, Dsum]; omega
      exact mem_koszul1_vars_of_pos hpos ha_hom
  obtain ⟨b, hb_hom, hb_eq⟩ := hex_b
  have hNb_ker : ∀ k : Fin 3, koszul1 Xv (fun r => N r k - relations k * b r) = 0 := by
    intro k
    have hk := congrFun ha_eq k
    dsimp only [v, koszul1, koszul3] at hk ⊢
    rw [hb_eq] at hk
    dsimp only [koszul1] at hk
    linear_combination -hk
  have hNb_hom : ∀ k r : Fin 3,
      IsWHomZ weights ((m : ℤ) + Wsum - Dsum + (degs k : ℤ) - (weights r : ℤ))
        (N r k - relations k * b r) := by
    intro k r
    have hN' : IsWHomZ weights ((m : ℤ) + Wsum - Dsum + (degs k : ℤ) - (weights r : ℤ)) (N r k) := by
      have heq_z : (m : ℤ) + Wsum - (weights r : ℤ) - Dsum + (degs k : ℤ) =
          (m : ℤ) + Wsum - Dsum + (degs k : ℤ) - (weights r : ℤ) := by omega
      rw [← heq_z]
      exact hN_hom r k
    refine hsub_hom hN' ?_
    intro m' hm'
    rw [MvPolynomial.coeff_mul] at hm'
    obtain ⟨x, hx, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1 : (relations k).coeff x.1 ≠ 0 := fun h0 => by simp [h0] at hne'
    have hx2 : (b r).coeff x.2 ≠ 0 := fun h0 => by simp [h0] at hne'
    have hw1 := hrel_hom k hx1
    have hw2 := hb_hom r x.2 hx2
    have hsum : (Finsupp.weight weights m' : ℤ) =
        (Finsupp.weight weights x.1 : ℤ) + (Finsupp.weight weights x.2 : ℤ) := by
      exact_mod_cast (congrArg (Finsupp.weight weights) hadd.symm).trans (map_add _ _ _)
    omega
  have hexP : ∀ k : Fin 3, ∃ Pk : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ i : Fin 3, IsWHomZ weights
        ((m : ℤ) + Wsum - Dsum + (degs k : ℤ) - Wsum + (weights i : ℤ)) (Pk i)) ∧
      koszul2 Xv Pk = (fun r => N r k - relations k * b r) :=
    fun k => koszul3_hom_exact1 Xv weights hX_hom hX_reg
      ((m : ℤ) + Wsum - Dsum + (degs k : ℤ)) _ (hNb_hom k) (hNb_ker k)
  choose P hP_hom hP_eq using hexP
  let Q : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ := fun i j => koszul2 relations (fun k => P k i) j
  have hMQ_ker : ∀ j : Fin 3, koszul2 Xv (fun i => M i j - Q i j) = 0 := by
    intro j
    funext r
    have nr := congrFun (hN_eq r) j
    have p0 := congrFun (hP_eq 0) r
    have p1 := congrFun (hP_eq 1) r
    have p2 := congrFun (hP_eq 2) r
    fin_cases j <;> fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at nr p0 p1 p2 ⊢ <;>
      dsimp only [C, Q, koszul2, Pi.zero_apply] at nr p0 p1 p2 ⊢ <;>
      simp only [h10, h20, h21, ↓reduceIte] at nr p0 p1 p2 ⊢
    · linear_combination -nr - relations 1 * p2 + relations 2 * p1
    · linear_combination -nr - relations 1 * p2 + relations 2 * p1
    · linear_combination -nr - relations 1 * p2 + relations 2 * p1
    · linear_combination -nr - relations 2 * p0 + relations 0 * p2
    · linear_combination -nr - relations 2 * p0 + relations 0 * p2
    · linear_combination -nr - relations 2 * p0 + relations 0 * p2
    · linear_combination -nr - relations 0 * p1 + relations 1 * p0
    · linear_combination -nr - relations 0 * p1 + relations 1 * p0
    · linear_combination -nr - relations 0 * p1 + relations 1 * p0
  obtain ⟨hrX0, hrX1, _⟩ := regular3_unpack Xv hX_reg
  have hex_q : ∀ j : Fin 3, ∃ qj : MvPolynomial (Fin 3) ℚ, M 0 j - Q 0 j = Xv 0 * qj := by
    intro j
    have hk2 : Xv 0 * (M 1 j - Q 1 j) - Xv 1 * (M 0 j - Q 0 j) = 0 := by
      have h := congrFun (hMQ_ker j) 2
      dsimp only [koszul2, Pi.zero_apply] at h
      simpa only [h20, h21, ↓reduceIte] using h
    have hmem : Xv 1 * (M 0 j - Q 0 j) ∈ Ideal.span {Xv 0} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨M 1 j - Q 1 j, by linear_combination -hk2⟩
    have hspan := hrX1 _ hmem
    rwa [Ideal.mem_span_singleton] at hspan
  choose q hq using hex_q
  have hs_eq : s = koszul1 relations q := by
    rw [← sub_eq_zero]
    apply hrX0
    have e0 := hM_eq 0
    have kQ := koszul1_koszul2 relations (fun k => P k 0)
    have q0 := hq 0; have q1 := hq 1; have q2 := hq 2
    dsimp only [Q] at q0 q1 q2
    dsimp only [koszul1] at e0 kQ ⊢
    linear_combination e0 + kQ + relations 0 * q0 + relations 1 * q1 + relations 2 * q2
  rw [hs_eq]
  have hrel_mem : ∀ j : Fin 3, relations j ∈ Ideal.ofList (List.ofFn relations) :=
    fun j => Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  dsimp only [koszul1]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hrel_mem 0))
    (Ideal.mul_mem_right _ _ (hrel_mem 1))) (Ideal.mul_mem_right _ _ (hrel_mem 2))

private lemma vanish_above_formal_dim {weights : Fin 3 → ℕ}
    (hw : ∀ i, 0 < weights i)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ) (degs : Fin 3 → ℕ)
    (hdeg_pos : ∀ j, 0 < degs j)
    (hrel_hom : ∀ j, (relations j).IsWeightedHomogeneous weights (degs j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    {s : MvPolynomial (Fin 3) ℚ} {m : ℕ} (hs : s.IsWeightedHomogeneous weights m)
    (hgt : ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2) < (m : ℤ)) :
    s ∈ Ideal.ofList (List.ofFn relations) := by
  let I := Ideal.ofList (List.ofFn relations)
  obtain ⟨B0, hB0_pos, hB0⟩ := exists_X_pow_mem_of_isRegular weights hw relations degs hdeg_pos hrel_hom hreg 0
  obtain ⟨B1, hB1_pos, hB1⟩ := exists_X_pow_mem_of_isRegular weights hw relations degs hdeg_pos hrel_hom hreg 1
  obtain ⟨B2, hB2_pos, hB2⟩ := exists_X_pow_mem_of_isRegular weights hw relations degs hdeg_pos hrel_hom hreg 2
  let Mmax : ℕ := B0 * weights 0 + B1 * weights 1 + B2 * weights 2
  have hlarge : ∀ {k : ℕ} {p : MvPolynomial (Fin 3) ℚ},
      p.IsWeightedHomogeneous weights k → Mmax ≤ k → p ∈ I := by
    intro k p hp hk
    rw [p.as_sum]
    refine I.sum_mem fun e he => ?_
    have hwt : Finsupp.weight weights e = k := hp (MvPolynomial.mem_support_iff.mp he)
    rw [weight_eq_sum, Fin.sum_univ_three] at hwt
    have hexp : B0 ≤ e 0 ∨ B1 ≤ e 1 ∨ B2 ≤ e 2 := by
      by_contra hall; push Not at hall
      have := hw 0; have := hw 1; have := hw 2
      dsimp only [Mmax] at hk
      nlinarith
    have hmon_eq : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.C (p.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
      ext m'
      rw [MvPolynomial.coeff_monomial, mul_assoc, mul_assoc, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul,
        MvPolynomial.coeff_monomial]
      have he_eq : Finsupp.single 0 (e 0) + (Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2)) = e := by
        ext j; fin_cases j <;> simp
      rw [he_eq]
      split_ifs <;> simp
    rw [hmon_eq]
    rcases hexp with h0 | h1 | h2
    · have hdvd : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ e 0 =
          MvPolynomial.X 0 ^ (e 0 - B0) * MvPolynomial.X 0 ^ B0 := by
        rw [← pow_add, Nat.sub_add_cancel h0]
      rw [hdvd]
      exact I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ (I.mul_mem_left _ hB0)))
    · have hdvd : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ e 1 =
          MvPolynomial.X 1 ^ (e 1 - B1) * MvPolynomial.X 1 ^ B1 := by
        rw [← pow_add, Nat.sub_add_cancel h1]
      rw [hdvd]
      have : MvPolynomial.C (p.coeff e) * MvPolynomial.X (0 : Fin 3) ^ e 0 *
          (MvPolynomial.X 1 ^ (e 1 - B1) * MvPolynomial.X 1 ^ B1) * MvPolynomial.X 2 ^ e 2 =
          (MvPolynomial.C (p.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ (e 1 - B1) *
            MvPolynomial.X 2 ^ e 2) * MvPolynomial.X 1 ^ B1 := by ring
      rw [this]
      exact I.mul_mem_left _ hB1
    · have hdvd : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ^ e 2 =
          MvPolynomial.X 2 ^ (e 2 - B2) * MvPolynomial.X 2 ^ B2 := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      rw [hdvd, ← mul_assoc]
      exact I.mul_mem_left _ hB2
  have hdesc : ∀ gap : ℕ, ∀ {k : ℕ} {p : MvPolynomial (Fin 3) ℚ},
      p.IsWeightedHomogeneous weights k →
      ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2) < (k : ℤ) →
      Mmax - k ≤ gap → p ∈ I := by
    intro gap
    induction gap using Nat.strong_induction_on with
    | h gap ih =>
      intro k p hp hk hgap
      by_cases hMk : Mmax ≤ k
      · exact hlarge hp hMk
      · refine socle_mem_ideal_of_ne_formal_dim relations degs hrel_hom hreg hp ?_ (by omega)
        intro i
        have hXp : (MvPolynomial.X i * p).IsWeightedHomogeneous weights (weights i + k) :=
          (MvPolynomial.isWeightedHomogeneous_X ℚ weights i).mul hp
        have hwi := hw i
        by_cases hM_wi : Mmax ≤ weights i + k
        · exact hlarge hXp hM_wi
        · exact ih (Mmax - (weights i + k)) (by omega) hXp (by omega) le_rfl
  exact hdesc (Mmax - m) hs hgt le_rfl

private lemma eval_lift_deriv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk I (p i))
    (h : MvPolynomial (Fin n) ℚ) :
    D (Ideal.Quotient.mk I h) = Ideal.Quotient.mk I (∑ i : Fin n, p i * MvPolynomial.pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    have h0 : D (Ideal.Quotient.mk I (MvPolynomial.C c)) = 0 := D.map_algebraMap c
    rw [h0]; simp
  | add f g ihf ihg =>
    rw [map_add, D.map_add, ihf, ihg, ← map_add]
    congr 1; simp [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X f j ihf =>
    rw [map_mul, D.leibniz, ihf, hp j]
    simp only [smul_eq_mul, ← map_mul, ← map_add]
    congr 1
    have hs : ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
        (MvPolynomial.X j * ∑ i : Fin n, p i * MvPolynomial.pderiv i f) + f * p j := by
      have h1 : ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
          ∑ i : Fin n, (p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) +
            p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]; ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hs]; ring

private lemma halperin_rank_three_two_vars_zero
    (weights : Fin 3 → ℕ) (hw : ∀ i, 0 < weights i)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop)
    (D : Derivation ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q))
    (idx : Fin 3)
    (hzero_other : ∀ j : Fin 3, j ≠ idx →
      D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (MvPolynomial.X j)) = 0) :
    D = 0 := by
  choose degs hdeg_pos hrel_hom using hrel
  refine derivation_eq_zero_of_X_eq_zero (Ideal.ofList (List.ofFn relations)) D fun i => ?_
  by_cases hi : i = idx
  · subst hi
    by_contra hne_z
    have hle_drop : drop ≤ weights i := by
      by_contra hlt
      exact hne_z ((hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 (Nat.lt_of_not_ge hlt))
    obtain ⟨pz, hpz_hom, hpz_eq⟩ := (hD _ _ (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle_drop
    let mkI := Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations))
    have hz_ne : mkI pz ≠ 0 := by
      change Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) pz ≠ 0
      rwa [← hpz_eq]
    let NtopZ : ℤ := ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2)
    have hwt_bdd : ∀ e : Fin 3 →₀ ℕ, mkI (MvPolynomial.monomial e 1) * mkI pz ≠ 0 →
        (Finsupp.weight weights e : ℤ) + ((weights i - drop : ℕ) : ℤ) ≤ NtopZ := by
      intro e hne_e
      by_contra hgt
      push Not at hgt
      have hprod_hom : (MvPolynomial.monomial e 1 * pz).IsWeightedHomogeneous weights
          (Finsupp.weight weights e + (weights i - drop)) :=
        (MvPolynomial.isWeightedHomogeneous_monomial weights e 1 rfl).mul hpz_hom
      have hgt' : ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2) <
          ((Finsupp.weight weights e + (weights i - drop) : ℕ) : ℤ) := by
        dsimp only [NtopZ] at hgt; omega
      have hmem := vanish_above_formal_dim hw relations degs hdeg_pos hrel_hom hreg hprod_hom hgt'
      apply hne_e
      change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    let Pwt : ℕ → Prop := fun w => ∃ e : Fin 3 →₀ ℕ,
      Finsupp.weight weights e = w ∧ mkI (MvPolynomial.monomial e 1) * mkI pz ≠ 0
    have hP0 : Pwt 0 := ⟨0, by simp, by simpa [mkI] using hz_ne⟩
    have hPbdd : ∀ w, Pwt w → w ≤ NtopZ.toNat := by
      rintro w ⟨e, rfl, hne_e⟩
      have h := hwt_bdd e hne_e
      omega
    classical
    let S : Finset ℕ := (Finset.range (NtopZ.toNat + 1)).filter Pwt
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
    let wmax := S.max' hS_ne
    have hwmax_mem : wmax ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨emax, hemax_wt, hemax_ne⟩ := (Finset.mem_filter.mp hwmax_mem).2
    have hkill : ∀ j : Fin 3, MvPolynomial.X j * (MvPolynomial.monomial emax 1 * pz) ∈
        Ideal.ofList (List.ofFn relations) := by
      intro j
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      by_contra hne_j
      have hmon_mul : MvPolynomial.X j * MvPolynomial.monomial emax (1 : ℚ) =
          MvPolynomial.monomial (emax + Finsupp.single j 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
      have hne_j' : mkI (MvPolynomial.monomial (emax + Finsupp.single j 1) 1) * mkI pz ≠ 0 := by
        dsimp only [mkI]
        rw [← hmon_mul, map_mul, mul_assoc, ← map_mul]
        exact hne_j
      have hwt_j : Finsupp.weight weights (emax + Finsupp.single j 1) = wmax + weights j := by
        rw [map_add, hemax_wt, weight_single, one_mul]
      have hPj : Pwt (wmax + weights j) := ⟨emax + Finsupp.single j 1, hwt_j, hne_j'⟩
      have hmem_j : wmax + weights j ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hPbdd _ hPj; omega), hPj⟩
      have hle_max := Finset.le_max' S (wmax + weights j) hmem_j
      have := hw j
      omega
    have hprod_hom : (MvPolynomial.monomial emax 1 * pz).IsWeightedHomogeneous weights
        (wmax + (weights i - drop)) := by
      rw [← hemax_wt]
      exact (MvPolynomial.isWeightedHomogeneous_monomial weights emax 1 rfl).mul hpz_hom
    have hNtop_eq : ((wmax + (weights i - drop) : ℕ) : ℤ) = NtopZ := by
      by_contra hne_top
      have hmem := socle_mem_ideal_of_ne_formal_dim relations degs hrel_hom hreg hprod_hom hkill hne_top
      apply hemax_ne
      dsimp only [mkI]
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    have hmon_next_hom : (MvPolynomial.monomial (emax + Finsupp.single i 1) (1 : ℚ)).IsWeightedHomogeneous
        weights (wmax + weights i) := by
      refine MvPolynomial.isWeightedHomogeneous_monomial weights _ 1 ?_
      rw [map_add, hemax_wt, weight_single, one_mul]
    have hgt_next : ((degs 0 : ℤ) + degs 1 + degs 2) - ((weights 0 : ℤ) + weights 1 + weights 2) <
        ((wmax + weights i : ℕ) : ℤ) := by
      dsimp only [NtopZ] at hNtop_eq; omega
    have hnext_mem : MvPolynomial.monomial (emax + Finsupp.single i 1) (1 : ℚ) ∈
        Ideal.ofList (List.ofFn relations) :=
      vanish_above_formal_dim hw relations degs hdeg_pos hrel_hom hreg hmon_next_hom hgt_next
    have hpderiv_mon : MvPolynomial.pderiv i
        (MvPolynomial.monomial (emax + Finsupp.single i 1) (1 : ℚ)) =
        MvPolynomial.C ((emax i : ℚ) + 1) * MvPolynomial.monomial emax 1 := by
      ext e
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases he : e = emax
      · subst he; simp [mul_comm]
      · have hne_add : e + Finsupp.single i 1 ≠ emax + Finsupp.single i 1 :=
          fun h => he (add_right_cancel h)
        rw [if_neg (Ne.symm hne_add), if_neg (Ne.symm he), zero_mul, mul_zero]
    let p_vec : Fin 3 → MvPolynomial (Fin 3) ℚ := fun j => if j = i then pz else 0
    have hp_vec : ∀ j : Fin 3,
        D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (MvPolynomial.X j)) =
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (p_vec j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [p_vec] using hpz_eq
      · rw [hzero_other j hj]; simp [p_vec, hj]
    have h0_lhs : D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations))
        (MvPolynomial.monomial (emax + Finsupp.single i 1) 1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hnext_mem, map_zero]
    rw [eval_lift_deriv (Ideal.ofList (List.ofFn relations)) D p_vec hp_vec,
      Finset.sum_eq_single i] at h0_lhs
    · simp only [p_vec, ↓reduceIte, hpderiv_mon] at h0_lhs
      have hmul_eq : pz * (MvPolynomial.C ((emax i : ℚ) + 1) * MvPolynomial.monomial emax 1) =
          MvPolynomial.C ((emax i : ℚ) + 1) * (MvPolynomial.monomial emax 1 * pz) := by ring
      rw [hmul_eq, map_mul, map_mul] at h0_lhs
      have hc_inv : mkI (MvPolynomial.C ((emax i : ℚ) + 1)⁻¹) *
          (mkI (MvPolynomial.C ((emax i : ℚ) + 1)) * (mkI (MvPolynomial.monomial emax 1) * mkI pz)) = 0 := by
        dsimp only [mkI]
        rw [h0_lhs, mul_zero]
      have hc_ne : ((emax i : ℚ) + 1) ≠ 0 := by positivity
      dsimp only [mkI] at hc_inv
      rw [← mul_assoc, ← map_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne,
        MvPolynomial.C_1, map_one, one_mul] at hc_inv
      exact hemax_ne hc_inv
    · intro j _ hji; simp [p_vec, hji]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  · exact hzero_other i hi


end HalperinCaseA

namespace HalperinCaseB1
open MvPolynomial
open scoped Pointwise


/- Minimal shared helpers needed for standalone compile check of Case B1 -/

private lemma isRegular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (rs : List R) (h : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular S (rs.map e) := by
  refine (e.toAddEquiv.isRegular_congr ?_).mp h
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr ?_
  intro r _ x
  exact map_mul e r x

private lemma isRegular_quotient_step {R : Type*} [CommRing R] (r : R) (rs : List R)
    (h : RingTheory.Sequence.IsRegular R (r :: rs)) :
    r ∈ nonZeroDivisors R ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ideal.span {r})
        (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [RingTheory.Sequence.isRegular_cons_iff'] at h
  refine ⟨?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    exact h.1 (by simpa [smul_eq_mul, mul_comm] using hx)
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isRegular_congr _).mp h.2

private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma coeff_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    p.coeff 0 = 0 := by
  by_contra hne
  have hwt := hp hne
  simp at hwt
  omega

private lemma weightedHomogeneousComponent_mul_of_hom {n : ℕ} (weights : Fin n → ℕ)
    (a g : MvPolynomial (Fin n) ℚ) {dg : ℕ} (hg : g.IsWeightedHomogeneous weights dg) (m : ℕ) :
    (m < dg → MvPolynomial.weightedHomogeneousComponent weights m (a * g) = 0) ∧
    (dg ≤ m → MvPolynomial.weightedHomogeneousComponent weights m (a * g) =
      MvPolynomial.weightedHomogeneousComponent weights (m - dg) a * g) := by
  constructor
  · intro hlt
    ext e
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · exfalso
        have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        omega
    · rfl
  · intro hle
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with he
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        have hwt1 : Finsupp.weight weights x.1 = m - dg := by omega
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwt1]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt1
        · exfalso
          have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hwt2 := hg hgx
          have hsum : Finsupp.weight weights e = m := by
            rw [← hadd, map_add, hwt1, hwt2]
            omega
          exact he hsum
        · simp

private lemma eq_sum_weightedHomogeneousComponent {n : ℕ} (weights : Fin n → ℕ)
    (f : MvPolynomial (Fin n) ℚ) :
    f = ∑ d ∈ f.support.image (Finsupp.weight weights),
      MvPolynomial.weightedHomogeneousComponent weights d f := by
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.weight weights e)]
    · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
    · intro d _ hde
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg (Ne.symm hde)]
    · intro hmem
      exact (hmem (Finset.mem_image_of_mem _ he)).elim
  · have hf0 : f.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using he
    rw [hf0]; symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs <;> simp [hf0]

/- --- 1. Unpack, Pack, and Permute Homogeneous Regular Sequences in Fin 3 --- -/

private lemma regular3_unpack {R : Type*} [CommRing R] (g : Fin 3 → R)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn g)) :
    (∀ x : R, g 0 * x = 0 → x = 0) ∧
    (∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0}) ∧
    (∀ x : R, g 2 * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1}) := by
  have hlist : List.ofFn g = [g 0, g 1, g 2] := by simp [List.ofFn_succ]
  rw [hlist] at hreg
  obtain ⟨hg0, hreg1⟩ := isRegular_quotient_step (g 0) [g 1, g 2] hreg
  simp only [List.map_cons, List.map_nil] at hreg1
  obtain ⟨hg1, hreg2⟩ := isRegular_quotient_step (Ideal.Quotient.mk (Ideal.span {g 0}) (g 1))
    [Ideal.Quotient.mk (Ideal.span {g 0}) (g 2)] hreg1
  simp only [List.map_cons, List.map_nil] at hreg2
  obtain ⟨hg2, _⟩ := isRegular_quotient_step _ [] hreg2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (mem_nonZeroDivisors_iff_right.mp hg0) x (by rw [mul_comm]; exact hx)
  · intro x hx
    have hmk : Ideal.Quotient.mk (Ideal.span {g 0}) (g 1) *
        Ideal.Quotient.mk (Ideal.span {g 0}) x = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    have h0 := (mem_nonZeroDivisors_iff_right.mp hg1) _ (by rw [mul_comm]; exact hmk)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro x hx
    let q0 := Ideal.Quotient.mk (Ideal.span {g 0})
    let J1 : Ideal (R ⧸ Ideal.span {g 0}) := Ideal.span {q0 (g 1)}
    have hmemJ1 : q0 (g 2 * x) ∈ J1 := by
      rw [Ideal.mem_span_pair] at hx
      obtain ⟨a, b, hab⟩ := hx
      rw [← hab, map_add, map_mul, map_mul]
      have hq0 : q0 (g 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hq0, mul_zero, zero_add, Ideal.mem_span_singleton]
      exact ⟨q0 b, mul_comm _ _⟩
    have hmk2 : Ideal.Quotient.mk J1 (q0 (g 2)) * Ideal.Quotient.mk J1 (q0 x) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hmemJ1
    have h0 := (mem_nonZeroDivisors_iff_right.mp hg2) _ (by rw [mul_comm]; exact hmk2)
    have hxJ1 : q0 x ∈ J1 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hxJ1
    obtain ⟨bbar, hb⟩ := hxJ1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
    have hdiff : x - g 1 * b ∈ Ideal.span {g 0} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, sub_self]
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨a, ha⟩ := hdiff
    rw [Ideal.mem_span_pair]
    exact ⟨a, b, by linear_combination -ha⟩

private lemma ofList_ne_top_of_hom_pos {n : ℕ} (weights : Fin n → ℕ)
    (g : Fin n → MvPolynomial (Fin n) ℚ) (dg : Fin n → ℕ)
    (hdg_pos : ∀ j, 0 < dg j)
    (hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j)) :
    Ideal.ofList (List.ofFn g) ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin n) ℚ) ∈ Ideal.ofList (List.ofFn g) := by
    rw [htop]; trivial
  have hle : Ideal.ofList (List.ofFn g) ≤ RingHom.ker MvPolynomial.constantCoeff := by
    change Ideal.span {r | r ∈ List.ofFn g} ≤ _
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    change MvPolynomial.constantCoeff (g j) = 0
    rw [MvPolynomial.constantCoeff_eq]
    exact coeff_zero_of_isWeightedHomogeneous_pos weights (hg_hom j) (hdg_pos j)
  have h0 : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin n) ℚ) = 0 := hle h1
  simp at h0

private lemma isWeaklyRegular_cons_of_nonZeroDivisor {R : Type*} [CommRing R] (r : R) (rs : List R)
    (hr : ∀ x : R, r * x = 0 → x = 0)
    (hrs : RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.span {r})
      (rs.map (Ideal.Quotient.mk (Ideal.span {r})))) :
    RingTheory.Sequence.IsWeaklyRegular R (r :: rs) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff']
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero]
    apply hr
    have hmul : r * x = r * y := by simpa [smul_eq_mul] using hxy
    linear_combination hmul
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isWeaklyRegular_congr _).mpr hrs

private lemma weaklyRegular2_pack {R : Type*} [CommRing R] (g : Fin 2 → R)
    (h0 : ∀ x : R, g 0 * x = 0 → x = 0)
    (h1 : ∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0}) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn g) := by
  have hlist : List.ofFn g = [g 0, g 1] := by simp [List.ofFn_succ]
  rw [hlist]
  refine isWeaklyRegular_cons_of_nonZeroDivisor (g 0) [g 1] h0 ?_
  simp only [List.map_cons, List.map_nil]
  refine isWeaklyRegular_cons_of_nonZeroDivisor _ [] ?_ (RingTheory.Sequence.IsWeaklyRegular.nil _ _)
  intro xbar hxbar
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply h1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact hxbar

private lemma regular2_pack {R : Type*} [CommRing R] (g : Fin 2 → R)
    (h0 : ∀ x : R, g 0 * x = 0 → x = 0)
    (h1 : ∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0})
    (hne_top : Ideal.ofList (List.ofFn g) ≠ ⊤) :
    RingTheory.Sequence.IsRegular R (List.ofFn g) := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨weaklyRegular2_pack g h0 h1, ?_⟩
  rw [smul_eq_mul, Ideal.mul_top]
  exact hne_top.symm

private lemma regular3_pack {R : Type*} [CommRing R] (g : Fin 3 → R)
    (h0 : ∀ x : R, g 0 * x = 0 → x = 0)
    (h1 : ∀ x : R, g 1 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0})
    (h2 : ∀ x : R, g 2 * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1})
    (hne_top : Ideal.ofList (List.ofFn g) ≠ ⊤) :
    RingTheory.Sequence.IsRegular R (List.ofFn g) := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · have hlist : List.ofFn g = [g 0, g 1, g 2] := by simp [List.ofFn_succ]
    rw [hlist]
    refine isWeaklyRegular_cons_of_nonZeroDivisor (g 0) [g 1, g 2] h0 ?_
    have hmap : [g 1, g 2].map (Ideal.Quotient.mk (Ideal.span {g 0})) =
        List.ofFn ![Ideal.Quotient.mk (Ideal.span {g 0}) (g 1),
          Ideal.Quotient.mk (Ideal.span {g 0}) (g 2)] := by
      simp [List.ofFn_succ]
    rw [hmap]
    refine weaklyRegular2_pack _ ?_ ?_
    · intro xbar hxbar
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      simp only [Matrix.cons_val_zero] at hxbar
      rw [Ideal.Quotient.eq_zero_iff_mem]
      apply h1
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hxbar
    · intro xbar hxbar
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxbar ⊢
      rw [Ideal.mem_span_singleton] at hxbar ⊢
      obtain ⟨bbar, hb⟩ := hxbar
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
      have hdiff : g 2 * x - g 1 * b ∈ Ideal.span {g 0} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hb, sub_self]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hdiff
      have hx_mem : x ∈ Ideal.span {g 0, g 1} := by
        apply h2
        rw [Ideal.mem_span_pair]
        exact ⟨a, b, by linear_combination -ha⟩
      obtain ⟨a', b', hx_eq⟩ := Ideal.mem_span_pair.mp hx_mem
      refine ⟨Ideal.Quotient.mk _ b', ?_⟩
      rw [← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨-a', by linear_combination hx_eq⟩
  · rw [smul_eq_mul, Ideal.mul_top]
    exact hne_top.symm

private lemma isRegular_swap01_hom {weights : Fin 3 → ℕ}
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ)
    (hdg_pos : ∀ j, 0 < dg j)
    (hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g)) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn ![g 1, g 0, g 2]) := by
  obtain ⟨h0, h1, h2⟩ := regular3_unpack g hreg
  have hg1_ne : g 1 ≠ 0 := by
    intro hz
    have h1mem : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span {g 0} :=
      h1 1 (by simp [hz])
    rw [Ideal.mem_span_singleton] at h1mem
    obtain ⟨q, hq⟩ := h1mem
    have hc := congrArg MvPolynomial.constantCoeff hq
    have hc0 : MvPolynomial.constantCoeff (g 0) = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      exact coeff_zero_of_isWeightedHomogeneous_pos weights (hg_hom 0) (hdg_pos 0)
    simp [hc0] at hc
  refine regular3_pack ![g 1, g 0, g 2] ?_ ?_ ?_
    (ofList_ne_top_of_hom_pos weights ![g 1, g 0, g 2] ![dg 1, dg 0, dg 2]
      (fun j => by fin_cases j <;> simp [hdg_pos])
      (fun j => by fin_cases j <;> simp [hg_hom]))
  · intro x hx
    exact (mul_eq_zero.mp hx).resolve_left hg1_ne
  · intro x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
    rw [Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hmem : g 1 * y ∈ Ideal.span {g 0} := Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (h1 y hmem)
    refine ⟨z, ?_⟩
    rw [← sub_eq_zero]
    apply h0
    linear_combination hy + g 1 * hz
  · intro x hx
    change g 2 * x ∈ Ideal.span {g 1, g 0} at hx
    change x ∈ Ideal.span {g 1, g 0}
    rw [Set.pair_comm] at hx ⊢
    exact h2 x hx

private lemma isRegular_swap12_hom {weights : Fin 3 → ℕ}
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ)
    (hdg_pos : ∀ j, 0 < dg j)
    (hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g)) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn ![g 0, g 2, g 1]) := by
  obtain ⟨h0, h1, h2⟩ := regular3_unpack g hreg
  have hc_reg : ∀ x : MvPolynomial (Fin 3) ℚ, g 2 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0} := by
    have hhom_step : ∀ d : ℕ, ∀ x : MvPolynomial (Fin 3) ℚ,
        x.IsWeightedHomogeneous weights d → g 2 * x ∈ Ideal.span {g 0} → x ∈ Ideal.span {g 0} := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro x hx_hom hcx
        have hmem2 : x ∈ Ideal.span {g 0, g 1} :=
          h2 x (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hcx)
        rw [Ideal.mem_span_pair] at hmem2
        obtain ⟨u, v, huv⟩ := hmem2
        have hcomp := congrArg (MvPolynomial.weightedHomogeneousComponent weights d) huv
        rw [hx_hom.weightedHomogeneousComponent_same, map_add] at hcomp
        by_cases hlt1 : d < dg 1
        · rw [(weightedHomogeneousComponent_mul_of_hom weights v (g 1) (hg_hom 1) d).1 hlt1,
            add_zero] at hcomp
          rw [← hcomp]
          by_cases hlt0 : d < dg 0
          · rw [(weightedHomogeneousComponent_mul_of_hom weights u (g 0) (hg_hom 0) d).1 hlt0]
            exact Ideal.zero_mem _
          · rw [(weightedHomogeneousComponent_mul_of_hom weights u (g 0) (hg_hom 0) d).2 (Nat.le_of_not_lt hlt0)]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        · have hge1 := Nat.le_of_not_lt hlt1
          let vd := MvPolynomial.weightedHomogeneousComponent weights (d - dg 1) v
          have hvd_hom : vd.IsWeightedHomogeneous weights (d - dg 1) :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ v
          have huv_d : ∃ u' : MvPolynomial (Fin 3) ℚ, x = g 0 * u' + g 1 * vd := by
            rw [(weightedHomogeneousComponent_mul_of_hom weights v (g 1) (hg_hom 1) d).2 hge1] at hcomp
            by_cases hlt0 : d < dg 0
            · rw [(weightedHomogeneousComponent_mul_of_hom weights u (g 0) (hg_hom 0) d).1 hlt0,
                zero_add] at hcomp
              exact ⟨0, by rw [← hcomp]; dsimp only [vd]; ring⟩
            · rw [(weightedHomogeneousComponent_mul_of_hom weights u (g 0) (hg_hom 0) d).2 (Nat.le_of_not_lt hlt0)] at hcomp
              exact ⟨MvPolynomial.weightedHomogeneousComponent weights (d - dg 0) u,
                by rw [← hcomp]; dsimp only [vd]; ring⟩
          obtain ⟨u', hx_eq⟩ := huv_d
          have hgv_mem : g 1 * (g 2 * vd) ∈ Ideal.span {g 0} := by
            rw [Ideal.mem_span_singleton] at hcx ⊢
            obtain ⟨w, hw⟩ := hcx
            exact ⟨w - g 2 * u', by linear_combination hw - g 2 * hx_eq⟩
          have hc_vd := h1 (g 2 * vd) hgv_mem
          have hdb_pos := hdg_pos 1
          have hvd_in : vd ∈ Ideal.span {g 0} := ih (d - dg 1) (by omega) vd hvd_hom hc_vd
          rw [hx_eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
            (Ideal.mul_mem_left _ _ hvd_in)
    intro x hcx
    rw [eq_sum_weightedHomogeneousComponent weights x]
    refine Ideal.sum_mem _ fun d _ => ?_
    have hxd_hom : (MvPolynomial.weightedHomogeneousComponent weights d x).IsWeightedHomogeneous weights d :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d x
    apply hhom_step d _ hxd_hom
    rw [Ideal.mem_span_singleton] at hcx ⊢
    obtain ⟨w, hw⟩ := hcx
    have hc := congrArg (MvPolynomial.weightedHomogeneousComponent weights (d + dg 2)) hw
    have hd_ge : dg 2 ≤ d + dg 2 := Nat.le_add_left _ _
    have hsub2 : d + dg 2 - dg 2 = d := Nat.add_sub_cancel _ _
    rw [mul_comm (g 2) x,
      (weightedHomogeneousComponent_mul_of_hom weights x (g 2) (hg_hom 2) (d + dg 2)).2 hd_ge,
      hsub2] at hc
    by_cases hlt0 : d + dg 2 < dg 0
    · rw [mul_comm (g 0) w,
        (weightedHomogeneousComponent_mul_of_hom weights w (g 0) (hg_hom 0) (d + dg 2)).1 hlt0] at hc
      exact ⟨0, by linear_combination hc⟩
    · rw [mul_comm (g 0) w,
        (weightedHomogeneousComponent_mul_of_hom weights w (g 0) (hg_hom 0) (d + dg 2)).2 (Nat.le_of_not_lt hlt0)] at hc
      exact ⟨MvPolynomial.weightedHomogeneousComponent weights (d + dg 2 - dg 0) w,
        by linear_combination hc⟩
  refine regular3_pack ![g 0, g 2, g 1] h0 hc_reg ?_
    (ofList_ne_top_of_hom_pos weights ![g 0, g 2, g 1] ![dg 0, dg 2, dg 1]
      (fun j => by fin_cases j <;> simp [hdg_pos])
      (fun j => by fin_cases j <;> simp [hg_hom]))
  intro z hz
  change g 1 * z ∈ Ideal.span {g 0, g 2} at hz
  change z ∈ Ideal.span {g 0, g 2}
  rw [Ideal.mem_span_pair] at hz ⊢
  obtain ⟨u, w, huw⟩ := hz
  have hcw : g 2 * w ∈ Ideal.span {g 0, g 1} := by
    rw [Ideal.mem_span_pair]
    exact ⟨-u, z, by linear_combination -huw⟩
  have hw_mem := h2 w hcw
  rw [Ideal.mem_span_pair] at hw_mem
  obtain ⟨p, q, hpq⟩ := hw_mem
  have hbz : g 1 * (z - g 2 * q) ∈ Ideal.span {g 0} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨u + g 2 * p, by linear_combination -huw - g 2 * hpq⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (h1 (z - g 2 * q) hbz)
  exact ⟨r, q, by linear_combination -hr⟩

private lemma isRegular_perm_hom3 {weights : Fin 3 → ℕ}
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ)
    (hdg_pos : ∀ j, 0 < dg j)
    (hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g))
    (σ : Fin 3 ≃ Fin 3) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn (g ∘ σ)) ∧
      Ideal.ofList (List.ofFn (g ∘ σ)) = Ideal.ofList (List.ofFn g) := by
  have hideal : Ideal.ofList (List.ofFn (g ∘ σ)) = Ideal.ofList (List.ofFn g) := by
    change Ideal.span {r | r ∈ List.ofFn (g ∘ σ)} = Ideal.span {r | r ∈ List.ofFn g}
    congr 1; ext p
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  refine ⟨?_, hideal⟩
  have h012 : (g ∘ σ) = ![g (σ 0), g (σ 1), g (σ 2)] := by
    ext i; fin_cases i <;> rfl
  rw [h012]
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hs01 := isRegular_swap01_hom (weights := weights) g dg hdg_pos hg_hom hreg
  have hs12 := isRegular_swap12_hom (weights := weights) g dg hdg_pos hg_hom hreg
  have hs01_12 := isRegular_swap12_hom (weights := weights) ![g 1, g 0, g 2] ![dg 1, dg 0, dg 2]
    (fun j => by fin_cases j <;> simp [hdg_pos])
    (fun j => by fin_cases j <;> simp [hg_hom]) hs01
  have hs12_01 := isRegular_swap01_hom (weights := weights) ![g 0, g 2, g 1] ![dg 0, dg 2, dg 1]
    (fun j => by fin_cases j <;> simp [hdg_pos])
    (fun j => by fin_cases j <;> simp [hg_hom]) hs12
  have hs_rev := isRegular_swap12_hom (weights := weights) ![g 2, g 0, g 1] ![dg 2, dg 0, dg 1]
    (fun j => by fin_cases j <;> simp [hdg_pos])
    (fun j => by fin_cases j <;> simp [hg_hom]) hs12_01
  generalize h0 : σ 0 = i0
  generalize h1 : σ 1 = i1
  generalize h2 : σ 2 = i2
  rw [h0, h1] at hne01
  rw [h0, h2] at hne02
  rw [h1, h2] at hne12
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne01 hne02 hne12 ⊢
    try exact (hne01 rfl).elim
    try exact (hne02 rfl).elim
    try exact (hne12 rfl).elim
  · simpa [List.ofFn_succ] using hreg
  · simpa [List.ofFn_succ] using hs12
  · simpa [List.ofFn_succ] using hs01
  · simpa [List.ofFn_succ] using hs01_12
  · simpa [List.ofFn_succ] using hs12_01
  · simpa [List.ofFn_succ] using hs_rev

/- --- 2. Quotient Derivation Lift & Rank-1 Splitting (Markl l = 1) --- -/

private noncomputable def liftDerivationToQuotientL {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) ℚ))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hpres : ∀ g ∈ J, ∑ i : Fin n, p i * MvPolynomial.pderiv i g ∈ J) :
    (MvPolynomial (Fin n) ℚ ⧸ J) →ₗ[ℚ] (MvPolynomial (Fin n) ℚ ⧸ J) :=
  (J.restrictScalars ℚ).liftQ
    ((Ideal.Quotient.mkₐ ℚ J).toLinearMap ∘ₗ
      (∑ i : Fin n, LinearMap.mulLeft ℚ (p i) ∘ₗ (MvPolynomial.pderiv i).toLinearMap))
    (by
      intro g hg
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      simpa [LinearMap.sum_apply] using hpres g hg)

private lemma liftDerivationToQuotientL_mk {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) ℚ))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hpres : ∀ g ∈ J, ∑ i : Fin n, p i * MvPolynomial.pderiv i g ∈ J)
    (f : MvPolynomial (Fin n) ℚ) :
    liftDerivationToQuotientL J p hpres (Ideal.Quotient.mk J f) =
      Ideal.Quotient.mk J (∑ i : Fin n, p i * MvPolynomial.pderiv i f) := by
  change (J.restrictScalars ℚ).liftQ _ _ (Submodule.Quotient.mk f) = _
  rw [Submodule.liftQ_apply]
  simp

private noncomputable def liftDerivationToQuotient {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) ℚ))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hpres : ∀ g ∈ J, ∑ i : Fin n, p i * MvPolynomial.pderiv i g ∈ J) :
    Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ J) (MvPolynomial (Fin n) ℚ ⧸ J) :=
  { toLinearMap := liftDerivationToQuotientL J p hpres
    map_one_eq_zero' := by
      change liftDerivationToQuotientL J p hpres (Ideal.Quotient.mk J 1) = 0
      rw [liftDerivationToQuotientL_mk]; simp
    leibniz' := fun a b => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
      change liftDerivationToQuotientL J p hpres (Ideal.Quotient.mk J (f * g)) =
        Ideal.Quotient.mk J f • liftDerivationToQuotientL J p hpres (Ideal.Quotient.mk J g) +
        Ideal.Quotient.mk J g • liftDerivationToQuotientL J p hpres (Ideal.Quotient.mk J f)
      rw [liftDerivationToQuotientL_mk, liftDerivationToQuotientL_mk, liftDerivationToQuotientL_mk]
      simp only [smul_eq_mul, ← map_mul, ← map_add]
      congr 1
      have hs : ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * g) =
          ∑ i : Fin n, (f * (p i * MvPolynomial.pderiv i g) + g * (p i * MvPolynomial.pderiv i f)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] }

private lemma liftDerivationToQuotient_mk {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) ℚ))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hpres : ∀ g ∈ J, ∑ i : Fin n, p i * MvPolynomial.pderiv i g ∈ J)
    (f : MvPolynomial (Fin n) ℚ) :
    liftDerivationToQuotient J p hpres (Ideal.Quotient.mk J f) =
      Ideal.Quotient.mk J (∑ i : Fin n, p i * MvPolynomial.pderiv i f) :=
  liftDerivationToQuotientL_mk J p hpres f

/- Projection π₀ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ setting X 0 ↦ 0, X 1 ↦ X 0, X 2 ↦ X 1 -/
private noncomputable def pi0Hom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]

private noncomputable def iota0Hom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]

private lemma pi0_comp_iota0 (f : MvPolynomial (Fin 2) ℚ) :
    pi0Hom (iota0Hom f) = f := by
  have hcomp : (pi0Hom.comp iota0Hom) = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [pi0Hom, iota0Hom]
  exact AlgHom.congr_fun hcomp f

private lemma sub_iota0_pi0_mem_span_X0 (f : MvPolynomial (Fin 3) ℚ) :
    f - iota0Hom (pi0Hom f) ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom, iota0Hom]
  | add a b iha ihb =>
    have heq : a + b - iota0Hom (pi0Hom (a + b)) =
        (a - iota0Hom (pi0Hom a)) + (b - iota0Hom (pi0Hom b)) := by
      simp only [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ iha ihb
  | mul_X a j ih =>
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h0 : pi0Hom (a * MvPolynomial.X 0) = 0 := by simp [pi0Hom]
      rw [h0, map_zero, sub_zero, Ideal.mem_span_singleton]
      exact ⟨a, mul_comm _ _⟩
    · have h1 : iota0Hom (pi0Hom (a * MvPolynomial.X 1)) = iota0Hom (pi0Hom a) * MvPolynomial.X 1 := by
        simp [pi0Hom, iota0Hom]
      rw [h1]
      have heq : a * MvPolynomial.X 1 - iota0Hom (pi0Hom a) * MvPolynomial.X 1 =
          (a - iota0Hom (pi0Hom a)) * MvPolynomial.X 1 := by ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ ih
    · have h2 : iota0Hom (pi0Hom (a * MvPolynomial.X 2)) = iota0Hom (pi0Hom a) * MvPolynomial.X 2 := by
        simp [pi0Hom, iota0Hom]
      rw [h2]
      have heq : a * MvPolynomial.X 2 - iota0Hom (pi0Hom a) * MvPolynomial.X 2 =
          (a - iota0Hom (pi0Hom a)) * MvPolynomial.X 2 := by ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ ih

private lemma pi0_eq_zero_iff_mem_span_X0 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom f = 0 ↔ f ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
  constructor
  · intro h0
    have hmem := sub_iota0_pi0_mem_span_X0 f
    rwa [h0, map_zero, sub_zero] at hmem
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, rfl⟩ := hmem
    simp [pi0Hom]

private lemma isWeightedHomogeneous_pi0 {weights : Fin 3 → ℕ}
    {f : MvPolynomial (Fin 3) ℚ} {d : ℕ} (hf : f.IsWeightedHomogeneous weights d) :
    (pi0Hom f).IsWeightedHomogeneous ![weights 1, weights 2] d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
  have hwt : Finsupp.weight weights e = d := hf (MvPolynomial.mem_support_iff.mp he)
  rw [weight_eq_sum, Fin.sum_univ_three] at hwt
  dsimp only [pi0Hom]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  by_cases he0 : e 0 = 0
  · have hsupp : ∀ i ∈ e.support, i ≠ 0 := by
      intro i hi h0; subst h0; exact (Finsupp.mem_support_iff.mp hi) he0
    have hprod_eq :
        (∏ i ∈ e.support, (![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 0, MvPolynomial.X 1] i) ^ e i) =
        MvPolynomial.X 0 ^ e 1 * MvPolynomial.X 1 ^ e 2 := by
      have hsub : e.support ⊆ ({1, 2} : Finset (Fin 3)) := by
        intro i hi
        have hne := hsupp i hi
        fin_cases i
        · exact (hne rfl).elim
        · simp
        · simp
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
        rfl
      · intro i _ hi
        have hiz : e i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        rw [hiz, pow_zero]
    rw [hprod_eq]
    have hc : (MvPolynomial.C (f.coeff e) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous ![weights 1, weights 2] 0 :=
      MvPolynomial.isWeightedHomogeneous_C _ _
    have hx1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ e 1).IsWeightedHomogeneous ![weights 1, weights 2]
        (e 1 * weights 1) := by
      simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![weights 1, weights 2] 0).pow (e 1)
    have hx2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ e 2).IsWeightedHomogeneous ![weights 1, weights 2]
        (e 2 * weights 2) := by
      simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![weights 1, weights 2] 1).pow (e 2)
    have hd_eq : 0 + (e 1 * weights 1 + e 2 * weights 2) = d := by
      rw [he0, zero_mul, zero_add] at hwt
      omega
    simpa [hd_eq] using hc.mul (hx1.mul hx2)
  · have hmem0 : (0 : Fin 3) ∈ e.support := Finsupp.mem_support_iff.mpr he0
    have hprod_z :
        (∏ i ∈ e.support, (![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 0, MvPolynomial.X 1] i) ^ e i) = 0 := by
      refine Finset.prod_eq_zero hmem0 ?_
      simp [zero_pow he0]
    rw [hprod_z, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

private lemma pi0_pderiv1 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom (MvPolynomial.pderiv 1 f) = MvPolynomial.pderiv 0 (pi0Hom f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    fin_cases j <;> simp [pi0Hom]

private lemma pi0_pderiv2 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom (MvPolynomial.pderiv 2 f) = MvPolynomial.pderiv 1 (pi0Hom f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    fin_cases j <;> simp [pi0Hom]

private lemma isRegular_pi0_pair {weights : Fin 3 → ℕ}
    (h0 h1 : MvPolynomial (Fin 3) ℚ) (dh0 dh1 : ℕ)
    (hdh0 : 0 < dh0) (hdh1 : 0 < dh1)
    (hh0 : h0.IsWeightedHomogeneous weights dh0)
    (hh1 : h1.IsWeightedHomogeneous weights dh1)
    (_hw0 : 0 < weights 0)
    (hreg3 : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn ![MvPolynomial.X 0, h0, h1])) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn ![pi0Hom h0, pi0Hom h1]) := by
  obtain ⟨_, hr1, hr2⟩ := regular3_unpack ![MvPolynomial.X 0, h0, h1] hreg3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr1 hr2
  have hpi0_h0_ne : pi0Hom h0 ≠ 0 := by
    intro hz
    have hmem0 : h0 ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} :=
      (pi0_eq_zero_iff_mem_span_X0 h0).mp hz
    have h1mem : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} :=
      hr1 1 (by simpa using hmem0)
    rw [Ideal.mem_span_singleton] at h1mem
    obtain ⟨q, hq⟩ := h1mem
    have hc := congrArg MvPolynomial.constantCoeff hq
    simp at hc
  refine regular2_pack ![pi0Hom h0, pi0Hom h1] ?_ ?_
    (ofList_ne_top_of_hom_pos ![weights 1, weights 2] ![pi0Hom h0, pi0Hom h1] ![dh0, dh1]
      (fun j => by fin_cases j <;> simp [hdh0, hdh1])
      (fun j => by
        fin_cases j
        · simpa using isWeightedHomogeneous_pi0 hh0
        · simpa using isWeightedHomogeneous_pi0 hh1))
  · intro u hu
    exact (mul_eq_zero.mp hu).resolve_left hpi0_h0_ne
  · intro u hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu ⊢
    rw [Ideal.mem_span_singleton] at hu ⊢
    obtain ⟨v, hv⟩ := hu
    have hdiff : h1 * iota0Hom u - h0 * iota0Hom v ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
      rw [← pi0_eq_zero_iff_mem_span_X0]
      simp only [map_sub, map_mul, pi0_comp_iota0]
      linear_combination hv
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨a, ha⟩ := hdiff
    have hmem2 : h1 * iota0Hom u ∈ Ideal.span {MvPolynomial.X (0 : Fin 3), h0} := by
      rw [Ideal.mem_span_pair]
      exact ⟨a, iota0Hom v, by linear_combination -ha⟩
    have hiota_mem := hr2 (iota0Hom u) hmem2
    rw [Ideal.mem_span_pair] at hiota_mem
    obtain ⟨a', b', hab'⟩ := hiota_mem
    have hpi := congrArg pi0Hom hab'
    simp only [map_add, map_mul, pi0_comp_iota0] at hpi
    have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
    rw [hX0, mul_zero, zero_add] at hpi
    exact ⟨pi0Hom b', by linear_combination -hpi⟩

private lemma pderiv_eq_zero_iff_no_var {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0 := by
  constructor
  · intro hp m hm
    by_contra hmi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', hji]
    have hcoeff := congrArg (fun q => MvPolynomial.coeff m' q) hp
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have : p.coeff m = 0 := by
      have : p.coeff m * ((m' i : ℕ) + 1 : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (m' i)))
    exact hm this
  · intro h
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hzero : p.coeff (m + Finsupp.single i 1) = 0
    · simp [hzero]
    · exfalso
      have hmi := h (m + Finsupp.single i 1) hzero
      simp at hmi

private lemma isWeightedHomogeneous_pderiv_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hlt : d < weights i) :
    MvPolynomial.pderiv i p = 0 := by
  rw [pderiv_eq_zero_iff_no_var]
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m i * weights i ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (f := fun j => m j * weights j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra hne
  have : 1 ≤ m i := Nat.pos_of_ne_zero hne
  nlinarith

private lemma isWeightedHomogeneous_pderiv_ge {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hle : weights i ≤ d) :
    (MvPolynomial.pderiv i p).IsWeightedHomogeneous weights (d - weights i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by simp [h0] at hm
  have hwt := hp hne
  rw [map_add, weight_single, one_mul] at hwt
  omega

private lemma isWeightedHomogeneous_lift_deriv {n : ℕ} (weights : Fin n → ℕ) (drop : ℕ)
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, (weights i < drop ∧ p i = 0) ∨
      (drop ≤ weights i ∧ (p i).IsWeightedHomogeneous weights (weights i - drop)))
    {h : MvPolynomial (Fin n) ℚ} {d : ℕ} (hh : h.IsWeightedHomogeneous weights d) :
    (d < drop → ∑ i : Fin n, p i * MvPolynomial.pderiv i h = 0) ∧
    (drop ≤ d → (∑ i : Fin n, p i * MvPolynomial.pderiv i h).IsWeightedHomogeneous weights (d - drop)) := by
  constructor
  · intro hlt
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, _⟩
    · simp [hp0]
    · rw [isWeightedHomogeneous_pderiv_lt weights hh i (by omega), mul_zero]
  · intro hle
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, hphom⟩
    · rw [hp0, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    · by_cases hdw : d < weights i
      · rw [isWeightedHomogeneous_pderiv_lt weights hh i hdw, mul_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      · have hpd := isWeightedHomogeneous_pderiv_ge weights hh i (Nat.le_of_not_lt hdw)
        have hmul := hphom.mul hpd
        have heq : (weights i - drop) + (d - weights i) = d - drop := by omega
        simpa [heq] using hmul

private lemma mem_ideal_of_lift_deriv_rank2
    (hRank2 : ∀ (w2 : Fin 2 → ℕ), w2 0 ≤ w2 1 →
      ∀ (rels2 : Fin 2 → MvPolynomial (Fin 2) ℚ),
      (∀ i, 0 < w2 i) →
      (∀ i, ∃ d : ℕ, 0 < d ∧ (rels2 i).IsWeightedHomogeneous w2 d) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn rels2) →
      ∀ (dr : ℕ), 0 < dr →
      ∀ D2 : Derivation ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn rels2))
        (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn rels2)),
      (∀ (degree : ℕ) (q : MvPolynomial (Fin 2) ℚ),
        q.IsWeightedHomogeneous w2 degree →
        (degree < dr → D2 (Ideal.Quotient.mk _ q) = 0) ∧
        (dr ≤ degree → ∃ r : MvPolynomial (Fin 2) ℚ,
          r.IsWeightedHomogeneous w2 (degree - dr) ∧
          D2 (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ r)) →
      D2 = 0)
    (w2 : Fin 2 → ℕ) (hw2_le : w2 0 ≤ w2 1) (hw2_pos : ∀ i, 0 < w2 i)
    (rels2 : Fin 2 → MvPolynomial (Fin 2) ℚ)
    (hrels2_hom : ∀ i, ∃ d : ℕ, 0 < d ∧ (rels2 i).IsWeightedHomogeneous w2 d)
    (hreg2 : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn rels2))
    (dr : ℕ) (hdr_pos : 0 < dr)
    (pbar : Fin 2 → MvPolynomial (Fin 2) ℚ)
    (hpbar_hom : ∀ i : Fin 2,
      (w2 i < dr ∧ pbar i = 0) ∨ (dr ≤ w2 i ∧ (pbar i).IsWeightedHomogeneous w2 (w2 i - dr)))
    (hpres_gen : ∀ l : Fin 2,
      pbar 0 * MvPolynomial.pderiv 0 (rels2 l) + pbar 1 * MvPolynomial.pderiv 1 (rels2 l) ∈
        Ideal.ofList (List.ofFn rels2)) :
    ∀ i : Fin 2, pbar i ∈ Ideal.ofList (List.ofFn rels2) := by
  let J2 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.ofList (List.ofFn rels2)
  have hpres_J2 : ∀ f ∈ J2, ∑ i : Fin 2, pbar i * MvPolynomial.pderiv i f ∈ J2 := by
    intro f hf
    change f ∈ Ideal.span {u | u ∈ List.ofFn rels2} at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hx
      obtain ⟨l, rfl⟩ := hx
      rw [Fin.sum_univ_two]
      exact hpres_gen l
    · simp
    · intro a b _ _ iha ihb
      have heq : ∑ i : Fin 2, pbar i * MvPolynomial.pderiv i (a + b) =
          (∑ i : Fin 2, pbar i * MvPolynomial.pderiv i a) +
            (∑ i : Fin 2, pbar i * MvPolynomial.pderiv i b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_add, mul_add]
      rw [heq]
      exact J2.add_mem iha ihb
    · intro c a ha iha
      have heq : ∑ i : Fin 2, pbar i * MvPolynomial.pderiv i (c • a) =
          c * (∑ i : Fin 2, pbar i * MvPolynomial.pderiv i a) +
            a * (∑ i : Fin 2, pbar i * MvPolynomial.pderiv i c) := by
        simp only [smul_eq_mul]
        have hs : ∑ i : Fin 2, pbar i * MvPolynomial.pderiv i (c * a) =
            ∑ i : Fin 2, (c * (pbar i * MvPolynomial.pderiv i a) +
              a * (pbar i * MvPolynomial.pderiv i c)) := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [heq]
      exact J2.add_mem (J2.mul_mem_left c iha) (J2.mul_mem_right _ ha)
  let D2 := liftDerivationToQuotient J2 pbar hpres_J2
  have hD2_zero : D2 = 0 := by
    refine hRank2 w2 hw2_le rels2 hw2_pos hrels2_hom hreg2 dr hdr_pos D2 ?_
    intro degree q hq
    have hlift := isWeightedHomogeneous_lift_deriv w2 dr pbar hpbar_hom hq
    constructor
    · intro hlt
      rw [liftDerivationToQuotient_mk, hlift.1 hlt, map_zero]
    · intro hle
      exact ⟨∑ i : Fin 2, pbar i * MvPolynomial.pderiv i q, hlift.2 hle,
        liftDerivationToQuotient_mk J2 pbar hpres_J2 q⟩
  intro i
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hXi : D2 (Ideal.Quotient.mk J2 (MvPolynomial.X i)) = 0 := by simp [hD2_zero]
  rw [liftDerivationToQuotient_mk, Finset.sum_eq_single i] at hXi
  · simpa using hXi
  · intro j _ hji; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hji)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Rank-1 splitting (Markl `l = 1`): if `D (project (X 0)) = 0` and some relation `relations j₀`
involves only `X 0`, then `p 1, p 2 ∈ I` (so `D = 0`). -/
private lemma halperin_rank_three_of_rel_in_X0
    (hRank2 : ∀ (w2 : Fin 2 → ℕ), w2 0 ≤ w2 1 →
      ∀ (rels2 : Fin 2 → MvPolynomial (Fin 2) ℚ),
      (∀ i, 0 < w2 i) →
      (∀ i, ∃ d : ℕ, 0 < d ∧ (rels2 i).IsWeightedHomogeneous w2 d) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn rels2) →
      ∀ (dr : ℕ), 0 < dr →
      ∀ D2 : Derivation ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn rels2))
        (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList (List.ofFn rels2)),
      (∀ (degree : ℕ) (q : MvPolynomial (Fin 2) ℚ),
        q.IsWeightedHomogeneous w2 degree →
        (degree < dr → D2 (Ideal.Quotient.mk _ q) = 0) ∧
        (dr ≤ degree → ∃ r : MvPolynomial (Fin 2) ℚ,
          r.IsWeightedHomogeneous w2 (degree - dr) ∧
          D2 (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ r)) →
      D2 = 0)
    (weights : Fin 3 → ℕ) (_h01 : weights 0 ≤ weights 1) (h12 : weights 1 ≤ weights 2)
    (hw : ∀ i, 0 < weights i)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ) (degs : Fin 3 → ℕ)
    (hdeg_pos : ∀ j, 0 < degs j)
    (hrel_hom : ∀ j, (relations j).IsWeightedHomogeneous weights (degs j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop)
    (p1 p2 : MvPolynomial (Fin 3) ℚ)
    (hp1_hom : (weights 1 < drop ∧ p1 = 0) ∨
      (drop ≤ weights 1 ∧ p1.IsWeightedHomogeneous weights (weights 1 - drop)))
    (hp2_hom : (weights 2 < drop ∧ p2 = 0) ∨
      (drop ≤ weights 2 ∧ p2.IsWeightedHomogeneous weights (weights 2 - drop)))
    (hpres : ∀ j : Fin 3,
      p1 * MvPolynomial.pderiv 1 (relations j) + p2 * MvPolynomial.pderiv 2 (relations j) ∈
        Ideal.ofList (List.ofFn relations))
    (j0 : Fin 3)
    (hj0_only0 : ∀ e : Fin 3 →₀ ℕ, (relations j0).coeff e ≠ 0 → e 1 = 0 ∧ e 2 = 0) :
    p1 ∈ Ideal.ofList (List.ofFn relations) ∧ p2 ∈ Ideal.ofList (List.ofFn relations) := by
  -- Permute j0 to index 2
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap j0 2
  have hσ2 : σ 2 = j0 := Equiv.swap_apply_right j0 2
  obtain ⟨hreg', hideal'⟩ := isRegular_perm_hom3 relations degs hdeg_pos hrel_hom hreg σ
  let g := relations ∘ σ
  let dg := degs ∘ σ
  have hg_pos : ∀ j, 0 < dg j := fun j => hdeg_pos (σ j)
  have hg_hom : ∀ j, (g j).IsWeightedHomogeneous weights (dg j) := fun j => hrel_hom (σ j)
  have hg2_eq : g 2 = relations j0 := by simp [g, hσ2]
  -- Show g 2 = C a0 * X 0 ^ r with a0 ≠ 0 and 1 ≤ r
  obtain ⟨hr0, hr1, hr2⟩ := regular3_unpack g hreg'
  have hg2_ne : g 2 ≠ 0 := by
    intro hz
    have h1mem : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span {g 0, g 1} :=
      hr2 1 (by simp [hz])
    rw [Ideal.mem_span_pair] at h1mem
    obtain ⟨u, v, huv⟩ := h1mem
    have hc := congrArg MvPolynomial.constantCoeff huv
    have hc0 : MvPolynomial.constantCoeff (g 0) = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      exact coeff_zero_of_isWeightedHomogeneous_pos weights (hg_hom 0) (hg_pos 0)
    have hc1 : MvPolynomial.constantCoeff (g 1) = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      exact coeff_zero_of_isWeightedHomogeneous_pos weights (hg_hom 1) (hg_pos 1)
    simp [hc0, hc1] at hc
  have hex_e : ∃ e : Fin 3 →₀ ℕ, (g 2).coeff e ≠ 0 := by
    by_contra hall; push Not at hall; apply hg2_ne; ext e; exact hall e
  obtain ⟨er, her⟩ := hex_e
  have her12 : er 1 = 0 ∧ er 2 = 0 := hj0_only0 er (hg2_eq ▸ her)
  let r : ℕ := er 0
  let a0 : ℚ := (g 2).coeff er
  have ha0_ne : a0 ≠ 0 := her
  have hr_wt : r * weights 0 = dg 2 := by
    have hwt := hg_hom 2 her
    rw [weight_eq_sum, Fin.sum_univ_three, her12.1, her12.2, zero_mul, zero_mul, add_zero, add_zero] at hwt
    exact hwt
  have hr_pos : 1 ≤ r := by
    have := hg_pos 2
    by_contra hle; have hr0' : r = 0 := by omega
    rw [hr0', zero_mul] at hr_wt; omega
  have hg2_mono : g 2 = MvPolynomial.C a0 * MvPolynomial.X 0 ^ r := by
    ext e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    by_cases hme : e = Finsupp.single 0 r
    · subst hme
      have her_eq : er = Finsupp.single 0 r := by
        ext k; fin_cases k <;> simp [r, her12.1, her12.2]
      rw [if_pos rfl, mul_one, ← her_eq]
    · rw [if_neg (Ne.symm hme), mul_zero]
      by_contra hne
      have he12 := hj0_only0 e (hg2_eq ▸ hne)
      have hwt := hg_hom 2 hne
      rw [weight_eq_sum, Fin.sum_univ_three, he12.1, he12.2, zero_mul, zero_mul, add_zero, add_zero] at hwt
      have he0 : e 0 = r := Nat.eq_of_mul_eq_mul_right (hw 0) (hwt.trans hr_wt.symm)
      apply hme; ext k; fin_cases k <;> simp [he0, he12.1, he12.2]
  -- X 0 is regular mod span {g 0, g 1}
  have hX0_reg : ∀ x : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.X 0 * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1} := by
    intro x hx
    apply hr2
    rw [hg2_mono]
    have hpow : MvPolynomial.X (0 : Fin 3) ^ r * x =
        MvPolynomial.X 0 ^ (r - 1) * (MvPolynomial.X 0 * x) := by
      calc MvPolynomial.X (0 : Fin 3) ^ r * x
          = (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 0 ^ 1) * x := by
              rw [← pow_add, Nat.sub_add_cancel hr_pos]
        _ = MvPolynomial.X 0 ^ (r - 1) * (MvPolynomial.X 0 * x) := by simp [mul_assoc]
    have hmul : MvPolynomial.C a0 * MvPolynomial.X 0 ^ r * x =
        MvPolynomial.C a0 * (MvPolynomial.X 0 ^ r * x) := by ring
    rw [hmul, hpow]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx)
  have hX0_pow_reg : ∀ (k : ℕ) (x : MvPolynomial (Fin 3) ℚ),
      MvPolynomial.X 0 ^ k * x ∈ Ideal.span {g 0, g 1} → x ∈ Ideal.span {g 0, g 1} := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      apply ih
      apply hX0_reg
      have : MvPolynomial.X (0 : Fin 3) * (MvPolynomial.X 0 ^ k * x) = MvPolynomial.X 0 ^ (k + 1) * x := by
        rw [pow_succ']; ring
      rwa [this]
  -- [X 0, g 0, g 1] is regular, so ![pi0Hom (g 0), pi0Hom (g 1)] is regular in Fin 2!
  have hreg_Xg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn ![MvPolynomial.X 0, g 0, g 1]) := by
    have h1 : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
        (List.ofFn ![g 0, g 1, MvPolynomial.X 0]) := regular3_pack _ hr0 hr1 hX0_reg
      (ofList_ne_top_of_hom_pos weights ![g 0, g 1, MvPolynomial.X 0] ![dg 0, dg 1, weights 0]
        (fun j => by fin_cases j <;> simp [hg_pos, hw])
        (fun j => by
          fin_cases j
          · simpa using hg_hom 0
          · simpa using hg_hom 1
          · simpa using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0))
    have h2 := isRegular_swap12_hom (weights := weights) ![g 0, g 1, MvPolynomial.X 0] ![dg 0, dg 1, weights 0]
      (fun j => by fin_cases j <;> simp [hg_pos, hw])
      (fun j => by
        fin_cases j
        · simpa using hg_hom 0
        · simpa using hg_hom 1
        · simpa using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0) h1
    exact isRegular_swap01_hom (weights := weights) ![g 0, MvPolynomial.X 0, g 1] ![dg 0, weights 0, dg 1]
      (fun j => by fin_cases j <;> simp [hg_pos, hw])
      (fun j => by
        fin_cases j
        · simpa using hg_hom 0
        · simpa using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
        · simpa using hg_hom 1) h2
  have hreg2 : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn ![pi0Hom (g 0), pi0Hom (g 1)]) :=
    isRegular_pi0_pair (g 0) (g 1) (dg 0) (dg 1) (hg_pos 0) (hg_pos 1)
      (hg_hom 0) (hg_hom 1) (hw 0) hreg_Xg
  have hI_range : Ideal.ofList (List.ofFn relations) = Ideal.span (Set.range g) := by
    rw [← hideal']
    change Ideal.span {u | u ∈ List.ofFn g} = Ideal.span (Set.range g)
    congr 1; ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun h => List.mem_ofFn.mp h, fun ⟨j, hj⟩ => List.mem_ofFn.mpr ⟨j, hj⟩⟩
  have hI_eq : Ideal.ofList (List.ofFn relations) = Ideal.span {g 0, g 1, g 2} := by
    rw [← hideal']
    change Ideal.span {u | u ∈ List.ofFn g} = Ideal.span {g 0, g 1, g 2}
    congr 1; ext u; simp [List.ofFn_succ]
  -- Induction on k ≤ r: p1, p2 ∈ span {g 0, g 1} + X 0 ^ k * (homogeneous remainder)
  have hind : ∀ k : ℕ, k ≤ r →
      ∃ (q1 q2 p1k p2k : MvPolynomial (Fin 3) ℚ),
        q1 ∈ Ideal.span {g 0, g 1} ∧ q2 ∈ Ideal.span {g 0, g 1} ∧
        p1 = q1 + MvPolynomial.X 0 ^ k * p1k ∧
        p2 = q2 + MvPolynomial.X 0 ^ k * p2k ∧
        ((weights 1 < drop + k * weights 0 ∧ p1k = 0) ∨
          (drop + k * weights 0 ≤ weights 1 ∧
            p1k.IsWeightedHomogeneous weights (weights 1 - (drop + k * weights 0)))) ∧
        ((weights 2 < drop + k * weights 0 ∧ p2k = 0) ∨
          (drop + k * weights 0 ≤ weights 2 ∧
            p2k.IsWeightedHomogeneous weights (weights 2 - (drop + k * weights 0)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, 0, p1, p2, Ideal.zero_mem _, Ideal.zero_mem _, by simp, by simp, ?_, ?_⟩
      · simpa using hp1_hom
      · simpa using hp2_hom
    | succ k ih =>
      intro hkr
      obtain ⟨q1, q2, p1k, p2k, hq1, hq2, hp1_eq, hp2_eq, hp1k_hom, hp2k_hom⟩ :=
        ih (Nat.le_of_succ_le hkr)
      let dr := drop + k * weights 0
      have hdr_pos : 0 < dr := by dsimp only [dr]; omega
      let rels2 : Fin 2 → MvPolynomial (Fin 2) ℚ := ![pi0Hom (g 0), pi0Hom (g 1)]
      let J2 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.ofList (List.ofFn rels2)
      have hJ2_eq : J2 = Ideal.span {pi0Hom (g 0), pi0Hom (g 1)} := by
        change Ideal.span {u | u ∈ List.ofFn rels2} = _
        congr 1; ext u; simp [rels2, List.ofFn_succ]
      have hpres_k : ∀ l : Fin 2,
          pi0Hom p1k * MvPolynomial.pderiv 0 (rels2 l) +
            pi0Hom p2k * MvPolynomial.pderiv 1 (rels2 l) ∈ J2 := by
        intro l
        let idx3 : Fin 3 := if l = 0 then 0 else 1
        have hrel_g : g idx3 = relations (σ idx3) := rfl
        have hmem_I : p1 * MvPolynomial.pderiv 1 (g idx3) + p2 * MvPolynomial.pderiv 2 (g idx3) ∈
            Ideal.span (Set.range g) := by
          rw [← hI_range, hrel_g]
          exact hpres (σ idx3)
        rw [hp1_eq, hp2_eq] at hmem_I
        have hq_part : q1 * MvPolynomial.pderiv 1 (g idx3) + q2 * MvPolynomial.pderiv 2 (g idx3) ∈
            Ideal.span (Set.range g) := by
          have hsub : Ideal.span {g 0, g 1} ≤ Ideal.span (Set.range g) := by
            refine Ideal.span_mono fun x hx => ?_
            rcases hx with rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hsub hq1))
            (Ideal.mul_mem_right _ _ (hsub hq2))
        let w := p1k * MvPolynomial.pderiv 1 (g idx3) + p2k * MvPolynomial.pderiv 2 (g idx3)
        have hrem_mem : MvPolynomial.X 0 ^ k * w ∈ Ideal.span (Set.range g) := by
          have heq : MvPolynomial.X 0 ^ k * w =
              ((q1 + MvPolynomial.X 0 ^ k * p1k) * MvPolynomial.pderiv 1 (g idx3) +
                (q2 + MvPolynomial.X 0 ^ k * p2k) * MvPolynomial.pderiv 2 (g idx3)) -
              (q1 * MvPolynomial.pderiv 1 (g idx3) + q2 * MvPolynomial.pderiv 2 (g idx3)) := by
            dsimp only [w]; ring
          rw [heq]
          exact Ideal.sub_mem _ hmem_I hq_part
        rw [Ideal.mem_span_range_iff_exists_fun] at hrem_mem
        obtain ⟨c, hc⟩ := hrem_mem
        rw [Fin.sum_univ_three, hg2_mono] at hc
        have hpow_split : c 2 * (MvPolynomial.C a0 * MvPolynomial.X 0 ^ r) =
            MvPolynomial.X 0 ^ k * (c 2 * MvPolynomial.C a0 * MvPolynomial.X 0 ^ (r - k)) := by
          have hkr_le : k ≤ r := Nat.le_of_succ_le hkr
          calc c 2 * (MvPolynomial.C a0 * MvPolynomial.X (0 : Fin 3) ^ r)
              = c 2 * MvPolynomial.C a0 * (MvPolynomial.X 0 ^ k * MvPolynomial.X 0 ^ (r - k)) := by
                  rw [← pow_add, Nat.add_sub_of_le hkr_le]; ring
            _ = MvPolynomial.X 0 ^ k * (c 2 * MvPolynomial.C a0 * MvPolynomial.X 0 ^ (r - k)) := by ring
        have hw_cancel : w - c 2 * MvPolynomial.C a0 * MvPolynomial.X 0 ^ (r - k) ∈
            Ideal.span {g 0, g 1} := by
          apply hX0_pow_reg k
          rw [Ideal.mem_span_pair]
          exact ⟨c 0, c 1, by linear_combination hc - hpow_split⟩
        rw [Ideal.mem_span_pair] at hw_cancel
        obtain ⟨b0, b1, hb01⟩ := hw_cancel
        have hpi := congrArg pi0Hom hb01
        simp only [map_sub, map_add, map_mul, map_pow] at hpi
        have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
        have hrk_ne : r - k ≠ 0 := by omega
        rw [hX0, zero_pow hrk_ne, mul_zero, sub_zero] at hpi
        dsimp only [w] at hpi
        rw [map_add, map_mul, map_mul, pi0_pderiv1, pi0_pderiv2] at hpi
        rw [hJ2_eq, Ideal.mem_span_pair]
        have hl_eq : rels2 l = pi0Hom (g idx3) := by fin_cases l <;> rfl
        rw [hl_eq]
        exact ⟨pi0Hom b0, pi0Hom b1, hpi⟩
      let pbar : Fin 2 → MvPolynomial (Fin 2) ℚ := ![pi0Hom p1k, pi0Hom p2k]
      let w2 : Fin 2 → ℕ := ![weights 1, weights 2]
      have hpbar_hom : ∀ i : Fin 2,
          (w2 i < dr ∧ pbar i = 0) ∨
            (dr ≤ w2 i ∧ (pbar i).IsWeightedHomogeneous w2 (w2 i - dr)) := by
        intro i
        fin_cases i
        · rcases hp1k_hom with ⟨hlt, hz⟩ | ⟨hle, hhom⟩
          · exact Or.inl ⟨hlt, by simp [pbar, hz]⟩
          · exact Or.inr ⟨hle, by simpa [pbar, w2] using isWeightedHomogeneous_pi0 hhom⟩
        · rcases hp2k_hom with ⟨hlt, hz⟩ | ⟨hle, hhom⟩
          · exact Or.inl ⟨hlt, by simp [pbar, hz]⟩
          · exact Or.inr ⟨hle, by simpa [pbar, w2] using isWeightedHomogeneous_pi0 hhom⟩
      have hpbar_in_J2 : ∀ i : Fin 2, pbar i ∈ J2 :=
        mem_ideal_of_lift_deriv_rank2 hRank2 w2 h12
          (fun i => by fin_cases i <;> simp [w2, hw])
          rels2
          (fun i => by
            fin_cases i
            · exact ⟨dg 0, hg_pos 0, isWeightedHomogeneous_pi0 (hg_hom 0)⟩
            · exact ⟨dg 1, hg_pos 1, isWeightedHomogeneous_pi0 (hg_hom 1)⟩)
          hreg2 dr hdr_pos pbar hpbar_hom hpres_k
      -- Helper to split pik ∈ span {g 0, g 1} + (X 0) homogeneously
      have hsplit_hom : ∀ (pik : MvPolynomial (Fin 3) ℚ) (wi : ℕ),
          ((wi < dr ∧ pik = 0) ∨ (dr ≤ wi ∧ pik.IsWeightedHomogeneous weights (wi - dr))) →
          pi0Hom pik ∈ J2 →
          ∃ (ui p_next : MvPolynomial (Fin 3) ℚ),
            ui ∈ Ideal.span {g 0, g 1} ∧
            pik = ui + MvPolynomial.X 0 * p_next ∧
            ((wi < drop + (k + 1) * weights 0 ∧ p_next = 0) ∨
              (drop + (k + 1) * weights 0 ≤ wi ∧
                p_next.IsWeightedHomogeneous weights (wi - (drop + (k + 1) * weights 0)))) := by
        intro pik wi hpik_h hpi_mem
        have hmul_succ : (k + 1) * weights 0 = k * weights 0 + weights 0 := Nat.succ_mul k (weights 0)
        rcases hpik_h with ⟨hlt, rfl⟩ | ⟨hle_dr, hpik_hom⟩
        · exact ⟨0, 0, Ideal.zero_mem _, by simp, Or.inl ⟨by dsimp only [dr] at hlt; rw [hmul_succ]; omega, rfl⟩⟩
        · rw [hJ2_eq, Ideal.mem_span_pair] at hpi_mem
          obtain ⟨u0, u1, hu01⟩ := hpi_mem
          have hsub_X0 : pik - (iota0Hom u0 * g 0 + iota0Hom u1 * g 1) ∈
              Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
            rw [← pi0_eq_zero_iff_mem_span_X0]
            simp only [map_sub, map_add, map_mul, pi0_comp_iota0, hu01, sub_self]
          rw [Ideal.mem_span_singleton] at hsub_X0
          obtain ⟨p_raw, hp_raw⟩ := hsub_X0
          have hpik_raw : pik = iota0Hom u0 * g 0 + iota0Hom u1 * g 1 + MvPolynomial.X 0 * p_raw := by
            linear_combination hp_raw
          let deg_cur := wi - dr
          have hc := congrArg (MvPolynomial.weightedHomogeneousComponent weights deg_cur) hpik_raw
          rw [hpik_hom.weightedHomogeneousComponent_same, map_add, map_add] at hc
          let u_part := MvPolynomial.weightedHomogeneousComponent weights deg_cur (iota0Hom u0 * g 0) +
            MvPolynomial.weightedHomogeneousComponent weights deg_cur (iota0Hom u1 * g 1)
          have hu_in : u_part ∈ Ideal.span {g 0, g 1} := by
            dsimp only [u_part]
            refine Ideal.add_mem _ ?_ ?_
            · by_cases h0 : deg_cur < dg 0
              · rw [(weightedHomogeneousComponent_mul_of_hom weights _ (g 0) (hg_hom 0) deg_cur).1 h0]
                exact Ideal.zero_mem _
              · rw [(weightedHomogeneousComponent_mul_of_hom weights _ (g 0) (hg_hom 0) deg_cur).2
                  (Nat.le_of_not_lt h0)]
                exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
            · by_cases h1 : deg_cur < dg 1
              · rw [(weightedHomogeneousComponent_mul_of_hom weights _ (g 1) (hg_hom 1) deg_cur).1 h1]
                exact Ideal.zero_mem _
              · rw [(weightedHomogeneousComponent_mul_of_hom weights _ (g 1) (hg_hom 1) deg_cur).2
                  (Nat.le_of_not_lt h1)]
                exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
          have hX0_hom : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous
              weights (weights 0) := MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
          by_cases hlt_next : deg_cur < weights 0
          · rw [mul_comm (MvPolynomial.X 0) p_raw,
              (weightedHomogeneousComponent_mul_of_hom weights p_raw _ hX0_hom deg_cur).1 hlt_next,
              add_zero] at hc
            exact ⟨u_part, 0, hu_in, by rw [hc]; simp [u_part],
              Or.inl ⟨by dsimp only [deg_cur, dr] at hlt_next; rw [hmul_succ]; omega, rfl⟩⟩
          · have hge_next := Nat.le_of_not_lt hlt_next
            let p_next := MvPolynomial.weightedHomogeneousComponent weights (deg_cur - weights 0) p_raw
            rw [mul_comm (MvPolynomial.X 0) p_raw,
              (weightedHomogeneousComponent_mul_of_hom weights p_raw _ hX0_hom deg_cur).2 hge_next] at hc
            refine ⟨u_part, p_next, hu_in, by rw [hc]; dsimp only [u_part, p_next]; ring, Or.inr ⟨?_, ?_⟩⟩
            · dsimp only [deg_cur, dr] at hge_next; rw [hmul_succ]; omega
            · have heq_deg : deg_cur - weights 0 = wi - (drop + (k + 1) * weights 0) := by
                dsimp only [deg_cur, dr]; rw [hmul_succ]; omega
              rw [← heq_deg]
              exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ p_raw
      obtain ⟨u1, p1_next, hu1, hp1_sp, hp1_nhom⟩ := hsplit_hom p1k (weights 1) hp1k_hom (hpbar_in_J2 0)
      obtain ⟨u2, p2_next, hu2, hp2_sp, hp2_nhom⟩ := hsplit_hom p2k (weights 2) hp2k_hom (hpbar_in_J2 1)
      refine ⟨q1 + MvPolynomial.X 0 ^ k * u1, q2 + MvPolynomial.X 0 ^ k * u2, p1_next, p2_next,
        Ideal.add_mem _ hq1 (Ideal.mul_mem_left _ _ hu1),
        Ideal.add_mem _ hq2 (Ideal.mul_mem_left _ _ hu2),
        by rw [hp1_eq, hp1_sp, pow_succ]; ring,
        by rw [hp2_eq, hp2_sp, pow_succ]; ring,
        hp1_nhom, hp2_nhom⟩
  obtain ⟨q1, q2, p1r, p2r, hq1, hq2, hp1_r, hp2_r, _, _⟩ := hind r le_rfl
  rw [hI_eq]
  have hsub01 : Ideal.span {g 0, g 1} ≤ Ideal.span {g 0, g 1, g 2} := by
    refine Ideal.span_mono fun x hx => ?_
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hXr_mem : MvPolynomial.X 0 ^ r ∈ Ideal.span {g 0, g 1, g 2} := by
    have hg2_in : g 2 ∈ Ideal.span {g 0, g 1, g 2} := Ideal.subset_span (Or.inr (Or.inr rfl))
    have heq_Xr : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ r = MvPolynomial.C a0⁻¹ * g 2 := by
      rw [hg2_mono, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha0_ne, MvPolynomial.C_1, one_mul]
    rw [heq_Xr]
    exact Ideal.mul_mem_left _ _ hg2_in
  exact ⟨by rw [hp1_r]; exact Ideal.add_mem _ (hsub01 hq1) (Ideal.mul_mem_right _ _ hXr_mem),
    by rw [hp2_r]; exact Ideal.add_mem _ (hsub01 hq2) (Ideal.mul_mem_right _ _ hXr_mem)⟩


end HalperinCaseB1

private def CaseBCoreProp : Prop :=
  ∀ (weights : Fin 3 → ℕ),
    0 < weights 0 → weights 0 < weights 1 → weights 1 < weights 2 →
    ∀ (drop m : ℕ), 0 < drop → drop ≤ weights 1 → 1 ≤ m → m * weights 0 = weights 1 - drop →
    ∀ (r2 : MvPolynomial (Fin 3) ℚ),
      r2 ≠ 0 →
      r2.IsWeightedHomogeneous weights (weights 2 - drop) →
      (∀ e : Fin 3 →₀ ℕ, r2.coeff e ≠ 0 → e 2 = 0 ∧ e 0 < m) →
    ∀ (f : Fin 3 → MvPolynomial (Fin 3) ℚ) (df : Fin 3 → ℕ),
      0 < df 0 → df 0 ≤ df 1 → df 1 ≤ df 2 →
      (∀ j : Fin 3, (f j).IsWeightedHomogeneous weights (df j)) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn f) →
      (∀ j : Fin 3, ¬ (∀ e : Fin 3 →₀ ℕ, (f j).coeff e ≠ 0 → e 1 = 0 ∧ e 2 = 0)) →
      (∀ j : Fin 3,
        MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (f j) + r2 * MvPolynomial.pderiv 2 (f j) ∈
          Ideal.ofList (List.ofFn f)) →
      False

namespace HalperinCaseB2a
open MvPolynomial
open scoped Pointwise


/- Minimal helpers shared with base file for standalone compilation -/
private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma isRegular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (rs : List R) (h : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular S (rs.map e) := by
  refine (e.toAddEquiv.isRegular_congr ?_).mp h
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr ?_
  intro r _ x
  exact map_mul e r x

private lemma pderiv_eq_zero_iff_no_var {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0 := by
  constructor
  · intro hp m hm
    by_contra hmi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', hji]
    have hcoeff := congrArg (fun q => MvPolynomial.coeff m' q) hp
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have : p.coeff m = 0 := by
      have : p.coeff m * ((m' i : ℕ) + 1 : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (m' i)))
    exact hm this
  · intro h
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hzero : p.coeff (m + Finsupp.single i 1) = 0
    · simp [hzero]
    · exfalso
      have hmi := h (m + Finsupp.single i 1) hzero
      simp at hmi

private lemma no_var_of_isWeightedHomogeneous_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (j : Fin n) (hlt : d < weights j) :
    ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m j = 0 := by
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m j * weights j ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (f := fun k => m k * weights k)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  by_contra hne
  have : 1 ≤ m j := Nat.pos_of_ne_zero hne
  nlinarith

private lemma eval_lift_deriv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk I (p i))
    (h : MvPolynomial (Fin n) ℚ) :
    D (Ideal.Quotient.mk I h) = Ideal.Quotient.mk I (∑ i : Fin n, p i * MvPolynomial.pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    have h0 : D (Ideal.Quotient.mk I (MvPolynomial.C c)) = 0 := D.map_algebraMap c
    rw [h0]; simp
  | add f g ihf ihg =>
    rw [map_add, D.map_add, ihf, ihg, ← map_add]
    congr 1; simp [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X f j ihf =>
    rw [map_mul, D.leibniz, ihf, hp j]
    simp only [smul_eq_mul, ← map_mul, ← map_add]
    congr 1
    have hs : ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
        (MvPolynomial.X j * ∑ i : Fin n, p i * MvPolynomial.pderiv i f) + f * p j := by
      have h1 : ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
          ∑ i : Fin n, (p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) +
            p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]; ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hs]; ring

private lemma isWeightedHomogeneous_aeval {n : ℕ} (weights : Fin n → ℕ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (hv : ∀ i : Fin n, (v i).IsWeightedHomogeneous weights (weights i))
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) :
    (MvPolynomial.aeval v p).IsWeightedHomogeneous weights d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hwt : Finsupp.weight weights m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (m.prod fun i k => v i ^ k).IsWeightedHomogeneous weights d := by
    rw [Finsupp.prod, ← hwt, Finsupp.weight_apply, Finsupp.sum]
    have hgen : ∀ s : Finset (Fin n),
        (∏ i ∈ s, v i ^ m i).IsWeightedHomogeneous weights (∑ i ∈ s, m i * weights i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ weights
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : (v a ^ m a).IsWeightedHomogeneous weights (m a * weights a) := by
          simpa [smul_eq_mul] using (hv a).pow (m a)
        exact hpow.mul ih
    simpa [smul_eq_mul] using hgen m.support
  have hc : (MvPolynomial.C (p.coeff m)).IsWeightedHomogeneous weights 0 :=
    MvPolynomial.isWeightedHomogeneous_C weights (p.coeff m)
  simpa using hc.mul hprod

private lemma aeval_eq_of_no_var {n : ℕ} (v w : Fin n → MvPolynomial (Fin n) ℚ)
    (p : MvPolynomial (Fin n) ℚ)
    (hagree : ∀ i : Fin n, v i ≠ w i → ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0) :
    MvPolynomial.aeval v p = MvPolynomial.aeval w p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  by_cases hvw : v i = w i
  · rw [hvw]
  · exfalso
    exact hmi (hagree i hvw m (MvPolynomial.mem_support_iff.mp hm))

private lemma exists_sort_fin3 (w : Fin 3 → ℕ) :
    ∃ σ : Fin 3 ≃ Fin 3, w (σ 0) ≤ w (σ 1) ∧ w (σ 1) ≤ w (σ 2) := by
  by_cases h01 : w 0 ≤ w 1
  · by_cases h12 : w 1 ≤ w 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : w 0 ≤ w 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          rw [h0, h1]; exact h02
        · have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h1, h2]; omega
      · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 2 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          rw [h0, h1]; omega
        · have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 1 := by decide
          rw [h1, h2]; exact h01
  · by_cases h02 : w 0 ≤ w 2
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
        have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        rw [h0, h1]; omega
      · have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        rw [h1, h2]; exact h02
    · by_cases h12 : w 1 ≤ w 2
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 0 = 1 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          rw [h0, h1]; exact h12
        · have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 2 = 0 := by decide
          rw [h1, h2]; omega
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          rw [h0, h1]; omega
        · have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h1, h2]; omega

/- Antiderivative in variable `1` on `Fin 3` -/
private lemma exists_antideriv_one (weights : Fin 3 → ℕ)
    (q : MvPolynomial (Fin 3) ℚ) (dq : ℕ) (hq : q.IsWeightedHomogeneous weights dq)
    (hq_no2 : ∀ e : Fin 3 →₀ ℕ, q.coeff e ≠ 0 → e 2 = 0) :
    ∃ G : MvPolynomial (Fin 3) ℚ,
      G.IsWeightedHomogeneous weights (dq + weights 1) ∧
      MvPolynomial.pderiv 1 G = q ∧
      (∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → e 2 = 0 ∧ 1 ≤ e 1) := by
  let G : MvPolynomial (Fin 3) ℚ :=
    ∑ m ∈ q.support, MvPolynomial.monomial (m + Finsupp.single 1 1) (q.coeff m / ((m 1 : ℚ) + 1))
  refine ⟨G, ?_, ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    have hwt : Finsupp.weight weights m = dq := hq (MvPolynomial.mem_support_iff.mp hm)
    refine MvPolynomial.isWeightedHomogeneous_monomial weights (m + Finsupp.single 1 1)
      (q.coeff m / ((m 1 : ℚ) + 1)) ?_
    rw [map_add, hwt, weight_single, one_mul]
  · ext e
    rw [MvPolynomial.coeff_pderiv]
    have hcoeffG : G.coeff (e + Finsupp.single 1 1) = q.coeff e / ((e 1 : ℚ) + 1) := by
      dsimp only [G]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ q.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro m _ hme
          rw [if_neg (fun heq => hme (add_right_cancel heq))]
        · intro hne; exact (hne he).elim
      · have hq0 : q.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using he
        rw [hq0, zero_div]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hme : m ≠ e := fun h => he (h ▸ hm)
        rw [if_neg (fun heq => hme (add_right_cancel heq))]
    rw [hcoeffG]
    have hpos : ((e 1 : ℚ) + 1) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hpos
  · intro e he
    dsimp only [G] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hme
    · refine ⟨?_, ?_⟩
      · rw [← hme, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero]
        exact hq_no2 m (MvPolynomial.mem_support_iff.mp hm)
      · rw [← hme, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
    · exact (hne rfl).elim

private lemma derivation_pow_apply {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x : A) :
    ∀ n : ℕ, D (x ^ n) = algebraMap ℚ A (n : ℚ) * x ^ (n - 1) * D x
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ x (k + 1), D.leibniz, derivation_pow_apply D x (k + 1)]
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    have hcast2 : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 1 + 1 := by push_cast; ring
    rw [hsub1, hsub2, pow_succ x k, hcast2]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/- Normalization wrapper reducing Case B (`D (X 0) = 0, D (X 1) ≠ 0`) to `CaseBCoreProp` -/
private lemma halperin_rank_three_two_var_deriv
    (hCore : CaseBCoreProp)
    (hTwoVarsZero : ∀ (w3 : Fin 3 → ℕ), (∀ i, 0 < w3 i) →
      ∀ (rels3 : Fin 3 → MvPolynomial (Fin 3) ℚ),
      (∀ i, ∃ d : ℕ, 0 < d ∧ (rels3 i).IsWeightedHomogeneous w3 d) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn rels3) →
      ∀ (dr : ℕ), 0 < dr →
      ∀ D3 : Derivation ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn rels3))
        (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn rels3)),
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
        p.IsWeightedHomogeneous w3 degree →
        (degree < dr → D3 (Ideal.Quotient.mk _ p) = 0) ∧
        (dr ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
          q.IsWeightedHomogeneous w3 (degree - dr) ∧
          D3 (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q)) →
      ∀ (idx : Fin 3),
      (∀ j : Fin 3, j ≠ idx →
        D3 (Ideal.Quotient.mk (Ideal.ofList (List.ofFn rels3)) (MvPolynomial.X j)) = 0) →
      D3 = 0)
    (hPowMem : ∀ (w3 : Fin 3 → ℕ), (∀ i, 0 < w3 i) →
      ∀ (rels3 : Fin 3 → MvPolynomial (Fin 3) ℚ) (d3 : Fin 3 → ℕ),
      (∀ j, 0 < d3 j) →
      (∀ j, (rels3 j).IsWeightedHomogeneous w3 (d3 j)) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn rels3) →
      ∀ (i : Fin 3), ∃ N : ℕ, 1 ≤ N ∧ MvPolynomial.X i ^ N ∈ Ideal.ofList (List.ofFn rels3))
    (hRelInX0 : ∀ (w3 : Fin 3 → ℕ), w3 0 ≤ w3 1 → w3 1 ≤ w3 2 →
      (∀ i, 0 < w3 i) →
      ∀ (rels3 : Fin 3 → MvPolynomial (Fin 3) ℚ) (d3 : Fin 3 → ℕ),
      (∀ j, 0 < d3 j) →
      (∀ j, (rels3 j).IsWeightedHomogeneous w3 (d3 j)) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn rels3) →
      ∀ (dr : ℕ), 0 < dr →
      ∀ (p1 p2 : MvPolynomial (Fin 3) ℚ),
      ((w3 1 < dr ∧ p1 = 0) ∨ (dr ≤ w3 1 ∧ p1.IsWeightedHomogeneous w3 (w3 1 - dr))) →
      ((w3 2 < dr ∧ p2 = 0) ∨ (dr ≤ w3 2 ∧ p2.IsWeightedHomogeneous w3 (w3 2 - dr))) →
      (∀ j : Fin 3,
        p1 * MvPolynomial.pderiv 1 (rels3 j) + p2 * MvPolynomial.pderiv 2 (rels3 j) ∈
          Ideal.ofList (List.ofFn rels3)) →
      ∀ (j0 : Fin 3),
      (∀ e : Fin 3 →₀ ℕ, (rels3 j0).coeff e ≠ 0 → e 1 = 0 ∧ e 2 = 0) →
      p1 ∈ Ideal.ofList (List.ofFn rels3) ∧ p2 ∈ Ideal.ofList (List.ofFn rels3))
    (hPermRel : ∀ {w3 : Fin 3 → ℕ}
      (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (dg : Fin 3 → ℕ),
      (∀ j, 0 < dg j) →
      (∀ j, (g j).IsWeightedHomogeneous w3 (dg j)) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn g) →
      ∀ (σ : Fin 3 ≃ Fin 3),
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn (g ∘ σ)) ∧
        Ideal.ofList (List.ofFn (g ∘ σ)) = Ideal.ofList (List.ofFn g))
    (weights : Fin 3 → ℕ)
    (relations : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (h01 : weights 0 ≤ weights 1) (h12 : weights 1 ≤ weights 2)
    (hw : ∀ i, 0 < weights i)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop) (hdrop1 : drop ≤ weights 1)
    (D : Derivation ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin 3) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin 3) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin 3) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q))
    (hX0 : D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (MvPolynomial.X 0)) = 0)
    (hX1 : D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) (MvPolynomial.X 1)) ≠ 0) :
    D = 0 := by
  exfalso
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  choose degs hdeg_pos hrel_hom using hrel
  have hdrop2 : drop ≤ weights 2 := le_trans hdrop1 h12
  obtain ⟨p1, hp1_hom, hp1_eq⟩ :=
    (hD (weights 1) (MvPolynomial.X 1) (MvPolynomial.isWeightedHomogeneous_X ℚ weights 1)).2 hdrop1
  obtain ⟨p2, hp2_hom, hp2_eq⟩ :=
    (hD (weights 2) (MvPolynomial.X 2) (MvPolynomial.isWeightedHomogeneous_X ℚ weights 2)).2 hdrop2
  have hp1_proj_ne : project p1 ≠ 0 := by
    change Ideal.Quotient.mk I p1 ≠ 0
    rwa [← hp1_eq]
  have hp1_ne : p1 ≠ 0 := fun h0 => hp1_proj_ne (by simp [h0])
  have hp1_no1 : ∀ e : Fin 3 →₀ ℕ, p1.coeff e ≠ 0 → e 1 = 0 :=
    no_var_of_isWeightedHomogeneous_lt weights hp1_hom 1 (by omega)
  have hp1_no2 : ∀ e : Fin 3 →₀ ℕ, p1.coeff e ≠ 0 → e 2 = 0 :=
    no_var_of_isWeightedHomogeneous_lt weights hp1_hom 2 (by omega)
  have hp2_no2 : ∀ e : Fin 3 →₀ ℕ, p2.coeff e ≠ 0 → e 2 = 0 :=
    no_var_of_isWeightedHomogeneous_lt weights hp2_hom 2 (by omega)
  -- Express p1 = C c1 * X 0 ^ m with c1 ≠ 0
  have hex_e1 : ∃ e : Fin 3 →₀ ℕ, p1.coeff e ≠ 0 := by
    by_contra hall; push Not at hall; apply hp1_ne; ext e; exact hall e
  obtain ⟨e1, he1⟩ := hex_e1
  let m : ℕ := e1 0
  let c1 : ℚ := p1.coeff e1
  have hc1_ne : c1 ≠ 0 := he1
  have he1_1 : e1 1 = 0 := hp1_no1 e1 he1
  have he1_2 : e1 2 = 0 := hp1_no2 e1 he1
  have hm_wt : m * weights 0 = weights 1 - drop := by
    have hwt := hp1_hom he1
    rw [weight_eq_sum, Fin.sum_univ_three, he1_1, he1_2, zero_mul, zero_mul, add_zero, add_zero] at hwt
    exact hwt
  have hp1_mono : p1 = MvPolynomial.C c1 * MvPolynomial.X 0 ^ m := by
    ext e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    by_cases hme : e = Finsupp.single 0 m
    · subst hme
      have he1_eq : e1 = Finsupp.single 0 m := by
        ext k; fin_cases k <;> simp [m, he1_1, he1_2]
      rw [if_pos rfl, mul_one, ← he1_eq]
    · rw [if_neg (Ne.symm hme), mul_zero]
      by_contra hne
      have h1 := hp1_no1 e hne
      have h2 := hp1_no2 e hne
      have hwt := hp1_hom hne
      rw [weight_eq_sum, Fin.sum_univ_three, h1, h2, zero_mul, zero_mul, add_zero, add_zero] at hwt
      have h0 : e 0 = m := Nat.eq_of_mul_eq_mul_right (hw 0) (hwt.trans hm_wt.symm)
      apply hme; ext k; fin_cases k <;> simp [h0, h1, h2]
  -- Step 1: Prove 1 ≤ m ("Land in Zero")
  have hm_pos : 1 ≤ m := by
    by_contra hm_lt
    have hm0 : m = 0 := by omega
    have hp1_const : p1 = MvPolynomial.C c1 := by simp [hp1_mono, hm0]
    have hexN : ∃ N : ℕ, 1 ≤ N ∧ (project (MvPolynomial.X 1)) ^ N = 0 := by
      obtain ⟨N, hN1, hN_mem⟩ := hPowMem weights hw relations degs hdeg_pos hrel_hom hreg 1
      refine ⟨N, hN1, ?_⟩
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hN_mem
    classical
    let N := Nat.find hexN
    obtain ⟨hN_ge1, hN_zero⟩ := Nat.find_spec hexN
    have hDN : D ((project (MvPolynomial.X 1)) ^ N) = 0 := by rw [hN_zero, map_zero]
    rw [derivation_pow_apply D (project (MvPolynomial.X 1)) N] at hDN
    have hDX1 : D (project (MvPolynomial.X 1)) = algebraMap ℚ (MvPolynomial (Fin 3) ℚ ⧸ I) c1 := by
      change D (Ideal.Quotient.mk I (MvPolynomial.X 1)) = _
      rw [hp1_eq, hp1_const]
      rfl
    rw [hDX1] at hDN
    have hunit_mul : algebraMap ℚ (MvPolynomial (Fin 3) ℚ ⧸ I) ((N : ℚ) * c1) *
        (project (MvPolynomial.X 1)) ^ (N - 1) = 0 := by
      rw [map_mul]
      linear_combination hDN
    have hNc1_ne : (N : ℚ) * c1 ≠ 0 := mul_ne_zero (by positivity) hc1_ne
    have hpow_prev : (project (MvPolynomial.X 1)) ^ (N - 1) = 0 := by
      have hm_inv := congrArg (fun z => algebraMap ℚ (MvPolynomial (Fin 3) ℚ ⧸ I) ((N : ℚ) * c1)⁻¹ * z) hunit_mul
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hNc1_ne, map_one, one_mul, mul_zero] at hm_inv
      exact hm_inv
    by_cases hN1 : N = 1
    · rw [hN1, Nat.sub_self, pow_zero] at hpow_prev
      apply hp1_proj_ne
      calc project p1 = project p1 * 1 := (mul_one _).symm
        _ = project p1 * 0 := by rw [hpow_prev]
        _ = 0 := mul_zero _
    · have hlt_N : N - 1 < N := by omega
      have hge1_prev : 1 ≤ N - 1 := by omega
      exact Nat.find_min hexN hlt_N ⟨hge1_prev, hpow_prev⟩
  have hw01_lt : weights 0 < weights 1 := by
    have hle0 : weights 0 ≤ m * weights 0 := Nat.le_mul_of_pos_left _ hm_pos
    omega
  -- Step 2: Split p2 = X 0 ^ m * q + r2_raw and straighten via X 2 ↦ X 2 ± G2
  let q_poly : MvPolynomial (Fin 3) ℚ :=
    ∑ e ∈ p2.support.filter (fun e => m ≤ e 0),
      MvPolynomial.monomial (e - Finsupp.single 0 m) (p2.coeff e)
  let r2_raw : MvPolynomial (Fin 3) ℚ :=
    ∑ e ∈ p2.support.filter (fun e => e 0 < m),
      MvPolynomial.monomial e (p2.coeff e)
  have hp2_split : p2 = MvPolynomial.X 0 ^ m * q_poly + r2_raw := by
    have hmul_q : MvPolynomial.X (0 : Fin 3) ^ m * q_poly =
        ∑ e ∈ p2.support.filter (fun e => m ≤ e 0), MvPolynomial.monomial e (p2.coeff e) := by
      dsimp only [q_poly]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hge : m ≤ e 0 := (Finset.mem_filter.mp he).2
      have hadd : Finsupp.single (0 : Fin 3) m + (e - Finsupp.single 0 m) = e := by
        ext k; by_cases hk : k = 0
        · subst hk; simp; omega
        · simp [hk]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hadd]
    rw [hmul_q]
    dsimp only [r2_raw]
    have hdisj : Disjoint (p2.support.filter (fun e => m ≤ e 0))
        (p2.support.filter (fun e => e 0 < m)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    have hunion : p2.support.filter (fun e => m ≤ e 0) ∪ p2.support.filter (fun e => e 0 < m) =
        p2.support := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun he => if h : m ≤ e 0 then Or.inl ⟨he, h⟩ else Or.inr ⟨he, by omega⟩⟩
    rw [hunion]
    exact p2.as_sum
  have hq_hom : q_poly.IsWeightedHomogeneous weights (weights 2 - weights 1) := by
    dsimp only [q_poly]
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    obtain ⟨hep, hge⟩ := Finset.mem_filter.mp he
    have hwt := hp2_hom (MvPolynomial.mem_support_iff.mp hep)
    refine MvPolynomial.isWeightedHomogeneous_monomial weights _ _ ?_
    have hadd : (e - Finsupp.single 0 m) + Finsupp.single 0 m = e := by
      ext k; by_cases hk : k = 0
      · subst hk; simp; omega
      · simp [hk]
    have hsum : Finsupp.weight weights (e - Finsupp.single 0 m) + m * weights 0 = weights 2 - drop := by
      rw [← hwt]
      conv_rhs => rw [← hadd]
      rw [map_add, weight_single]
    omega
  have hq_no2 : ∀ e : Fin 3 →₀ ℕ, q_poly.coeff e ≠ 0 → e 2 = 0 := by
    intro e he
    dsimp only [q_poly] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hsub
    · rw [← hsub, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Nat.sub_zero]
      exact hp2_no2 m' (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm').1)
    · exact (hne rfl).elim
  have hr2_raw_hom : r2_raw.IsWeightedHomogeneous weights (weights 2 - drop) := by
    dsimp only [r2_raw]
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    exact MvPolynomial.isWeightedHomogeneous_monomial weights e _
      (hp2_hom (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp he).1))
  have hr2_raw_supp : ∀ e : Fin 3 →₀ ℕ, r2_raw.coeff e ≠ 0 → e 2 = 0 ∧ e 0 < m := by
    intro e he
    dsimp only [r2_raw] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hme
    · subst hme
      exact ⟨hp2_no2 m' (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm').1),
        (Finset.mem_filter.mp hm').2⟩
    · exact (hne rfl).elim
  have hcq_hom : (MvPolynomial.C c1⁻¹ * q_poly).IsWeightedHomogeneous weights (weights 2 - weights 1) := by
    simpa using (MvPolynomial.isWeightedHomogeneous_C weights c1⁻¹).mul hq_hom
  have hcq_no2 : ∀ e : Fin 3 →₀ ℕ, (MvPolynomial.C c1⁻¹ * q_poly).coeff e ≠ 0 → e 2 = 0 := by
    intro e he
    rw [MvPolynomial.coeff_C_mul] at he
    exact hq_no2 e (fun h0 => by simp [h0] at he)
  obtain ⟨G2, hG2_hom_raw, hG2_pd1, hG2_supp⟩ :=
    exists_antideriv_one weights (MvPolynomial.C c1⁻¹ * q_poly) (weights 2 - weights 1) hcq_hom hcq_no2
  have hG2_hom : G2.IsWeightedHomogeneous weights (weights 2) := by
    have heq : weights 2 - weights 1 + weights 1 = weights 2 := Nat.sub_add_cancel h12
    simpa [heq] using hG2_hom_raw
  have hG2_no2 : ∀ e : Fin 3 →₀ ℕ, G2.coeff e ≠ 0 → e 2 = 0 := fun e he => (hG2_supp e he).1
  let vφ : Fin 3 → MvPolynomial (Fin 3) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 + G2]
  let vψ : Fin 3 → MvPolynomial (Fin 3) ℚ := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 - G2]
  let φhom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vφ
  let ψhom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := MvPolynomial.aeval vψ
  have hφ_no2 : ∀ f : MvPolynomial (Fin 3) ℚ, (∀ e, f.coeff e ≠ 0 → e 2 = 0) → φhom f = f := by
    intro f hf
    calc φhom f = MvPolynomial.aeval MvPolynomial.X f :=
          aeval_eq_of_no_var vφ MvPolynomial.X f fun i hi => by
            fin_cases i
            · exact (hi rfl).elim
            · exact (hi rfl).elim
            · exact hf
      _ = f := MvPolynomial.aeval_X_left_apply f
  have hψ_no2 : ∀ f : MvPolynomial (Fin 3) ℚ, (∀ e, f.coeff e ≠ 0 → e 2 = 0) → ψhom f = f := by
    intro f hf
    calc ψhom f = MvPolynomial.aeval MvPolynomial.X f :=
          aeval_eq_of_no_var vψ MvPolynomial.X f fun i hi => by
            fin_cases i
            · exact (hi rfl).elim
            · exact (hi rfl).elim
            · exact hf
      _ = f := MvPolynomial.aeval_X_left_apply f
  have hφψ_alg : φhom.comp ψhom = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
    apply MvPolynomial.algHom_ext; intro i; simp only [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · simp [φhom, ψhom, vφ, vψ]
    · simp [φhom, ψhom, vφ, vψ]
    · change φhom (ψhom (MvPolynomial.X 2)) = MvPolynomial.X 2
      have h1 : ψhom (MvPolynomial.X 2) = MvPolynomial.X 2 - G2 := by simp [ψhom, vψ]
      have h2 : φhom (MvPolynomial.X 2) = MvPolynomial.X 2 + G2 := by simp [φhom, vφ]
      rw [h1, map_sub, h2, hφ_no2 G2 hG2_no2]; ring
  have hψφ_alg : ψhom.comp φhom = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
    apply MvPolynomial.algHom_ext; intro i; simp only [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · simp [φhom, ψhom, vφ, vψ]
    · simp [φhom, ψhom, vφ, vψ]
    · change ψhom (φhom (MvPolynomial.X 2)) = MvPolynomial.X 2
      have h1 : φhom (MvPolynomial.X 2) = MvPolynomial.X 2 + G2 := by simp [φhom, vφ]
      have h2 : ψhom (MvPolynomial.X 2) = MvPolynomial.X 2 - G2 := by simp [ψhom, vψ]
      rw [h1, map_add, h2, hψ_no2 G2 hG2_no2]; ring
  let eφ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom φhom ψhom hφψ_alg hψφ_alg
  let rels' : Fin 3 → MvPolynomial (Fin 3) ℚ := fun j => φhom (relations j)
  let I' := Ideal.ofList (List.ofFn rels')
  have hmapI : Ideal.map eφ.toRingHom I = I' := by
    dsimp only [I, I', rels', eφ]
    rw [Ideal.map_ofList, List.map_ofFn]; rfl
  let qEquiv : (MvPolynomial (Fin 3) ℚ ⧸ I) ≃ₐ[ℚ] (MvPolynomial (Fin 3) ℚ ⧸ I') :=
    Ideal.quotientEquivAlg I I' eφ hmapI.symm
  have hqEquiv_mk : ∀ f, qEquiv (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I' (φhom f) := fun _ => rfl
  have hqEquiv_symm_mk : ∀ f, qEquiv.symm (Ideal.Quotient.mk I' f) = Ideal.Quotient.mk I (ψhom f) := by
    intro f; apply qEquiv.injective
    rw [AlgEquiv.apply_symm_apply, hqEquiv_mk]
    exact congrArg (Ideal.Quotient.mk I') (AlgHom.congr_fun hφψ_alg f).symm
  let D' : Derivation ℚ (MvPolynomial (Fin 3) ℚ ⧸ I') (MvPolynomial (Fin 3) ℚ ⧸ I') :=
    { toFun := fun a => qEquiv (D (qEquiv.symm a))
      map_add' := fun a b => by simp [map_add, D.map_add]
      map_smul' := fun c a => by simp [map_smul, D.map_smul]
      map_one_eq_zero' := by
        change qEquiv (D (qEquiv.symm 1)) = 0
        rw [map_one, D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change qEquiv (D (qEquiv.symm (a * b))) =
          a • qEquiv (D (qEquiv.symm b)) + b • qEquiv (D (qEquiv.symm a))
        rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }
  have hvφ_hom : ∀ i : Fin 3, (vφ i).IsWeightedHomogeneous weights (weights i) := by
    intro i; fin_cases i
    · simpa [vφ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
    · simpa [vφ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 1
    · simpa [vφ] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 2).add hG2_hom
  have hvψ_hom : ∀ i : Fin 3, (vψ i).IsWeightedHomogeneous weights (weights i) := by
    intro i; fin_cases i
    · simpa [vψ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 0
    · simpa [vψ] using MvPolynomial.isWeightedHomogeneous_X ℚ weights 1
    · simpa [vψ] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 2).sub hG2_hom
  have hrel'_hom : ∀ j : Fin 3, (rels' j).IsWeightedHomogeneous weights (degs j) :=
    fun j => isWeightedHomogeneous_aeval weights vφ hvφ_hom (hrel_hom j)
  have hrel'_reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn rels') := by
    have hmap : List.ofFn rels' = (List.ofFn relations).map eφ.toRingEquiv := by
      rw [List.map_ofFn]; rfl
    rw [hmap]
    exact isRegular_map_ringEquiv eφ.toRingEquiv (List.ofFn relations) hreg
  have hD' : ∀ (degree : ℕ) (f : MvPolynomial (Fin 3) ℚ),
      f.IsWeightedHomogeneous weights degree →
      (degree < drop → D' (Ideal.Quotient.mk I' f) = 0) ∧
      (drop ≤ degree → ∃ g : MvPolynomial (Fin 3) ℚ,
        g.IsWeightedHomogeneous weights (degree - drop) ∧
        D' (Ideal.Quotient.mk I' f) = Ideal.Quotient.mk I' g) := by
    intro degree f hf
    have hf_ψ : (ψhom f).IsWeightedHomogeneous weights degree :=
      isWeightedHomogeneous_aeval weights vψ hvψ_hom hf
    constructor
    · intro hlt
      change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' f))) = 0
      rw [hqEquiv_symm_mk, (hD degree (ψhom f) hf_ψ).1 hlt, map_zero]
    · intro hle
      obtain ⟨g, hg_hom, hg_eq⟩ := (hD degree (ψhom f) hf_ψ).2 hle
      refine ⟨φhom g, isWeightedHomogeneous_aeval weights vφ hvφ_hom hg_hom, ?_⟩
      change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' f))) = Ideal.Quotient.mk I' (φhom g)
      rw [hqEquiv_symm_mk, hg_eq, hqEquiv_mk]
  have hD'_X0 : D' (Ideal.Quotient.mk I' (MvPolynomial.X 0)) = 0 := by
    change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' (MvPolynomial.X 0)))) = 0
    have hψ0 : ψhom (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψhom, vψ]
    rw [hqEquiv_symm_mk, hψ0, hX0, map_zero]
  have hD'_X1 : D' (Ideal.Quotient.mk I' (MvPolynomial.X 1)) = Ideal.Quotient.mk I' p1 := by
    change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' (MvPolynomial.X 1)))) = _
    have hψ1 : ψhom (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [ψhom, vψ]
    rw [hqEquiv_symm_mk, hψ1, hp1_eq, hqEquiv_mk, hφ_no2 p1 hp1_no2]
  have hD'_X1_ne : D' (Ideal.Quotient.mk I' (MvPolynomial.X 1)) ≠ 0 := by
    intro hz
    change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' (MvPolynomial.X 1)))) = 0 at hz
    have hψ1 : ψhom (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [ψhom, vψ]
    rw [hqEquiv_symm_mk, hψ1] at hz
    exact hX1 (qEquiv.injective (hz.trans (map_zero qEquiv).symm))
  have hp_vec_orig : ∀ i : Fin 3,
      D (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk I (![0, p1, p2] i) := by
    intro i; fin_cases i
    · simpa using hX0
    · exact hp1_eq
    · exact hp2_eq
  have hD'_X2 : D' (Ideal.Quotient.mk I' (MvPolynomial.X 2)) = Ideal.Quotient.mk I' r2_raw := by
    change qEquiv (D (qEquiv.symm (Ideal.Quotient.mk I' (MvPolynomial.X 2)))) = _
    have hψ2 : ψhom (MvPolynomial.X 2) = MvPolynomial.X 2 - G2 := by simp [ψhom, vψ]
    rw [hqEquiv_symm_mk, hψ2, eval_lift_deriv I D ![0, p1, p2] hp_vec_orig, Fin.sum_univ_three]
    have hpd2_G2 : MvPolynomial.pderiv 2 G2 = 0 := (pderiv_eq_zero_iff_no_var 2 G2).mpr hG2_no2
    have hcalc : ![0, p1, p2] 0 * MvPolynomial.pderiv 0 (MvPolynomial.X 2 - G2) +
        ![0, p1, p2] 1 * MvPolynomial.pderiv 1 (MvPolynomial.X 2 - G2) +
        ![0, p1, p2] 2 * MvPolynomial.pderiv 2 (MvPolynomial.X 2 - G2) = r2_raw := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, zero_add,
        map_sub, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        hG2_pd1, hpd2_G2, zero_sub, sub_zero, mul_one]
      rw [hp1_mono, hp2_split]
      calc MvPolynomial.C c1 * MvPolynomial.X 0 ^ m * -(MvPolynomial.C c1⁻¹ * q_poly) +
            (MvPolynomial.X 0 ^ m * q_poly + r2_raw)
          = -(MvPolynomial.C (c1 * c1⁻¹) * MvPolynomial.X 0 ^ m * q_poly) +
              (MvPolynomial.X 0 ^ m * q_poly + r2_raw) := by rw [map_mul]; ring
        _ = r2_raw := by rw [mul_inv_cancel₀ hc1_ne, map_one, one_mul]; ring
    rw [hcalc, hqEquiv_mk, hφ_no2 r2_raw (fun e he => (hr2_raw_supp e he).1)]
  -- Step 3: If mk I' r2_raw = 0, Case A (`idx = 1`) kills D'!
  have hD'_X2_ne : D' (Ideal.Quotient.mk I' (MvPolynomial.X 2)) ≠ 0 := by
    intro hz2
    have hD'0 : D' = 0 := hTwoVarsZero weights hw rels'
      (fun j => ⟨degs j, hdeg_pos j, hrel'_hom j⟩) hrel'_reg drop hdrop D' hD' 1
      (fun j hj => by
        fin_cases j
        · exact hD'_X0
        · exact (hj rfl).elim
        · exact hz2)
    exact hD'_X1_ne (by simp [hD'0])
  have hr2_raw_ne : r2_raw ≠ 0 := by
    intro hz; apply hD'_X2_ne; rw [hD'_X2, hz, map_zero]
  -- Deduce weights 1 < weights 2 from r2_raw ≠ 0
  have hw12_lt : weights 1 < weights 2 := by
    by_contra hnot_lt
    have hw12_eq : weights 1 = weights 2 := by omega
    have hex_er : ∃ e : Fin 3 →₀ ℕ, r2_raw.coeff e ≠ 0 := by
      by_contra hall; push Not at hall; apply hr2_raw_ne; ext e; exact hall e
    obtain ⟨er, her⟩ := hex_er
    obtain ⟨her2, her0_lt⟩ := hr2_raw_supp er her
    have hwt := hr2_raw_hom her
    rw [weight_eq_sum, Fin.sum_univ_three, her2, zero_mul, add_zero, ← hw12_eq] at hwt
    have her1_z : er 1 = 0 := by
      by_contra h1ne
      have h1pos : 1 ≤ er 1 := Nat.pos_of_ne_zero h1ne
      have h1le : weights 1 ≤ er 1 * weights 1 := Nat.le_mul_of_pos_left _ h1pos
      omega
    rw [her1_z, zero_mul, add_zero, ← hm_wt] at hwt
    have := hw 0
    nlinarith
  -- Step 4: Rescale by c1⁻¹ so δ_norm = X 0 ^ m * pderiv 1 + r2 * pderiv 2 preserves I'
  let r2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.C c1⁻¹ * r2_raw
  have hr2_ne : r2 ≠ 0 := by
    intro hz
    have hm := congrArg (fun z => MvPolynomial.C c1 * z) hz
    dsimp only [r2] at hm
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc1_ne, map_one, one_mul, mul_zero] at hm
    exact hr2_raw_ne hm
  have hr2_hom : r2.IsWeightedHomogeneous weights (weights 2 - drop) := by
    simpa [r2] using (MvPolynomial.isWeightedHomogeneous_C weights c1⁻¹).mul hr2_raw_hom
  have hr2_supp : ∀ e : Fin 3 →₀ ℕ, r2.coeff e ≠ 0 → e 2 = 0 ∧ e 0 < m := by
    intro e he
    rw [MvPolynomial.coeff_C_mul] at he
    exact hr2_raw_supp e (fun h0 => by simp [h0] at he)
  have hpres_I' : ∀ j : Fin 3,
      MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (rels' j) +
        r2 * MvPolynomial.pderiv 2 (rels' j) ∈ I' := by
    intro j
    have hp_vec' : ∀ i : Fin 3,
        D' (Ideal.Quotient.mk I' (MvPolynomial.X i)) = Ideal.Quotient.mk I' (![0, p1, r2_raw] i) := by
      intro i; fin_cases i
      · simpa using hD'_X0
      · exact hD'_X1
      · exact hD'_X2
    have hj_mem : rels' j ∈ I' := Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have h0_mk : D' (Ideal.Quotient.mk I' (rels' j)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj_mem, map_zero]
    rw [eval_lift_deriv I' D' ![0, p1, r2_raw] hp_vec', Fin.sum_univ_three] at h0_mk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, zero_add] at h0_mk
    have hmem_raw : p1 * MvPolynomial.pderiv 1 (rels' j) + r2_raw * MvPolynomial.pderiv 2 (rels' j) ∈ I' :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0_mk
    have hmul_inv := I'.mul_mem_left (MvPolynomial.C c1⁻¹) hmem_raw
    have heq_norm : MvPolynomial.C c1⁻¹ *
        (p1 * MvPolynomial.pderiv 1 (rels' j) + r2_raw * MvPolynomial.pderiv 2 (rels' j)) =
        MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (rels' j) +
          r2 * MvPolynomial.pderiv 2 (rels' j) := by
      dsimp only [r2]
      rw [hp1_mono]
      calc MvPolynomial.C c1⁻¹ *
            (MvPolynomial.C c1 * MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (rels' j) +
              r2_raw * MvPolynomial.pderiv 2 (rels' j))
          = MvPolynomial.C (c1⁻¹ * c1) * MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (rels' j) +
              MvPolynomial.C c1⁻¹ * r2_raw * MvPolynomial.pderiv 2 (rels' j) := by
              rw [map_mul]; ring
        _ = MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (rels' j) +
              MvPolynomial.C c1⁻¹ * r2_raw * MvPolynomial.pderiv 2 (rels' j) := by
              rw [inv_mul_cancel₀ hc1_ne, map_one, one_mul]
    rwa [heq_norm] at hmul_inv
  -- Step 5: Rule out any rels' j0 involving only X 0 via Markl l = 1 (`hRelInX0`)
  have hno_only0 : ∀ j : Fin 3, ¬ (∀ e : Fin 3 →₀ ℕ, (rels' j).coeff e ≠ 0 → e 1 = 0 ∧ e 2 = 0) := by
    intro j0 hj0
    have hX0m_hom : (MvPolynomial.X (0 : Fin 3) ^ m : MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous
        weights (weights 1 - drop) := by
      rw [← hm_wt]
      simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0).pow m
    have hmem_both := hRelInX0 weights h01 h12 hw rels' degs hdeg_pos hrel'_hom hrel'_reg
      drop hdrop (MvPolynomial.X 0 ^ m) r2
      (Or.inr ⟨hdrop1, hX0m_hom⟩) (Or.inr ⟨hdrop2, hr2_hom⟩) hpres_I' j0 hj0
    have hp1_in_I' : p1 ∈ I' := by
      rw [hp1_mono]
      exact I'.mul_mem_left _ hmem_both.1
    apply hD'_X1_ne
    rw [hD'_X1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp1_in_I'
  -- Step 6: Sort rels' by degree and invoke `hCore` (`CaseBCoreProp`)
  obtain ⟨τ, hd01, hd12⟩ := exists_sort_fin3 degs
  obtain ⟨hreg_f, hideal_f⟩ := hPermRel rels' degs hdeg_pos hrel'_hom hrel'_reg τ
  exact hCore weights (hw 0) hw01_lt hw12_lt drop m hdrop hdrop1 hm_pos hm_wt
    r2 hr2_ne hr2_hom hr2_supp (rels' ∘ τ) (degs ∘ τ)
    (hdeg_pos (τ 0)) hd01 hd12 (fun j => hrel'_hom (τ j)) hreg_f
    (fun j => hno_only0 (τ j))
    (fun j => by rw [hideal_f]; exact hpres_I' (τ j))


end HalperinCaseB2a

namespace HalperinCaseB2b
open MvPolynomial
open scoped Pointwise


/- Minimal shared helpers for standalone compilation -/
private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma coeff_X_mul_eq {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) (e : Fin n →₀ ℕ) :
    (MvPolynomial.X i * p).coeff e =
      if e i = 0 then 0 else p.coeff (e - Finsupp.single i 1) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hi : e i = 0
  · have hns : i ∉ e.support := by simp [Finsupp.mem_support_iff, hi]
    rw [if_neg hns, if_pos hi]
  · have hs : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
    rw [if_pos hs, if_neg hi]

private lemma pderiv_eq_zero_iff_no_var {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0 := by
  constructor
  · intro hp m hm
    by_contra hmi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', hji]
    have hcoeff := congrArg (fun q => MvPolynomial.coeff m' q) hp
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have : p.coeff m = 0 := by
      have : p.coeff m * ((m' i : ℕ) + 1 : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (m' i)))
    exact hm this
  · intro h
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hzero : p.coeff (m + Finsupp.single i 1) = 0
    · simp [hzero]
    · exfalso
      have hmi := h (m + Finsupp.single i 1) hzero
      simp at hmi

private lemma isWeightedHomogeneous_pderiv_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hlt : d < weights i) :
    MvPolynomial.pderiv i p = 0 := by
  rw [pderiv_eq_zero_iff_no_var]
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m i * weights i ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (f := fun j => m j * weights j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra hne
  have : 1 ≤ m i := Nat.pos_of_ne_zero hne
  nlinarith

private lemma isWeightedHomogeneous_pderiv_ge {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hle : weights i ≤ d) :
    (MvPolynomial.pderiv i p).IsWeightedHomogeneous weights (d - weights i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by simp [h0] at hm
  have hwt := hp hne
  rw [map_add, weight_single, one_mul] at hwt
  omega

private lemma coeff_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    p.coeff 0 = 0 := by
  by_contra hne
  have hwt := hp hne
  simp at hwt; omega

private lemma isWeightedHomogeneous_aeval {n : ℕ} (weights : Fin n → ℕ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (hv : ∀ i : Fin n, (v i).IsWeightedHomogeneous weights (weights i))
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) :
    (MvPolynomial.aeval v p).IsWeightedHomogeneous weights d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hwt : Finsupp.weight weights m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (m.prod fun i k => v i ^ k).IsWeightedHomogeneous weights d := by
    rw [Finsupp.prod, ← hwt, Finsupp.weight_apply, Finsupp.sum]
    have hgen : ∀ s : Finset (Fin n),
        (∏ i ∈ s, v i ^ m i).IsWeightedHomogeneous weights (∑ i ∈ s, m i * weights i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ weights
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : (v a ^ m a).IsWeightedHomogeneous weights (m a * weights a) := by
          simpa [smul_eq_mul] using (hv a).pow (m a)
        exact hpow.mul ih
    simpa [smul_eq_mul] using hgen m.support
  have hc : (MvPolynomial.C (p.coeff m)).IsWeightedHomogeneous weights 0 :=
    MvPolynomial.isWeightedHomogeneous_C weights (p.coeff m)
  simpa using hc.mul hprod

private lemma aeval_eq_of_no_var {n : ℕ} (v w : Fin n → MvPolynomial (Fin n) ℚ)
    (p : MvPolynomial (Fin n) ℚ)
    (hagree : ∀ i : Fin n, v i ≠ w i → ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0) :
    MvPolynomial.aeval v p = MvPolynomial.aeval w p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  by_cases hvw : v i = w i
  · rw [hvw]
  · exfalso
    exact hmi (hagree i hvw m (MvPolynomial.mem_support_iff.mp hm))

private lemma deriv_comp_aeval {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (h : MvPolynomial (Fin n) ℚ) :
    ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v h) =
    ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k h) *
      (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
    rw [ihf, ihg]
  | mul_X f j ihf =>
    rw [map_mul, MvPolynomial.aeval_X]
    have hL :
        ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
        v j * (∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
          ∑ i : Fin n, (v j * (p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
            MvPolynomial.aeval v f * (p i * MvPolynomial.pderiv i (v j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR :
        ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
        v j * (∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
            (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
          ∑ k : Fin n, (v j * (MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
            MvPolynomial.aeval v f * MvPolynomial.aeval v (MvPolynomial.pderiv k (MvPolynomial.X (R := ℚ) j)) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.aeval_X]; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hL, hR, ihf]

private noncomputable def pi0Hom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]

private noncomputable def iota0Hom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]

private lemma sub_iota0_pi0_mem_span_X0 (f : MvPolynomial (Fin 3) ℚ) :
    f - iota0Hom (pi0Hom f) ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom, iota0Hom]
  | add a b iha ihb =>
    have heq : a + b - iota0Hom (pi0Hom (a + b)) =
        (a - iota0Hom (pi0Hom a)) + (b - iota0Hom (pi0Hom b)) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ iha ihb
  | mul_X a j ih =>
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h0 : pi0Hom (a * MvPolynomial.X 0) = 0 := by simp [pi0Hom]
      rw [h0, map_zero, sub_zero, Ideal.mem_span_singleton]
      exact ⟨a, mul_comm _ _⟩
    · have h1 : iota0Hom (pi0Hom (a * MvPolynomial.X 1)) = iota0Hom (pi0Hom a) * MvPolynomial.X 1 := by
        simp [pi0Hom, iota0Hom]
      rw [h1]
      have heq : a * MvPolynomial.X 1 - iota0Hom (pi0Hom a) * MvPolynomial.X 1 =
          (a - iota0Hom (pi0Hom a)) * MvPolynomial.X 1 := by ring
      rw [heq]; exact Ideal.mul_mem_right _ _ ih
    · have h2 : iota0Hom (pi0Hom (a * MvPolynomial.X 2)) = iota0Hom (pi0Hom a) * MvPolynomial.X 2 := by
        simp [pi0Hom, iota0Hom]
      rw [h2]
      have heq : a * MvPolynomial.X 2 - iota0Hom (pi0Hom a) * MvPolynomial.X 2 =
          (a - iota0Hom (pi0Hom a)) * MvPolynomial.X 2 := by ring
      rw [heq]; exact Ideal.mul_mem_right _ _ ih

private lemma pi0_eq_zero_iff_mem_span_X0 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom f = 0 ↔ f ∈ Ideal.span {MvPolynomial.X (0 : Fin 3)} := by
  constructor
  · intro h0
    have hmem := sub_iota0_pi0_mem_span_X0 f
    rwa [h0, map_zero, sub_zero] at hmem
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, rfl⟩ := hmem
    simp [pi0Hom]

private lemma pi0_pderiv1 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom (MvPolynomial.pderiv 1 f) = MvPolynomial.pderiv 0 (pi0Hom f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    fin_cases j <;> simp [pi0Hom]

private lemma pi0_pderiv2 (f : MvPolynomial (Fin 3) ℚ) :
    pi0Hom (MvPolynomial.pderiv 2 f) = MvPolynomial.pderiv 1 (pi0Hom f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pi0Hom]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    fin_cases j <;> simp [pi0Hom]

/- --- New Core Lemmas for Case B2 Part 2 --- -/

/- General formal antiderivative in variable `1` on `Fin 3` (allowing `X 2` to appear!) -/
private lemma exists_antideriv_var1 (w : Fin 3 → ℕ)
    (q : MvPolynomial (Fin 3) ℚ) (dq : ℕ) (hq : q.IsWeightedHomogeneous w dq) :
    ∃ G : MvPolynomial (Fin 3) ℚ,
      G.IsWeightedHomogeneous w (dq + w 1) ∧
      MvPolynomial.pderiv 1 G = q ∧
      ((∀ e : Fin 3 →₀ ℕ, q.coeff e ≠ 0 → e 2 = 0) →
        ∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → e 2 = 0) := by
  let G : MvPolynomial (Fin 3) ℚ :=
    ∑ m ∈ q.support, MvPolynomial.monomial (m + Finsupp.single 1 1) (q.coeff m / ((m 1 : ℚ) + 1))
  refine ⟨G, ?_, ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    have hwt : Finsupp.weight w m = dq := hq (MvPolynomial.mem_support_iff.mp hm)
    refine MvPolynomial.isWeightedHomogeneous_monomial w (m + Finsupp.single 1 1)
      (q.coeff m / ((m 1 : ℚ) + 1)) ?_
    rw [map_add, hwt, weight_single, one_mul]
  · ext e
    rw [MvPolynomial.coeff_pderiv]
    have hcoeffG : G.coeff (e + Finsupp.single 1 1) = q.coeff e / ((e 1 : ℚ) + 1) := by
      dsimp only [G]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ q.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro m _ hme
          rw [if_neg (fun heq => hme (add_right_cancel heq))]
        · intro hne; exact (hne he).elim
      · have hq0 : q.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using he
        rw [hq0, zero_div]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hme : m ≠ e := fun h => he (h ▸ hm)
        rw [if_neg (fun heq => hme (add_right_cancel heq))]
    rw [hcoeffG]
    have hpos : ((e 1 : ℚ) + 1) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hpos
  · intro hq2 e he
    dsimp only [G] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hme
    · rw [← hme, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero]
      exact hq2 m (MvPolynomial.mem_support_iff.mp hm)
    · exact (hne rfl).elim

/- Top `X 2`-degree coefficients of `(X 0 ^ k_gap * X 2 - R2) ^ n` when `R2` has no `X 2` -/
private lemma coeff_Z_pow_top (k_gap : ℕ) (R2 : MvPolynomial (Fin 3) ℚ)
    (hR2_no2 : ∀ e : Fin 3 →₀ ℕ, R2.coeff e ≠ 0 → e 2 = 0) :
    ∀ (n : ℕ) (d : Fin 3 →₀ ℕ),
      (n < d 2 → ((MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2) ^ n).coeff d = 0) ∧
      (d 2 = n → ((MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2) ^ n).coeff d =
        if d = Finsupp.single 0 (n * k_gap) + Finsupp.single 2 n then 1 else 0) := by
  let Z : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2
  intro n
  induction n with
  | zero =>
    intro d
    rw [pow_zero]
    constructor
    · intro hlt
      have hd_ne : d ≠ 0 := fun h0 => by subst h0; simp at hlt
      rw [MvPolynomial.coeff_one, if_neg (Ne.symm hd_ne)]
    · intro hd0
      simp only [Nat.zero_mul, Finsupp.single_zero, add_zero, MvPolynomial.coeff_one]
      by_cases hd : d = 0
      · subst hd; simp
      · rw [if_neg (Ne.symm hd), if_neg hd]
  | succ n ih =>
    intro d
    have hX02 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap * MvPolynomial.X 2 =
        MvPolynomial.monomial (Finsupp.single 0 k_gap + Finsupp.single 2 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hZ_step : (MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2) ^ (n + 1) =
        MvPolynomial.monomial (Finsupp.single 0 k_gap + Finsupp.single 2 1) 1 * Z ^ n - R2 * Z ^ n := by
      calc (MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2) ^ (n + 1)
          = (MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2) * Z ^ n := pow_succ' _ n
        _ = MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 * Z ^ n - R2 * Z ^ n := sub_mul _ _ _
        _ = MvPolynomial.monomial (Finsupp.single 0 k_gap + Finsupp.single 2 1) 1 * Z ^ n - R2 * Z ^ n := by
            rw [hX02]
    have hR2_vanish : n + 1 ≤ d 2 → (R2 * Z ^ n).coeff d = 0 := by
      intro hge
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hu : R2.coeff x.1 = 0
      · simp [hu]
      · have hu2 : x.1 2 = 0 := hR2_no2 x.1 hu
        have hv2 : n < x.2 2 := by
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hadd
          simp only [Finsupp.add_apply, hu2, zero_add] at this
          omega
        have hz : (Z ^ n).coeff x.2 = 0 := (ih x.2).1 hv2
        simp [hz]
    let s02 : Fin 3 →₀ ℕ := Finsupp.single 0 k_gap + Finsupp.single 2 1
    constructor
    · intro hlt
      rw [hZ_step, MvPolynomial.coeff_sub, hR2_vanish (Nat.le_of_lt hlt), sub_zero,
        MvPolynomial.coeff_monomial_mul']
      by_cases hle : s02 ≤ d
      · rw [if_pos hle, one_mul]
        have hd' : n < (d - s02) 2 := by
          have hs2 : s02 2 = 1 := by simp [s02]
          simp only [Finsupp.tsub_apply, hs2]
          omega
        exact (ih (d - s02)).1 hd'
      · rw [if_neg hle]
    · intro hdn
      rw [hZ_step, MvPolynomial.coeff_sub, hR2_vanish (by omega), sub_zero,
        MvPolynomial.coeff_monomial_mul']
      by_cases hle : s02 ≤ d
      · rw [if_pos hle, one_mul]
        have hd' : (d - s02) 2 = n := by
          have hs2 : s02 2 = 1 := by simp [s02]
          simp only [Finsupp.tsub_apply, hs2]
          omega
        rw [(ih (d - s02)).2 hd']
        have heq_iff : (d - s02 = Finsupp.single 0 (n * k_gap) + Finsupp.single 2 n) ↔
            (d = Finsupp.single 0 ((n + 1) * k_gap) + Finsupp.single 2 (n + 1)) := by
          constructor
          · intro hsub
            ext j
            have hj_le : s02 j ≤ d j := hle j
            have hj_sub := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsub
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s02,
              Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
              add_zero, zero_add] at hj_le hj_sub ⊢
            · rw [Nat.succ_mul]; omega
            · omega
            · omega
          · intro hd_eq
            subst hd_eq
            ext j
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s02,
              Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
              add_zero, zero_add]
            · rw [Nat.succ_mul]; omega
            · rfl
            · omega
        by_cases h1 : d = Finsupp.single 0 ((n + 1) * k_gap) + Finsupp.single 2 (n + 1)
        · rw [if_pos (heq_iff.mpr h1), if_pos h1]
        · rw [if_neg (fun h => h1 (heq_iff.mp h)), if_neg h1]
      · rw [if_neg hle]
        have hne_d : d ≠ Finsupp.single 0 ((n + 1) * k_gap) + Finsupp.single 2 (n + 1) := by
          intro hd_eq
          exact hle (by rw [hd_eq]; intro j; fin_cases j <;> simp [s02, Nat.succ_mul])
        rw [if_neg hne_d]

/- Injectivity of `ψ : Y 0 ↦ X 0, Y 1 ↦ X 1, Y 2 ↦ X 0 ^ k_gap * X 2 - R2` -/
private lemma psi_injective (k_gap : ℕ) (R2 : MvPolynomial (Fin 3) ℚ)
    (hR2_no2 : ∀ e : Fin 3 →₀ ℕ, R2.coeff e ≠ 0 → e 2 = 0) :
    Function.Injective
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2] :
        MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ) := by
  let Z : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2
  let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z]
  have hker : ∀ P : MvPolynomial (Fin 3) ℚ, ψ P = 0 → P = 0 := by
    intro P hP0
    by_contra hP_ne
    have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
    let S2 : Finset ℕ := P.support.image (fun e => e 2)
    let K : ℕ := S2.max' (hsupp_ne.image _)
    have hK_mem : K ∈ S2 := Finset.max'_mem S2 _
    obtain ⟨emax, hemax_supp, hemax_K⟩ := Finset.mem_image.mp hK_mem
    let etarget : Fin 3 →₀ ℕ := emax + Finsupp.single 0 (K * k_gap)
    have het2 : etarget 2 = K := by
      simp [etarget, hemax_K]
    have hZ2_at : (![MvPolynomial.X 0, MvPolynomial.X 1, Z] : Fin 3 → MvPolynomial (Fin 3) ℚ) 2 = Z := rfl
    have hcoeff_sum : (ψ P).coeff etarget = P.coeff emax := by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single emax]
      · dsimp only [ψ]
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        have hprod_3 : (∏ i ∈ emax.support, (![MvPolynomial.X 0, MvPolynomial.X 1, Z] i) ^ emax i) =
            MvPolynomial.monomial (Finsupp.single 0 (emax 0) + Finsupp.single 1 (emax 1)) 1 * Z ^ K := by
          have hsub : emax.support ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.prod_subset hsub (fun i _ hi => by
            have hz : emax i = 0 := by simpa [Finsupp.mem_support_iff] using hi
            rw [hz, pow_zero])]
          rw [Fin.prod_univ_three, hZ2_at]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hemax_K]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
        rw [hprod_3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
        have hle01 : Finsupp.single 0 (emax 0) + Finsupp.single 1 (emax 1) ≤ etarget := by
          intro j
          fin_cases j <;> simp [etarget]
        rw [if_pos hle01, one_mul]
        have hdiff_eq : etarget - (Finsupp.single 0 (emax 0) + Finsupp.single 1 (emax 1)) =
            Finsupp.single 0 (K * k_gap) + Finsupp.single 2 K := by
          ext j
          fin_cases j <;> simp [etarget, hemax_K]
        rw [hdiff_eq]
        have hd2 : ((Finsupp.single (0 : Fin 3) (K * k_gap) + Finsupp.single 2 K) : Fin 3 →₀ ℕ) 2 = K := by simp
        rw [(coeff_Z_pow_top k_gap R2 hR2_no2 K _).2 hd2, if_pos rfl, mul_one]
      · intro e he hne_emax
        dsimp only [ψ]
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        have hprod_3 : (∏ i ∈ e.support, (![MvPolynomial.X 0, MvPolynomial.X 1, Z] i) ^ e i) =
            MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) 1 * Z ^ (e 2) := by
          rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
            have hz : e i = 0 := by simpa [Finsupp.mem_support_iff] using hi
            rw [hz, pow_zero])]
          rw [Fin.prod_univ_three, hZ2_at]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
        rw [hprod_3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
        split_ifs with hle01
        · rw [one_mul]
          have he2_le : e 2 ≤ K := Finset.le_max' S2 (e 2) (Finset.mem_image_of_mem (fun m : Fin 3 →₀ ℕ => m 2) he)
          let d_rem := etarget - (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1))
          have hd_rem2 : d_rem 2 = K := by simp [d_rem, etarget, hemax_K]
          by_cases he2_K : e 2 = K
          · rw [(coeff_Z_pow_top k_gap R2 hR2_no2 (e 2) d_rem).2 (hd_rem2.trans he2_K.symm)]
            have hne_rem : d_rem ≠ Finsupp.single 0 (e 2 * k_gap) + Finsupp.single 2 (e 2) := by
              intro hrem_eq
              apply hne_emax
              ext j
              have hj_le := hle01 j
              have hj_eq := congrArg (fun f : Fin 3 →₀ ℕ => f j) hrem_eq
              fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                d_rem, etarget, he2_K, hemax_K,
                Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
                add_zero, zero_add] at hj_le hj_eq ⊢ <;> omega
            rw [if_neg hne_rem, mul_zero]
          · have hlt_K : e 2 < d_rem 2 := by omega
            rw [(coeff_Z_pow_top k_gap R2 hR2_no2 (e 2) d_rem).1 hlt_K, mul_zero]
        · exact mul_zero _
      · intro hno; exact (hno hemax_supp).elim
    rw [hP0, MvPolynomial.coeff_zero] at hcoeff_sum
    exact (MvPolynomial.mem_support_iff.mp hemax_supp) hcoeff_sum.symm
  intro A B hAB
  rw [← sub_eq_zero]
  exact hker (A - B) (by rw [map_sub, hAB, sub_self])

/- Denominator-clearing pullback under `ψ` -/
private lemma exists_psi_pullback (weights : Fin 3 → ℕ) (k_gap : ℕ)
    (R2 : MvPolynomial (Fin 3) ℚ)
    (hR2_hom : R2.IsWeightedHomogeneous weights (k_gap * weights 0 + weights 2))
    (hR2_no2 : ∀ e : Fin 3 →₀ ℕ, R2.coeff e ≠ 0 → e 2 = 0)
    (F : MvPolynomial (Fin 3) ℚ) (d : ℕ) (hF : F.IsWeightedHomogeneous weights d) :
    let wZ := k_gap * weights 0 + weights 2
    let wY : Fin 3 → ℕ := ![weights 0, weights 1, wZ]
    let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2]
    ∃ (K : ℕ) (P : MvPolynomial (Fin 3) ℚ),
      P.IsWeightedHomogeneous wY (d + K * k_gap * weights 0) ∧
      MvPolynomial.X 0 ^ (K * k_gap) * F = ψ P := by
  intro wZ wY ψ
  let K : ℕ := F.support.sup (fun e => e 2)
  have hR2_wY : R2.IsWeightedHomogeneous wY wZ := by
    intro e he
    have hwt := hR2_hom he
    have he2 := hR2_no2 e he
    rw [weight_eq_sum, Fin.sum_univ_three] at hwt ⊢
    simpa [wY, he2] using hwt
  have hψ_R2 : ψ R2 = R2 := by
    calc ψ R2 = MvPolynomial.aeval MvPolynomial.X R2 :=
          aeval_eq_of_no_var _ MvPolynomial.X R2 fun i hi => by
            fin_cases i
            · exact (hi rfl).elim
            · exact (hi rfl).elim
            · exact hR2_no2
      _ = R2 := MvPolynomial.aeval_X_left_apply R2
  let P : MvPolynomial (Fin 3) ℚ :=
    ∑ e ∈ F.support,
      MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ (e 0 + (K - e 2) * k_gap) *
        MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 + R2) ^ e 2
  refine ⟨K, P, ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    have he2_le : e 2 ≤ K := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 2) he
    have hwt := hF (MvPolynomial.mem_support_iff.mp he)
    rw [weight_eq_sum, Fin.sum_univ_three] at hwt
    have hc : (MvPolynomial.C (F.coeff e) : MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous wY 0 :=
      MvPolynomial.isWeightedHomogeneous_C _ _
    have hx0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ (e 0 + (K - e 2) * k_gap)).IsWeightedHomogeneous
        wY ((e 0 + (K - e 2) * k_gap) * weights 0) := by
      simpa [wY, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 0).pow _
    have hx1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ e 1).IsWeightedHomogeneous
        wY (e 1 * weights 1) := by
      simpa [wY, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 1).pow _
    have hx2R : ((MvPolynomial.X 2 + R2) ^ e 2).IsWeightedHomogeneous wY (e 2 * wZ) := by
      have hbase : (MvPolynomial.X 2 + R2).IsWeightedHomogeneous wY wZ := by
        simpa [wY] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 2).add hR2_wY
      simpa [smul_eq_mul] using hbase.pow (e 2)
    have hdeg_eq : 0 + (e 0 + (K - e 2) * k_gap) * weights 0 + e 1 * weights 1 + e 2 * wZ =
        d + K * k_gap * weights 0 := by
      dsimp only [wZ]
      have hsub_add : (K - e 2) * k_gap + e 2 * k_gap = K * k_gap := by
        rw [← Nat.add_mul, Nat.sub_add_cancel he2_le]
      calc 0 + (e 0 + (K - e 2) * k_gap) * weights 0 + e 1 * weights 1 +
            e 2 * (k_gap * weights 0 + weights 2)
          = (e 0 * weights 0 + e 1 * weights 1 + e 2 * weights 2) +
              ((K - e 2) * k_gap + e 2 * k_gap) * weights 0 := by ring
        _ = d + K * k_gap * weights 0 := by rw [hwt, hsub_add]
    have htot := ((hc.mul hx0).mul hx1).mul hx2R
    rwa [hdeg_eq] at htot
  · dsimp only [P]
    rw [map_sum]
    conv_lhs => rw [F.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he2_le : e 2 ≤ K := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 2) he
    simp only [map_mul, map_pow, map_add]
    have hψ0 : ψ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψ]
    have hψ1 : ψ (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [ψ]
    have hψ2 : ψ (MvPolynomial.X 2) + ψ R2 = MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 := by
      have : ψ (MvPolynomial.X 2) = MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2 := by simp [ψ]
      rw [this, hψ_R2]; ring
    have hψC : ψ (MvPolynomial.C (F.coeff e)) = MvPolynomial.C (F.coeff e) := by simp [ψ]
    rw [hψC, hψ0, hψ1, hψ2]
    have hmon_eq : MvPolynomial.monomial e (F.coeff e) =
        MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
      ext m'
      rw [MvPolynomial.coeff_monomial, mul_assoc, mul_assoc, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul,
        MvPolynomial.coeff_monomial]
      have he_eq : Finsupp.single 0 (e 0) + (Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2)) = e := by
        ext j; fin_cases j <;> simp
      rw [he_eq]; split_ifs <;> simp
    rw [hmon_eq, mul_pow]
    have hpow0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ (e 0 + (K - e 2) * k_gap) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap) ^ e 2 =
        MvPolynomial.X 0 ^ (K * k_gap) * MvPolynomial.X 0 ^ e 0 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have : (K - e 2) * k_gap + k_gap * e 2 = K * k_gap := by
        rw [mul_comm k_gap (e 2), ← Nat.add_mul, Nat.sub_add_cancel he2_le]
      omega
    calc MvPolynomial.X (0 : Fin 3) ^ (K * k_gap) *
          (MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2)
        = MvPolynomial.C (F.coeff e) * (MvPolynomial.X 0 ^ (K * k_gap) * MvPolynomial.X 0 ^ e 0) *
            MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by ring
      _ = MvPolynomial.C (F.coeff e) *
            (MvPolynomial.X 0 ^ (e 0 + (K - e 2) * k_gap) * (MvPolynomial.X 0 ^ k_gap) ^ e 2) *
            MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by rw [hpow0]
      _ = MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ (e 0 + (K - e 2) * k_gap) *
            MvPolynomial.X 1 ^ e 1 * ((MvPolynomial.X 0 ^ k_gap) ^ e 2 * MvPolynomial.X 2 ^ e 2) := by ring

/- Kernel of `pderiv 1` in `Fin 3` factors through `ι02 : Fin 2 →ₐ Fin 3` (`T 0 ↦ Y 0, T 1 ↦ Y 2`) -/
private noncomputable def iota02Hom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2]

private lemma pderiv1_iota02 (q : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.pderiv 1 (iota02Hom q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [iota02Hom]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j ih =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, mul_zero, add_zero]
    fin_cases j <;> simp [iota02Hom]

private lemma isWeightedHomogeneous_iota02 (w0 w1 wZ : ℕ)
    {q : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hq : q.IsWeightedHomogeneous ![w0, wZ] d) :
    (iota02Hom q).IsWeightedHomogeneous ![w0, w1, wZ] d := by
  rw [q.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
  have hwt := hq (MvPolynomial.mem_support_iff.mp he)
  rw [weight_eq_sum, Fin.sum_univ_two] at hwt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hwt
  dsimp only [iota02Hom]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod : (∏ i ∈ e.support, (![MvPolynomial.X 0, MvPolynomial.X 2] i : MvPolynomial (Fin 3) ℚ) ^ e i) =
      MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 2 ^ e 1 := by
    rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      have hz : e i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      rw [hz, pow_zero]), Fin.prod_univ_two]
    rfl
  rw [hprod, ← mul_assoc]
  have hc : (MvPolynomial.C (q.coeff e) : MvPolynomial (Fin 3) ℚ).IsWeightedHomogeneous ![w0, w1, wZ] 0 :=
    MvPolynomial.isWeightedHomogeneous_C _ _
  have hx0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ e 0).IsWeightedHomogeneous ![w0, w1, wZ] (e 0 * w0) := by
    simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![w0, w1, wZ] 0).pow (e 0)
  have hx2 : ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ^ e 1).IsWeightedHomogeneous ![w0, w1, wZ] (e 1 * wZ) := by
    simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![w0, w1, wZ] 2).pow (e 1)
  have hd_eq : 0 + e 0 * w0 + e 1 * wZ = d := by omega
  have htot := (hc.mul hx0).mul hx2
  rwa [hd_eq] at htot

private lemma exists_iota02_of_pderiv1_zero (w0 w1 wZ : ℕ)
    {P : MvPolynomial (Fin 3) ℚ} {d : ℕ}
    (hP_hom : P.IsWeightedHomogeneous ![w0, w1, wZ] d)
    (hpd1 : MvPolynomial.pderiv 1 P = 0) :
    ∃ q : MvPolynomial (Fin 2) ℚ,
      q.IsWeightedHomogeneous ![w0, wZ] d ∧ P = iota02Hom q := by
  have hno1 : ∀ e : Fin 3 →₀ ℕ, P.coeff e ≠ 0 → e 1 = 0 :=
    (pderiv_eq_zero_iff_no_var 1 P).mp hpd1
  let proj02 : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
  refine ⟨proj02 P, ?_, ?_⟩
  · rw [P.as_sum, map_sum]
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    have he_ne := MvPolynomial.mem_support_iff.mp he
    have he1 : e 1 = 0 := hno1 e he_ne
    have hwt := hP_hom he_ne
    rw [weight_eq_sum, Fin.sum_univ_three] at hwt
    have hw2_at : (![w0, w1, wZ] : Fin 3 → ℕ) 2 = wZ := rfl
    rw [hw2_at] at hwt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he1, zero_mul, add_zero] at hwt
    dsimp only [proj02]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hprod_eq : (∏ i ∈ e.support, (![MvPolynomial.X 0, 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℚ) ^ e i) =
        MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 2 := by
      rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
        have hz : e i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        rw [hz, pow_zero])]
      rw [Fin.prod_univ_three]
      simp [he1]
    rw [hprod_eq, ← mul_assoc]
    have hc : (MvPolynomial.C (P.coeff e) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous ![w0, wZ] 0 :=
      MvPolynomial.isWeightedHomogeneous_C _ _
    have hx0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ e 0).IsWeightedHomogeneous ![w0, wZ] (e 0 * w0) := by
      simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![w0, wZ] 0).pow (e 0)
    have hx1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ e 2).IsWeightedHomogeneous ![w0, wZ] (e 2 * wZ) := by
      simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![w0, wZ] 1).pow (e 2)
    have hd_eq : 0 + e 0 * w0 + e 2 * wZ = d := by omega
    have htot := (hc.mul hx0).mul hx1
    rwa [hd_eq] at htot
  · calc P = MvPolynomial.aeval MvPolynomial.X P := (MvPolynomial.aeval_X_left_apply P).symm
      _ = MvPolynomial.aeval (fun i => iota02Hom (![MvPolynomial.X 0, 0, MvPolynomial.X 1] i)) P := by
          refine aeval_eq_of_no_var _ _ P fun i hi => ?_
          fin_cases i
          · exfalso; apply hi; simp [iota02Hom]
          · exact hno1
          · exfalso; apply hi; simp [iota02Hom]
      _ = iota02Hom (proj02 P) := by
          have hcomp : ∀ Q : MvPolynomial (Fin 3) ℚ,
              iota02Hom (proj02 Q) = MvPolynomial.aeval (fun i => iota02Hom (![MvPolynomial.X 0, 0, MvPolynomial.X 1] i)) Q := by
            intro Q
            induction Q using MvPolynomial.induction_on with
            | C c => simp [proj02]
            | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
            | mul_X a j iha => rw [map_mul, map_mul, map_mul, iha]; simp [proj02]
          exact (hcomp P).symm

/- Decomposition of `![w0, wZ]`-homogeneous polynomials in `Fin 2` at `T 0 = 0` -/
private lemma decomp_w2Z_hom {w0 wZ : ℕ} (_hw0 : 0 < w0) (hwZ : 0 < wZ)
    (Z : MvPolynomial (Fin 3) ℚ) (γ : ℚ) (s : ℕ)
    (hpi0_Z : pi0Hom Z = MvPolynomial.C γ * MvPolynomial.X 0 ^ (s + 1))
    {q : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hq : q.IsWeightedHomogeneous ![w0, wZ] d) :
    let ψ2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, Z]
    ((d < w0 ∧ q = 0) ∨
      (w0 ≤ d ∧ ∃ q' : MvPolynomial (Fin 2) ℚ,
        q'.IsWeightedHomogeneous ![w0, wZ] (d - w0) ∧ q = MvPolynomial.X 0 * q')) ∨
    (∃ (ℓ : ℕ) (α : ℚ), α ≠ 0 ∧ ℓ * wZ = d ∧
      q.coeff (Finsupp.single 1 ℓ) = α ∧
      (∀ e : Fin 2 →₀ ℕ, q.coeff e ≠ 0 → e 0 = 0 → e = Finsupp.single 1 ℓ) ∧
      pi0Hom (ψ2 q) = MvPolynomial.C (α * γ ^ ℓ) * MvPolynomial.X 0 ^ (ℓ * (s + 1))) := by
  intro ψ2
  by_cases hex0 : ∃ e : Fin 2 →₀ ℕ, q.coeff e ≠ 0 ∧ e 0 = 0
  · right
    obtain ⟨e0, he0_ne, he0_0⟩ := hex0
    let ℓ : ℕ := e0 1
    let α : ℚ := q.coeff e0
    have hℓ_wt : ℓ * wZ = d := by
      have hwt := hq he0_ne
      rw [weight_eq_sum, Fin.sum_univ_two, he0_0] at hwt
      simpa [ℓ] using hwt
    have he0_eq : e0 = Finsupp.single 1 ℓ := by
      ext j; fin_cases j <;> simp [ℓ, he0_0]
    have huniq0 : ∀ e : Fin 2 →₀ ℕ, q.coeff e ≠ 0 → e 0 = 0 → e = Finsupp.single 1 ℓ := by
      intro e he_ne he_0
      have hwt := hq he_ne
      rw [weight_eq_sum, Fin.sum_univ_two, he_0] at hwt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at hwt
      have he1 : e 1 = ℓ := Nat.eq_of_mul_eq_mul_right hwZ (hwt.trans hℓ_wt.symm)
      ext j; fin_cases j <;> simp [he_0, he1]
    refine ⟨ℓ, α, he0_ne, hℓ_wt, by rw [← he0_eq], huniq0, ?_⟩
    conv_lhs => rw [q.as_sum, map_sum, map_sum]
    rw [Finset.sum_eq_single (Finsupp.single 1 ℓ)]
    · dsimp only [ψ2]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_single_index (by simp), Matrix.cons_val_one, Matrix.cons_val_zero,
        map_mul, map_pow, hpi0_Z]
      have hC_pi : pi0Hom (MvPolynomial.C (q.coeff (Finsupp.single 1 ℓ))) =
          MvPolynomial.C α := by
        rw [← he0_eq]; simp [pi0Hom, α]
      rw [hC_pi, mul_pow, ← pow_mul, mul_comm (s + 1) ℓ, ← mul_assoc, ← MvPolynomial.C_pow,
        ← MvPolynomial.C_mul]
    · intro e he hne_single
      have he_ne := MvPolynomial.mem_support_iff.mp he
      have he0_pos : e 0 ≠ 0 := fun hz => hne_single (huniq0 e he_ne hz)
      dsimp only [ψ2]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod, map_mul, map_prod]
      have hmem0 : (0 : Fin 2) ∈ e.support := Finsupp.mem_support_iff.mpr he0_pos
      have hprod0 : (∏ i ∈ e.support, pi0Hom ((![MvPolynomial.X 0, Z] i) ^ e i)) = 0 := by
        refine Finset.prod_eq_zero hmem0 ?_
        simp [pi0Hom, zero_pow he0_pos]
      rw [hprod0, mul_zero]
    · intro hno
      exfalso
      apply hno
      rw [← he0_eq]
      exact MvPolynomial.mem_support_iff.mpr he0_ne
  · left
    push Not at hex0
    have hpos0 : ∀ e ∈ q.support, 1 ≤ e 0 := by
      intro e he
      have hne0 := hex0 e (MvPolynomial.mem_support_iff.mp he)
      omega
    by_cases hlt : d < w0
    · refine Or.inl ⟨hlt, ?_⟩
      ext e
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have h1 := hpos0 e (MvPolynomial.mem_support_iff.mpr hne)
      have hwt := hq hne
      rw [weight_eq_sum, Fin.sum_univ_two] at hwt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hwt
      have hle_w0 : w0 ≤ e 0 * w0 := Nat.le_mul_of_pos_left _ h1
      omega
    · have hge := Nat.le_of_not_lt hlt
      let q' : MvPolynomial (Fin 2) ℚ :=
        ∑ e ∈ q.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (q.coeff e)
      refine Or.inr ⟨hge, q', ?_, ?_⟩
      · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
        have h1 := hpos0 e he
        have hwt := hq (MvPolynomial.mem_support_iff.mp he)
        refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
        have hadd : (e - Finsupp.single 0 1) + Finsupp.single 0 1 = e := by
          ext j; fin_cases j
          · simp; omega
          · simp
        have hsum : Finsupp.weight ![w0, wZ] (e - Finsupp.single 0 1) + w0 = d := by
          rw [← hwt]
          conv_rhs => rw [← hadd]
          rw [map_add, weight_single, Matrix.cons_val_zero, one_mul]
        omega
      · dsimp only [q']
        rw [Finset.mul_sum]
        conv_lhs => rw [q.as_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := hpos0 e he
        have hadd : Finsupp.single (0 : Fin 2) 1 + (e - Finsupp.single 0 1) = e := by
          ext j; fin_cases j
          · simp; omega
          · simp
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]

/- Subtracting `C (α_b / α_a) * T 1 ^ (ℓ_b - ℓ_a) * q_a` makes `q_b` divisible by `T 0` -/
private lemma sub_lead_div_X0 {w0 wZ : ℕ} (_hw0 : 0 < w0)
    {qa qb : MvPolynomial (Fin 2) ℚ} {da db ℓa ℓb : ℕ} {αa αb : ℚ}
    (hqa : qa.IsWeightedHomogeneous ![w0, wZ] da)
    (hqb : qb.IsWeightedHomogeneous ![w0, wZ] db)
    (hw0_le : w0 ≤ db)
    (hαa_ne : αa ≠ 0)
    (hℓa : ℓa * wZ = da) (hℓb : ℓb * wZ = db) (hℓ_le : ℓa ≤ ℓb)
    (hca : qa.coeff (Finsupp.single 1 ℓa) = αa)
    (hcb : qb.coeff (Finsupp.single 1 ℓb) = αb)
    (hua : ∀ e : Fin 2 →₀ ℕ, qa.coeff e ≠ 0 → e 0 = 0 → e = Finsupp.single 1 ℓa)
    (hub : ∀ e : Fin 2 →₀ ℕ, qb.coeff e ≠ 0 → e 0 = 0 → e = Finsupp.single 1 ℓb) :
    ∃ r : MvPolynomial (Fin 2) ℚ,
      r.IsWeightedHomogeneous ![w0, wZ] (db - w0) ∧
      qb - MvPolynomial.C (αb * αa⁻¹) * MvPolynomial.X 1 ^ (ℓb - ℓa) * qa =
        MvPolynomial.X 0 * r := by
  let diff := qb - MvPolynomial.C (αb * αa⁻¹) * MvPolynomial.X 1 ^ (ℓb - ℓa) * qa
  have hdiff_hom : diff.IsWeightedHomogeneous ![w0, wZ] db := by
    have hshift : (MvPolynomial.C (αb * αa⁻¹) * MvPolynomial.X 1 ^ (ℓb - ℓa) * qa).IsWeightedHomogeneous
        ![w0, wZ] db := by
      have hc : (MvPolynomial.C (αb * αa⁻¹) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous ![w0, wZ] 0 :=
        MvPolynomial.isWeightedHomogeneous_C _ _
      have hx1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (ℓb - ℓa)).IsWeightedHomogeneous
          ![w0, wZ] ((ℓb - ℓa) * wZ) := by
        simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ ![w0, wZ] 1).pow _
      have hd_eq : 0 + (ℓb - ℓa) * wZ + da = db := by
        rw [← hℓa, ← hℓb, zero_add, ← Nat.add_mul, Nat.sub_add_cancel hℓ_le]
      have htot := (hc.mul hx1).mul hqa
      rwa [hd_eq] at htot
    exact hqb.sub hshift
  have hno0 : ∀ e : Fin 2 →₀ ℕ, diff.coeff e ≠ 0 → e 0 ≠ 0 := by
    intro e he_ne he0
    apply he_ne
    dsimp only [diff]
    rw [MvPolynomial.coeff_sub, mul_assoc, MvPolynomial.coeff_C_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    by_cases he_b : e = Finsupp.single 1 ℓb
    · subst he_b
      have hle_s : Finsupp.single (1 : Fin 2) (ℓb - ℓa) ≤ Finsupp.single 1 ℓb := by
        intro j; fin_cases j <;> simp
      have hsub_s : Finsupp.single (1 : Fin 2) ℓb - Finsupp.single 1 (ℓb - ℓa) = Finsupp.single 1 ℓa := by
        ext j; fin_cases j
        · simp
        · simp; omega
      rw [if_pos hle_s, one_mul, hsub_s, hcb, hca, mul_assoc, inv_mul_cancel₀ hαa_ne, mul_one, sub_self]
    · have hqb_e : qb.coeff e = 0 := by
        by_contra hne; exact he_b (hub e hne he0)
      rw [hqb_e, zero_sub, neg_eq_zero]
      split_ifs with hle_s
      · rw [one_mul]
        have hqa_e : qa.coeff (e - Finsupp.single 1 (ℓb - ℓa)) = 0 := by
          by_contra hne
          have he0' : ((e - Finsupp.single 1 (ℓb - ℓa)) : Fin 2 →₀ ℕ) 0 = 0 := by
            simp [he0]
          have heq_a := hua _ hne he0'
          apply he_b
          ext j
          have hj_le := hle_s j
          have hj_eq := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq_a
          fin_cases j
          · simp [he0]
          · simp at hj_le hj_eq ⊢; omega
        rw [hqa_e, mul_zero]
      · exact mul_zero _
  let r : MvPolynomial (Fin 2) ℚ :=
    ∑ e ∈ diff.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (diff.coeff e)
  refine ⟨r, ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    have he_ne := MvPolynomial.mem_support_iff.mp he
    have h1 : 1 ≤ e 0 := Nat.pos_of_ne_zero (hno0 e he_ne)
    have hwt := hdiff_hom he_ne
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    have hadd : (e - Finsupp.single 0 1) + Finsupp.single 0 1 = e := by
      ext j; fin_cases j
      · simp; omega
      · simp
    have hsum : Finsupp.weight ![w0, wZ] (e - Finsupp.single 0 1) + w0 = db := by
      rw [← hwt]
      conv_rhs => rw [← hadd]
      rw [map_add, weight_single, Matrix.cons_val_zero, one_mul]
    omega
  · dsimp only [r]
    rw [Finset.mul_sum]
    change diff = _
    conv_lhs => rw [diff.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 : 1 ≤ e 0 := Nat.pos_of_ne_zero (hno0 e (MvPolynomial.mem_support_iff.mp he))
    have hadd : Finsupp.single (0 : Fin 2) 1 + (e - Finsupp.single 0 1) = e := by
      ext j; fin_cases j
      · simp; omega
      · simp
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]

/- Step 0: Factor `r2 = X 0 ^ m' * r2_tilde` and construct `Z_tilde` with its abstract properties -/
private lemma step0_construct_Z
    (weights : Fin 3 → ℕ) (hw0 : 0 < weights 0) (hw01 : weights 0 < weights 1) (hw12 : weights 1 < weights 2)
    (drop m : ℕ) (_hdrop : 0 < drop) (hdrop1 : drop ≤ weights 1) (hm_wt : m * weights 0 = weights 1 - drop)
    (r2 : MvPolynomial (Fin 3) ℚ) (hr2_ne : r2 ≠ 0)
    (hr2_hom : r2.IsWeightedHomogeneous weights (weights 2 - drop))
    (hr2_supp : ∀ e : Fin 3 →₀ ℕ, r2.coeff e ≠ 0 → e 2 = 0 ∧ e 0 < m) :
    ∃ (m' k_gap s : ℕ) (c2 γ : ℚ) (r2_tilde Z_tilde : MvPolynomial (Fin 3) ℚ),
      m' < m ∧ k_gap = m - m' ∧ 1 ≤ k_gap ∧ 1 ≤ s ∧ c2 ≠ 0 ∧ γ ≠ 0 ∧
      r2 = MvPolynomial.X 0 ^ m' * r2_tilde ∧
      pi0Hom r2_tilde = MvPolynomial.C c2 * MvPolynomial.X 0 ^ s ∧
      pi0Hom Z_tilde = MvPolynomial.C γ * MvPolynomial.X 0 ^ (s + 1) ∧
      Function.Injective
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] :
          MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ) ∧
      (∀ P : MvPolynomial (Fin 3) ℚ,
        let ψ := (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] :
          MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ)
        MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (ψ P) + r2 * MvPolynomial.pderiv 2 (ψ P) =
          MvPolynomial.X 0 ^ m * ψ (MvPolynomial.pderiv 1 P)) ∧
      (∀ (F : MvPolynomial (Fin 3) ℚ) (d : ℕ), F.IsWeightedHomogeneous weights d →
        ∃ (K : ℕ) (P : MvPolynomial (Fin 3) ℚ),
          P.IsWeightedHomogeneous ![weights 0, weights 1, k_gap * weights 0 + weights 2]
            (d + K * k_gap * weights 0) ∧
          MvPolynomial.X 0 ^ (K * k_gap) * F =
            MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] P) := by
  have hw1 : 0 < weights 1 := lt_trans hw0 hw01
  have hr2_supp_ne : r2.support.Nonempty := MvPolynomial.support_nonempty.mpr hr2_ne
  let S0_r2 : Finset ℕ := r2.support.image (fun e => e 0)
  let m' : ℕ := S0_r2.min' (hr2_supp_ne.image _)
  obtain ⟨emin, hemin_supp, hemin_m'_raw⟩ := Finset.mem_image.mp (Finset.min'_mem S0_r2 _)
  have hemin_m' : emin 0 = m' := hemin_m'_raw
  have hemin_ne : r2.coeff emin ≠ 0 := MvPolynomial.mem_support_iff.mp hemin_supp
  have hm'_lt_m : m' < m := by rw [← hemin_m']; exact (hr2_supp emin hemin_ne).2
  let k_gap : ℕ := m - m'
  have hk_gap_pos : 1 ≤ k_gap := by dsimp only [k_gap]; omega
  let dr2_t : ℕ := (weights 2 - drop) - m' * weights 0
  have hm'_wt_lt : m' * weights 0 < weights 2 - drop := by
    have hlt_m : m' * weights 0 < m * weights 0 := (Nat.mul_lt_mul_right hw0).mpr hm'_lt_m
    omega
  have hdr2_t_pos : 0 < dr2_t := by dsimp only [dr2_t]; omega
  let r2_tilde : MvPolynomial (Fin 3) ℚ :=
    ∑ e ∈ r2.support, MvPolynomial.monomial (e - Finsupp.single 0 m') (r2.coeff e)
  have hr2_eq : r2 = MvPolynomial.X 0 ^ m' * r2_tilde := by
    dsimp only [r2_tilde]
    rw [Finset.mul_sum]
    conv_lhs => rw [r2.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hm'_le : m' ≤ e 0 := Finset.min'_le S0_r2 (e 0) (Finset.mem_image_of_mem (fun v : Fin 3 →₀ ℕ => v 0) he)
    have hadd : Finsupp.single (0 : Fin 3) m' + (e - Finsupp.single 0 m') = e := by
      ext j; fin_cases j
      · simp; omega
      · simp
      · simp
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hadd]
  have hr2_t_hom : r2_tilde.IsWeightedHomogeneous weights dr2_t := by
    dsimp only [r2_tilde]
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    have hm'_le : m' ≤ e 0 := Finset.min'_le S0_r2 (e 0) (Finset.mem_image_of_mem (fun v : Fin 3 →₀ ℕ => v 0) he)
    have hwt := hr2_hom (MvPolynomial.mem_support_iff.mp he)
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    have hadd : (e - Finsupp.single 0 m') + Finsupp.single 0 m' = e := by
      ext j; fin_cases j
      · simp; omega
      · simp
      · simp
    have hsum : Finsupp.weight weights (e - Finsupp.single 0 m') + m' * weights 0 = weights 2 - drop := by
      rw [← hwt]
      conv_rhs => rw [← hadd]
      rw [map_add, weight_single]
    dsimp only [dr2_t]; omega
  have hr2_t_no2 : ∀ e : Fin 3 →₀ ℕ, r2_tilde.coeff e ≠ 0 → e 2 = 0 := by
    intro e he
    dsimp only [r2_tilde] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hue
    · rw [← hue, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Nat.sub_zero]
      exact (hr2_supp u (MvPolynomial.mem_support_iff.mp hu)).1
    · exact (hne rfl).elim
  let s : ℕ := emin 1
  let c2 : ℚ := r2.coeff emin
  have hc2_ne : c2 ≠ 0 := hemin_ne
  have hs_wt : s * weights 1 = dr2_t := by
    have hwt := hr2_hom hemin_ne
    have hemin2 : emin 2 = 0 := (hr2_supp emin hemin_ne).1
    rw [weight_eq_sum, Fin.sum_univ_three, hemin_m', hemin2, zero_mul, add_zero] at hwt
    dsimp only [s, dr2_t]; omega
  have hs_pos : 1 ≤ s := by
    by_contra h0; have hs0 : s = 0 := by omega
    rw [hs0, zero_mul] at hs_wt; omega
  have hr2_t_coeff_s : r2_tilde.coeff (Finsupp.single 1 s) = c2 := by
    dsimp only [r2_tilde]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single emin]
    · have heq_s : emin - Finsupp.single 0 m' = Finsupp.single 1 s := by
        have hemin2 : emin 2 = 0 := (hr2_supp emin hemin_ne).1
        ext j; fin_cases j <;> simp [hemin_m', s, hemin2]
      rw [heq_s, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro u hu hne_u
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hus
      · exfalso
        apply hne_u
        have hm'_le : m' ≤ u 0 := Finset.min'_le S0_r2 (u 0) (Finset.mem_image_of_mem (fun v : Fin 3 →₀ ℕ => v 0) hu)
        have hu2 : u 2 = 0 := (hr2_supp u (MvPolynomial.mem_support_iff.mp hu)).1
        have hemin2 : emin 2 = 0 := (hr2_supp emin hemin_ne).1
        ext j
        have hj := congrArg (fun g : Fin 3 →₀ ℕ => g j) hus
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · simp [hemin_m'] at hj ⊢; omega
        · simp [s] at hj; exact hj
        · rw [hu2, hemin2]
      · rfl
    · intro hno; exact (hno hemin_supp).elim
  have hpi0_r2_t : pi0Hom r2_tilde = MvPolynomial.C c2 * MvPolynomial.X 0 ^ s := by
    conv_lhs => rw [r2_tilde.as_sum, map_sum]
    rw [Finset.sum_eq_single (Finsupp.single 1 s)]
    · rw [hr2_t_coeff_s]; dsimp only [pi0Hom]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_single_index (by simp), Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro e he hne_s
      have he_ne := MvPolynomial.mem_support_iff.mp he
      have he2 : e 2 = 0 := hr2_t_no2 e he_ne
      have he0_ne : e 0 ≠ 0 := by
        intro he0
        apply hne_s
        have hwt := hr2_t_hom he_ne
        rw [weight_eq_sum, Fin.sum_univ_three, he0, he2, zero_mul, zero_mul, zero_add, add_zero] at hwt
        have he1 : e 1 = s := Nat.eq_of_mul_eq_mul_right hw1 (hwt.trans hs_wt.symm)
        ext j; fin_cases j <;> simp [he0, he1, he2]
      dsimp only [pi0Hom]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hprod0 : (∏ i ∈ e.support, (![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 0, MvPolynomial.X 1] i) ^ e i) = 0 := by
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he0_ne) ?_
        simp [zero_pow he0_ne]
      rw [hprod0, mul_zero]
    · intro hno
      exfalso; apply hno
      rw [MvPolynomial.mem_support_iff, hr2_t_coeff_s]
      exact hc2_ne
  let wZ : ℕ := k_gap * weights 0 + weights 2
  have hdr2_w1_eq : dr2_t + weights 1 = wZ := by
    dsimp only [dr2_t, wZ, k_gap]
    have h1 : m' * weights 0 < m * weights 0 := (Nat.mul_lt_mul_right hw0).mpr hm'_lt_m
    have h2 : (m - m') * weights 0 + m' * weights 0 = m * weights 0 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm'_lt_m)]
    omega
  obtain ⟨R2_tilde, hR2_hom_raw, hR2_pd1, hR2_no2_imp⟩ :=
    exists_antideriv_var1 weights r2_tilde dr2_t hr2_t_hom
  have hR2_hom : R2_tilde.IsWeightedHomogeneous weights wZ := by
    rwa [hdr2_w1_eq] at hR2_hom_raw
  have hR2_no2 : ∀ e : Fin 3 →₀ ℕ, R2_tilde.coeff e ≠ 0 → e 2 = 0 := hR2_no2_imp hr2_t_no2
  let γ : ℚ := -(c2 / ((s : ℚ) + 1))
  have hγ_ne : γ ≠ 0 := by
    dsimp only [γ]; rw [neg_ne_zero]; exact div_ne_zero hc2_ne (by positivity)
  have hpi0_R2 : pi0Hom R2_tilde = MvPolynomial.C (c2 / ((s : ℚ) + 1)) * MvPolynomial.X 0 ^ (s + 1) := by
    let target : MvPolynomial (Fin 2) ℚ := MvPolynomial.C (c2 / ((s : ℚ) + 1)) * MvPolynomial.X 0 ^ (s + 1)
    have hpd0_eq : MvPolynomial.pderiv 0 (pi0Hom R2_tilde - target) = 0 := by
      rw [map_sub, ← pi0_pderiv1, hR2_pd1, hpi0_r2_t]
      ext e
      dsimp only [target]
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow]
      by_cases he : e = Finsupp.single 0 s
      · subst he
        have hs1 : Finsupp.single (0 : Fin 2) s + Finsupp.single 0 1 = Finsupp.single 0 (s + 1) := by
          ext j; fin_cases j <;> simp
        rw [if_pos rfl, mul_one, hs1, if_pos rfl, mul_one]
        have hs_ne : ((s : ℚ) + 1) ≠ 0 := by positivity
        simp only [Finsupp.single_eq_same]
        rw [div_mul_cancel₀ _ hs_ne, sub_self]
      · have hne1 : e + Finsupp.single 0 1 ≠ Finsupp.single 0 (s + 1) := by
          intro h; apply he; ext j
          have hj := congrArg (fun g : Fin 2 →₀ ℕ => g j) h
          fin_cases j <;> simp at hj ⊢ <;> omega
        rw [if_neg (Ne.symm he), if_neg (Ne.symm hne1)]; ring
    have hpd1_eq : MvPolynomial.pderiv 1 (pi0Hom R2_tilde - target) = 0 := by
      have hpd2_R2 : MvPolynomial.pderiv 2 R2_tilde = 0 :=
        (pderiv_eq_zero_iff_no_var 2 R2_tilde).mpr hR2_no2
      have hpd1_t : MvPolynomial.pderiv 1 target = 0 := by
        apply (pderiv_eq_zero_iff_no_var 1 target).mpr
        intro e he; dsimp only [target] at he
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at he
        split_ifs at he with hes
        · subst hes; simp
        · exact (he (mul_zero _)).elim
      rw [map_sub, ← pi0_pderiv2, hpd2_R2, map_zero, hpd1_t, sub_self]
    have hno0 := (pderiv_eq_zero_iff_no_var 0 _).mp hpd0_eq
    have hno1 := (pderiv_eq_zero_iff_no_var 1 _).mp hpd1_eq
    have hpi0_coeff0 : ∀ h : MvPolynomial (Fin 3) ℚ, (pi0Hom h).coeff 0 = h.coeff 0 := by
      intro h
      induction h using MvPolynomial.induction_on with
      | C c => simp [pi0Hom]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p j ihp =>
        fin_cases j <;> simp [pi0Hom, MvPolynomial.coeff_mul_X']
    rw [← sub_eq_zero]
    ext e
    rw [MvPolynomial.coeff_zero]
    by_contra hne
    have he0 : e 0 = 0 := hno0 e hne
    have he1 : e 1 = 0 := hno1 e hne
    have he_z : e = 0 := by ext j; fin_cases j <;> simp [he0, he1]
    subst he_z
    apply hne
    rw [MvPolynomial.coeff_sub, hpi0_coeff0,
      coeff_zero_of_isWeightedHomogeneous_pos weights hR2_hom (by dsimp only [wZ]; omega)]
    change 0 - (MvPolynomial.C (c2 / ((s : ℚ) + 1)) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (s + 1)).coeff 0 = 0
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
      if_neg (by intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this),
      mul_zero, sub_self]
  let Z_tilde : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ k_gap * MvPolynomial.X 2 - R2_tilde
  have hpi0_Z : pi0Hom Z_tilde = MvPolynomial.C γ * MvPolynomial.X 0 ^ (s + 1) := by
    dsimp only [Z_tilde, γ]
    rw [map_sub, map_mul, map_pow,
      show pi0Hom (MvPolynomial.X 0) = 0 by simp [pi0Hom],
      zero_pow (Nat.ne_of_gt hk_gap_pos), zero_mul, zero_sub, hpi0_R2,
      MvPolynomial.C_neg, neg_mul]
  have hδ_Z : MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 Z_tilde + r2 * MvPolynomial.pderiv 2 Z_tilde = 0 := by
    dsimp only [Z_tilde]
    have hpd2_R2 : MvPolynomial.pderiv 2 R2_tilde = 0 :=
      (pderiv_eq_zero_iff_no_var 2 R2_tilde).mpr hR2_no2
    have hpd1_term : MvPolynomial.pderiv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap * MvPolynomial.X 2) = 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, zero_add]
      have h0 : MvPolynomial.pderiv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap) = 0 := by
        apply (pderiv_eq_zero_iff_no_var 1 _).mpr
        intro e he; rw [MvPolynomial.coeff_X_pow] at he
        split_ifs at he with h; · subst h; simp
        · exact (he rfl).elim
      rw [h0, mul_zero]
    have hpd2_term : MvPolynomial.pderiv 2 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap * MvPolynomial.X 2) =
        MvPolynomial.X 0 ^ k_gap := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X_self, mul_one]
      have h0 : MvPolynomial.pderiv 2 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ k_gap) = 0 := by
        apply (pderiv_eq_zero_iff_no_var 2 _).mpr
        intro e he; rw [MvPolynomial.coeff_X_pow] at he
        split_ifs at he with h; · subst h; simp
        · exact (he rfl).elim
      rw [h0, mul_zero, add_zero]
    rw [map_sub, map_sub, hpd1_term, hR2_pd1, hpd2_term, hpd2_R2, zero_sub, sub_zero, hr2_eq]
    have hpow_m : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m' * MvPolynomial.X 0 ^ k_gap =
        MvPolynomial.X 0 ^ m := by
      rw [← pow_add]; congr 1; dsimp only [k_gap]; omega
    calc MvPolynomial.X (0 : Fin 3) ^ m * -r2_tilde + MvPolynomial.X 0 ^ m' * r2_tilde * MvPolynomial.X 0 ^ k_gap
        = -(MvPolynomial.X 0 ^ m * r2_tilde) + (MvPolynomial.X 0 ^ m' * MvPolynomial.X 0 ^ k_gap) * r2_tilde := by ring
      _ = 0 := by rw [hpow_m]; ring
  refine ⟨m', k_gap, s, c2, γ, r2_tilde, Z_tilde, hm'_lt_m, rfl, hk_gap_pos, hs_pos, hc2_ne, hγ_ne,
    hr2_eq, hpi0_r2_t, hpi0_Z, psi_injective k_gap R2_tilde hR2_no2, ?_, ?_⟩
  · intro P ψ
    have hsum_δ : ∀ h, MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 h + r2 * MvPolynomial.pderiv 2 h =
        ∑ i : Fin 3, (![0, MvPolynomial.X 0 ^ m, r2] i) * MvPolynomial.pderiv i h := by
      intro h; rw [Fin.sum_univ_three]; simp
    rw [hsum_δ (ψ P), deriv_comp_aeval ![0, MvPolynomial.X 0 ^ m, r2] ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] P,
      Fin.sum_univ_three]
    have hv0 : ∑ i : Fin 3, (![0, MvPolynomial.X 0 ^ m, r2] i) * MvPolynomial.pderiv i (MvPolynomial.X 0) = 0 := by
      rw [Fin.sum_univ_three]; simp
    have hv1 : ∑ i : Fin 3, (![0, MvPolynomial.X 0 ^ m, r2] i) * MvPolynomial.pderiv i (MvPolynomial.X 1) =
        MvPolynomial.X 0 ^ m := by
      rw [Fin.sum_univ_three]; simp
    have hv2 : ∑ i : Fin 3, (![0, MvPolynomial.X 0 ^ m, r2] i) * MvPolynomial.pderiv i Z_tilde = 0 := by
      rw [← hsum_δ Z_tilde, hδ_Z]
    have hv2_at : (![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] : Fin 3 → _) 2 = Z_tilde := rfl
    rw [hv2_at]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1, hv2,
      mul_zero, zero_add, add_zero]
    exact mul_comm _ _
  · intro F d hF
    exact exists_psi_pullback weights k_gap R2_tilde hR2_hom hR2_no2 F d hF

/- Steps 1 & 2 (`f 0` and `f 1`) with `Z_tilde` opaque -/
private lemma step12_f0_f1
    (hMemSpanHomElim : ∀ {n : ℕ} (w : Fin n → ℕ)
      (g : Fin n → MvPolynomial (Fin n) ℚ) (dg : Fin n → ℕ),
      (∀ j, (g j).IsWeightedHomogeneous w (dg j)) →
      ∀ {h : MvPolynomial (Fin n) ℚ} {m : ℕ},
      h.IsWeightedHomogeneous w m →
      h ∈ Ideal.ofList (List.ofFn g) →
      h ∈ Ideal.span {p | ∃ j : Fin n, dg j ≤ m ∧ p = g j})
    (weights : Fin 3 → ℕ) (hw0 : 0 < weights 0) (_hw01 : weights 0 < weights 1) (hw12 : weights 1 < weights 2)
    (drop m m' k_gap s : ℕ) (hdrop : 0 < drop) (hdrop1 : drop ≤ weights 1) (hm_wt : m * weights 0 = weights 1 - drop)
    (_hm'_lt_m : m' < m) (γ : ℚ) (hγ_ne : γ ≠ 0)
    (r2 Z_tilde : MvPolynomial (Fin 3) ℚ)
    (hr2_hom : r2.IsWeightedHomogeneous weights (weights 2 - drop))
    (hpi0_Z : pi0Hom Z_tilde = MvPolynomial.C γ * MvPolynomial.X 0 ^ (s + 1))
    (hψ_inj : Function.Injective
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] :
        MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ))
    (hδ_ψ : ∀ P : MvPolynomial (Fin 3) ℚ,
      let ψ := (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] :
        MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ)
      MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (ψ P) + r2 * MvPolynomial.pderiv 2 (ψ P) =
        MvPolynomial.X 0 ^ m * ψ (MvPolynomial.pderiv 1 P))
    (hpull : ∀ (F : MvPolynomial (Fin 3) ℚ) (d : ℕ), F.IsWeightedHomogeneous weights d →
      ∃ (K : ℕ) (P : MvPolynomial (Fin 3) ℚ),
        P.IsWeightedHomogeneous ![weights 0, weights 1, k_gap * weights 0 + weights 2]
          (d + K * k_gap * weights 0) ∧
        MvPolynomial.X 0 ^ (K * k_gap) * F =
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] P)
    (f : Fin 3 → MvPolynomial (Fin 3) ℚ) (df : Fin 3 → ℕ)
    (_hdf0 : 0 < df 0) (hdf01 : df 0 ≤ df 1) (hdf12 : df 1 ≤ df 2)
    (hf_hom : ∀ j : Fin 3, (f j).IsWeightedHomogeneous weights (df j))
    (hno_only0 : ∀ j : Fin 3, ¬ (∀ e : Fin 3 →₀ ℕ, (f j).coeff e ≠ 0 → e 1 = 0 ∧ e 2 = 0))
    (hpres : ∀ j : Fin 3,
      MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (f j) + r2 * MvPolynomial.pderiv 2 (f j) ∈
        Ideal.ofList (List.ofFn f)) :
    let wZ := k_gap * weights 0 + weights 2
    let w2Z : Fin 2 → ℕ := ![weights 0, wZ]
    let ψ2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, Z_tilde]
    ∃ (a ℓ0 : ℕ) (α0 : ℚ) (g0_tilde g1_hat : MvPolynomial (Fin 2) ℚ) (Q1_final : MvPolynomial (Fin 3) ℚ),
      1 ≤ ℓ0 ∧ α0 ≠ 0 ∧ a * weights 0 + ℓ0 * wZ = df 0 ∧
      g0_tilde.IsWeightedHomogeneous w2Z (ℓ0 * wZ) ∧
      g1_hat.IsWeightedHomogeneous w2Z (df 1) ∧
      f 0 = MvPolynomial.X 0 ^ a * ψ2 g0_tilde ∧
      f 1 = Q1_final * ψ2 g0_tilde + ψ2 g1_hat := by
  intro wZ w2Z ψ2
  have hwZ_pos : 0 < wZ := by dsimp only [wZ]; omega
  let δ : MvPolynomial (Fin 3) ℚ → MvPolynomial (Fin 3) ℚ :=
    fun h => MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 h + r2 * MvPolynomial.pderiv 2 h
  let wY : Fin 3 → ℕ := ![weights 0, weights 1, wZ]
  let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde]
  have hδ_X0_pow_mul : ∀ (N : ℕ) (h : MvPolynomial (Fin 3) ℚ),
      δ (MvPolynomial.X 0 ^ N * h) = MvPolynomial.X 0 ^ N * δ h := by
    intro N h
    dsimp only [δ]
    have hp1 : MvPolynomial.pderiv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ N) = 0 := by
      apply (pderiv_eq_zero_iff_no_var 1 _).mpr
      intro e he; rw [MvPolynomial.coeff_X_pow] at he
      split_ifs at he with hs'; · subst hs'; simp
      · exact (he rfl).elim
    have hp2 : MvPolynomial.pderiv 2 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ N) = 0 := by
      apply (pderiv_eq_zero_iff_no_var 2 _).mpr
      intro e he; rw [MvPolynomial.coeff_X_pow] at he
      split_ifs at he with hs'; · subst hs'; simp
      · exact (he rfl).elim
    simp only [Derivation.leibniz, smul_eq_mul, hp1, hp2, mul_zero, add_zero]
    ring
  have hψ_iota02 : ∀ q : MvPolynomial (Fin 2) ℚ, ψ (iota02Hom q) = ψ2 q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ, ψ2, iota02Hom]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p j ihp =>
      rw [map_mul, map_mul, map_mul, ihp]
      fin_cases j <;> simp [ψ, ψ2, iota02Hom]
  have hδ_hom : ∀ {h : MvPolynomial (Fin 3) ℚ} {d : ℕ},
      h.IsWeightedHomogeneous weights d →
      (d < drop → δ h = 0) ∧
      (drop ≤ d → (δ h).IsWeightedHomogeneous weights (d - drop)) := by
    intro h d hh
    constructor
    · intro hlt
      dsimp only [δ]
      rw [isWeightedHomogeneous_pderiv_lt weights hh 1 (by omega),
        isWeightedHomogeneous_pderiv_lt weights hh 2 (by omega), mul_zero, mul_zero, add_zero]
    · intro hle
      dsimp only [δ]
      have ht1 : (MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 h).IsWeightedHomogeneous weights (d - drop) := by
        by_cases hd1 : d < weights 1
        · rw [isWeightedHomogeneous_pderiv_lt weights hh 1 hd1, mul_zero]
          exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
        · have hx0m : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m).IsWeightedHomogeneous
              weights (weights 1 - drop) := by
            rw [← hm_wt]; simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0).pow m
          have hpd := isWeightedHomogeneous_pderiv_ge weights hh 1 (Nat.le_of_not_lt hd1)
          have heq : (weights 1 - drop) + (d - weights 1) = d - drop := by omega
          have htot := hx0m.mul hpd; rwa [heq] at htot
      have ht2 : (r2 * MvPolynomial.pderiv 2 h).IsWeightedHomogeneous weights (d - drop) := by
        by_cases hd2 : d < weights 2
        · rw [isWeightedHomogeneous_pderiv_lt weights hh 2 hd2, mul_zero]
          exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
        · have hpd := isWeightedHomogeneous_pderiv_ge weights hh 2 (Nat.le_of_not_lt hd2)
          have heq : (weights 2 - drop) + (d - weights 2) = d - drop := by omega
          have htot := hr2_hom.mul hpd; rwa [heq] at htot
      exact ht1.add ht2
  have hδ_f0 : δ (f 0) = 0 := by
    by_cases hlt : df 0 < drop
    · exact (hδ_hom (hf_hom 0)).1 hlt
    · have hhom_d := (hδ_hom (hf_hom 0)).2 (Nat.le_of_not_lt hlt)
      have hspan := hMemSpanHomElim weights f df hf_hom hhom_d (hpres 0)
      have hempty : {p : MvPolynomial (Fin 3) ℚ | ∃ j : Fin 3, df j ≤ df 0 - drop ∧ p = f j} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro j hj
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj <;> omega
      rw [hempty, Ideal.span_empty, Ideal.mem_bot] at hspan
      exact hspan
  obtain ⟨K0, P0, hP0_hom, hP0_eq⟩ := hpull (f 0) (df 0) (hf_hom 0)
  have hpd1_P0 : MvPolynomial.pderiv 1 P0 = 0 := by
    have h0_eq : MvPolynomial.X 0 ^ m * ψ (MvPolynomial.pderiv 1 P0) = 0 := by
      rw [← hδ_ψ P0]
      change δ (ψ P0) = 0
      rw [← hP0_eq, hδ_X0_pow_mul, hδ_f0, mul_zero]
    have hψ_z : ψ (MvPolynomial.pderiv 1 P0) = 0 :=
      (mul_eq_zero.mp h0_eq).resolve_left (pow_ne_zero m (MvPolynomial.X_ne_zero 0))
    exact hψ_inj (hψ_z.trans (map_zero ψ).symm)
  obtain ⟨g0_init, hg0_init_hom, hP0_iota⟩ := exists_iota02_of_pderiv1_zero _ _ _ hP0_hom hpd1_P0
  have hf0_init : MvPolynomial.X 0 ^ (K0 * k_gap) * f 0 = ψ2 g0_init := by
    rw [← hψ_iota02, ← hP0_iota]; exact hP0_eq
  have hcancel_X0_psi2 : ∀ (N : ℕ) (F : MvPolynomial (Fin 3) ℚ) (dF : ℕ)
      (g : MvPolynomial (Fin 2) ℚ),
      g.IsWeightedHomogeneous w2Z (dF + N * weights 0) →
      MvPolynomial.X 0 ^ N * F = ψ2 g →
      ∃ g' : MvPolynomial (Fin 2) ℚ, g'.IsWeightedHomogeneous w2Z dF ∧ F = ψ2 g' := by
    intro N
    induction N with
    | zero =>
      intro F dF g hg hF
      exact ⟨g, by simpa using hg, by simpa using hF⟩
    | succ N ih =>
      intro F dF g hg hF
      rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hg with (⟨hlt, _⟩ | ⟨_, g', hg'_hom, rfl⟩) |
          ⟨ℓ, α, hα_ne, _, _, _, hpi0_g⟩
      · rw [Nat.succ_mul] at hlt; omega
      · have hmul : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ N * F) = MvPolynomial.X 0 * ψ2 g' := by
          calc MvPolynomial.X (0 : Fin 3) * (MvPolynomial.X 0 ^ N * F)
              = MvPolynomial.X 0 ^ (N + 1) * F := by rw [pow_succ']; ring
            _ = ψ2 (MvPolynomial.X 0 * g') := hF
            _ = MvPolynomial.X 0 * ψ2 g' := by rw [map_mul]; simp [ψ2]
        have hF' : MvPolynomial.X 0 ^ N * F = ψ2 g' := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hmul
        have hd_eq : dF + (N + 1) * weights 0 - weights 0 = dF + N * weights 0 := by
          rw [Nat.succ_mul]; omega
        rw [hd_eq] at hg'_hom
        exact ih F dF g' hg'_hom hF'
      · exfalso
        have hpi := congrArg pi0Hom hF
        rw [map_mul, map_pow] at hpi
        have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
        rw [hX0, zero_pow (Nat.succ_ne_zero N), zero_mul, hpi0_g] at hpi
        have hne_c : α * γ ^ ℓ ≠ 0 := mul_ne_zero hα_ne (pow_ne_zero ℓ hγ_ne)
        have hc_eq := congrArg (MvPolynomial.coeff (Finsupp.single 0 (ℓ * (s + 1)))) hpi
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
          if_pos rfl, mul_one] at hc_eq
        exact hne_c hc_eq.symm
  obtain ⟨g0, hg0_hom, hf0_g0⟩ := hcancel_X0_psi2 (K0 * k_gap) (f 0) (df 0) g0_init hg0_init_hom hf0_init
  have hfactor_T0 : ∀ (dg : ℕ) (g : MvPolynomial (Fin 2) ℚ),
      g ≠ 0 → g.IsWeightedHomogeneous w2Z dg →
      ∃ (a ℓ : ℕ) (α : ℚ) (gtilde : MvPolynomial (Fin 2) ℚ),
        α ≠ 0 ∧ a * weights 0 + ℓ * wZ = dg ∧
        gtilde.IsWeightedHomogeneous w2Z (ℓ * wZ) ∧
        g = MvPolynomial.X 0 ^ a * gtilde ∧
        gtilde.coeff (Finsupp.single 1 ℓ) = α ∧
        (∀ e : Fin 2 →₀ ℕ, gtilde.coeff e ≠ 0 → e 0 = 0 → e = Finsupp.single 1 ℓ) ∧
        pi0Hom (ψ2 gtilde) = MvPolynomial.C (α * γ ^ ℓ) * MvPolynomial.X 0 ^ (ℓ * (s + 1)) := by
    intro dg
    induction dg using Nat.strong_induction_on with
    | h dg ih =>
      intro g hg_ne hg_hom
      rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hg_hom with
          (⟨_, rfl⟩ | ⟨hge_w0, g', hg'_hom, rfl⟩) | ⟨ℓ, α, hα_ne, hℓ_wt, hc_eq, huniq, hpi0_eq⟩
      · exact (hg_ne rfl).elim
      · have hg'_ne : g' ≠ 0 := fun hz => hg_ne (by simp [hz])
        obtain ⟨a, ℓ, α, gtilde, hα_ne, hsum_d, hgt_hom, hg'_eq, hc_eq, huniq, hpi0_eq⟩ :=
          ih (dg - weights 0) (by omega) g' hg'_ne hg'_hom
        refine ⟨a + 1, ℓ, α, gtilde, hα_ne, ?_, hgt_hom, ?_, hc_eq, huniq, hpi0_eq⟩
        · rw [Nat.succ_mul]; omega
        · rw [hg'_eq, pow_succ']; ring
      · refine ⟨0, ℓ, α, g, hα_ne, by omega, by rwa [hℓ_wt], by simp, hc_eq, huniq, hpi0_eq⟩
  have hf0_ne : f 0 ≠ 0 := fun hz => hno_only0 0 (fun e he => by simp [hz] at he)
  have hg0_ne : g0 ≠ 0 := fun hz => hf0_ne (by rw [hf0_g0, hz, map_zero])
  obtain ⟨a, ℓ0, α0, g0_tilde, hα0_ne, ha_ℓ0_wt, hg0t_hom, hg0_eq, hg0t_coeff, hg0t_uniq, hpi0_u0⟩ :=
    hfactor_T0 (df 0) g0 hg0_ne hg0_hom
  let u0 : MvPolynomial (Fin 3) ℚ := ψ2 g0_tilde
  have hf0_u0 : f 0 = MvPolynomial.X 0 ^ a * u0 := by
    rw [hf0_g0, hg0_eq, map_mul, map_pow]
    have h0 : ψ2 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψ2]
    rw [h0]
  have hℓ0_pos : 1 ≤ ℓ0 := by
    by_contra h0
    have hℓ0_z : ℓ0 = 0 := by omega
    subst hℓ0_z
    have hg0t_const : g0_tilde = MvPolynomial.C α0 := by
      ext e
      by_cases he : e = 0
      · subst he; simpa using hg0t_coeff
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
        by_contra hne
        have hwt := hg0t_hom hne
        rw [weight_eq_sum, Fin.sum_univ_two] at hwt
        simp only [w2Z, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_mul] at hwt
        apply he; ext j; fin_cases j <;> simp <;> nlinarith
    apply hno_only0 0
    intro e he
    have hf0_mono : f 0 = MvPolynomial.C α0 * MvPolynomial.X 0 ^ a := by
      rw [hf0_u0]; dsimp only [u0]
      rw [hg0t_const, show ψ2 (MvPolynomial.C α0) = MvPolynomial.C α0 by simp [ψ2], mul_comm]
    rw [hf0_mono, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at he
    split_ifs at he with hea
    · subst hea; simp
    · exact (he (mul_zero _)).elim
  have hex_h : ∃ (h : MvPolynomial (Fin 3) ℚ) (dh : ℕ),
      h.IsWeightedHomogeneous weights dh ∧ δ (f 1) = h * f 0 ∧
      (h ≠ 0 → drop ≤ df 1 ∧ df 1 - drop = dh + df 0) := by
    by_cases hlt : df 1 < drop
    · exact ⟨0, 0, MvPolynomial.isWeightedHomogeneous_zero _ _ _,
        by rw [(hδ_hom (hf_hom 1)).1 hlt, zero_mul], fun h => (h rfl).elim⟩
    · have hge_dr := Nat.le_of_not_lt hlt
      have hhom_d := (hδ_hom (hf_hom 1)).2 hge_dr
      have hspan := hMemSpanHomElim weights f df hf_hom hhom_d (hpres 1)
      have hsub : {p : MvPolynomial (Fin 3) ℚ | ∃ j : Fin 3, df j ≤ df 1 - drop ∧ p = f j} ⊆ {f 0} := by
        rintro p ⟨j, hj, rfl⟩
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · rfl
        · omega
        · omega
      have hmem0 : δ (f 1) ∈ Ideal.span {f 0} := Ideal.span_mono hsub hspan
      rw [Ideal.mem_span_singleton] at hmem0
      obtain ⟨h_raw, hh_raw⟩ := hmem0
      by_cases hlt0 : df 1 - drop < df 0
      · have hδ1_z : δ (f 1) = 0 := by
          have hc := congrArg (MvPolynomial.weightedHomogeneousComponent weights (df 1 - drop)) hh_raw
          rw [hhom_d.weightedHomogeneousComponent_same] at hc
          rw [hc]
          ext e
          rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with hwt
          · rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            by_cases hx1 : (f 0).coeff x.1 = 0
            · simp [hx1]
            · exfalso
              have hw_x1 := hf_hom 0 hx1
              have hw_sum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = df 1 - drop := by
                rw [← map_add, hadd, hwt]
              omega
          · rfl
        exact ⟨0, 0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, by rw [hδ1_z, zero_mul],
          fun h => (h rfl).elim⟩
      · let dh := (df 1 - drop) - df 0
        let h := MvPolynomial.weightedHomogeneousComponent weights dh h_raw
        refine ⟨h, dh, MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous dh h_raw, ?_,
          fun _ => ⟨hge_dr, by dsimp only [dh]; omega⟩⟩
        have hh_comm : δ (f 1) = h_raw * f 0 := by rw [hh_raw, mul_comm]
        have hc := congrArg (MvPolynomial.weightedHomogeneousComponent weights (df 1 - drop)) hh_comm
        rw [hhom_d.weightedHomogeneousComponent_same] at hc
        rw [hc]
        ext e
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases hwt_e : Finsupp.weight weights e = df 1 - drop
        · rw [if_pos hwt_e, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hx2 : (f 0).coeff x.2 = 0
          · simp [hx2]
          · have hw2_eq := hf_hom 0 hx2
            have hw1_eq : Finsupp.weight weights x.1 = dh := by
              have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = df 1 - drop := by
                rw [← map_add, hadd, hwt_e]
              dsimp only [dh]; omega
            dsimp only [h]
            rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hw1_eq]
        · rw [if_neg hwt_e, MvPolynomial.coeff_mul]; symm
          refine Finset.sum_eq_zero fun x hx => ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hx2 : (f 0).coeff x.2 = 0
          · simp [hx2]
          · dsimp only [h]
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            split_ifs with hw1_eq
            · exfalso; apply hwt_e
              have hw2_eq := hf_hom 0 hx2
              rw [← hadd, map_add, hw1_eq, hw2_eq]; dsimp only [dh]; omega
            · simp
  obtain ⟨h_f1, dh, hh_hom, hδ_f1, hdh_eq⟩ := hex_h
  obtain ⟨K1, P1, hP1_hom, hP1_eq⟩ := hpull (f 1) (df 1) (hf_hom 1)
  obtain ⟨Kh, Ph, hPh_hom, hPh_eq⟩ := hpull h_f1 dh hh_hom
  let N1 : ℕ := (K1 + Kh) * k_gap
  let P1_ext : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ (Kh * k_gap) * P1
  have hP1_ext_hom : P1_ext.IsWeightedHomogeneous wY (df 1 + N1 * weights 0) := by
    have hx : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ (Kh * k_gap)).IsWeightedHomogeneous
        wY (Kh * k_gap * weights 0) := by
      simpa [wY, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 0).pow _
    have heq : Kh * k_gap * weights 0 + (df 1 + K1 * k_gap * weights 0) = df 1 + N1 * weights 0 := by
      dsimp only [N1]; ring
    have htot := hx.mul hP1_hom; rwa [heq] at htot
  have hP1_ext_eq : MvPolynomial.X 0 ^ N1 * f 1 = ψ P1_ext := by
    dsimp only [P1_ext, N1, ψ]
    rw [map_mul, map_pow, show (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] :
      MvPolynomial (Fin 3) ℚ →ₐ[ℚ] _) (MvPolynomial.X 0) = MvPolynomial.X 0 by simp, ← hP1_eq]
    rw [Nat.add_mul, pow_add]; ring
  have hex_g1_init : ∃ (Q1_init : MvPolynomial (Fin 3) ℚ) (g1_init : MvPolynomial (Fin 2) ℚ),
      g1_init.IsWeightedHomogeneous w2Z (df 1 + (N1 + m) * weights 0) ∧
      MvPolynomial.X 0 ^ (N1 + m) * f 1 = Q1_init * u0 + ψ2 g1_init := by
    by_cases hh_z : h_f1 = 0
    · have hδ1_0 : δ (f 1) = 0 := by rw [hδ_f1, hh_z, zero_mul]
      have hpd1_P1 : MvPolynomial.pderiv 1 P1_ext = 0 := by
        have h0_eq : MvPolynomial.X 0 ^ m * ψ (MvPolynomial.pderiv 1 P1_ext) = 0 := by
          rw [← hδ_ψ P1_ext]
          change δ (ψ P1_ext) = 0
          rw [← hP1_ext_eq, hδ_X0_pow_mul, hδ1_0, mul_zero]
        exact hψ_inj (((mul_eq_zero.mp h0_eq).resolve_left
          (pow_ne_zero m (MvPolynomial.X_ne_zero 0))).trans (map_zero ψ).symm)
      obtain ⟨g1_0, hg1_0_hom, hP1_iota⟩ := exists_iota02_of_pderiv1_zero _ _ _ hP1_ext_hom hpd1_P1
      refine ⟨0, MvPolynomial.X 0 ^ m * g1_0, ?_, ?_⟩
      · have hx : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ m).IsWeightedHomogeneous w2Z (m * weights 0) := by
          simpa [w2Z, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ w2Z 0).pow m
        have heq : m * weights 0 + (df 1 + N1 * weights 0) = df 1 + (N1 + m) * weights 0 := by ring
        have htot := hx.mul hg1_0_hom; rwa [heq] at htot
      · rw [zero_mul, zero_add, map_mul, map_pow, show ψ2 (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [ψ2],
          ← hψ_iota02, ← hP1_iota, ← hP1_ext_eq, pow_add]
        ring
    · obtain ⟨hdr_df1, hdf1_eq⟩ := hdh_eq hh_z
      let B_rhs : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ (K1 * k_gap + a) * Ph
      have hB_hom : B_rhs.IsWeightedHomogeneous wY (dh + (N1 + a) * weights 0) := by
        have hx : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ (K1 * k_gap + a)).IsWeightedHomogeneous
            wY ((K1 * k_gap + a) * weights 0) := by
          simpa [wY, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 0).pow _
        have heq : (K1 * k_gap + a) * weights 0 + (dh + Kh * k_gap * weights 0) = dh + (N1 + a) * weights 0 := by
          dsimp only [N1]; ring
        have htot := hx.mul hPh_hom; rwa [heq] at htot
      obtain ⟨Q_H, hQH_hom, hQH_pd1, _⟩ := exists_antideriv_var1 wY B_rhs _ hB_hom
      have hpd_diff : MvPolynomial.pderiv 1
          (MvPolynomial.X 0 ^ m * P1_ext - Q_H * iota02Hom g0_tilde) = 0 := by
        have hψ_rhs : ψ (MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 P1_ext) =
            ψ (B_rhs * iota02Hom g0_tilde) := by
          rw [map_mul, map_pow, show ψ (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [ψ]]
          rw [← hδ_ψ P1_ext]
          change δ (ψ P1_ext) = _
          rw [← hP1_ext_eq, hδ_X0_pow_mul, hδ_f1, hf0_u0]
          dsimp only [B_rhs, N1, u0]
          rw [map_mul, map_mul, map_pow, show ψ (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [ψ],
            hψ_iota02]
          change _ = _ * (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, Z_tilde] Ph) * _
          rw [← hPh_eq, Nat.add_mul, pow_add, pow_add]; ring
        have hpd_eq := hψ_inj hψ_rhs
        have hp0_m : MvPolynomial.pderiv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m) = 0 := by
          apply (pderiv_eq_zero_iff_no_var 1 _).mpr
          intro e he; rw [MvPolynomial.coeff_X_pow] at he
          split_ifs at he with hs'; · subst hs'; simp
          · exact (he rfl).elim
        have hterm1 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ m * P1_ext) =
            MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 P1_ext := by
          simp only [Derivation.leibniz, smul_eq_mul, hp0_m, mul_zero, add_zero]
        have hterm2 : MvPolynomial.pderiv 1 (Q_H * iota02Hom g0_tilde) =
            B_rhs * iota02Hom g0_tilde := by
          simp only [Derivation.leibniz, smul_eq_mul, pderiv1_iota02, hQH_pd1,
            mul_zero, zero_add]
          ring
        rw [map_sub, hterm1, hterm2, hpd_eq, sub_self]
      have hdiff_hom : (MvPolynomial.X 0 ^ m * P1_ext - Q_H * iota02Hom g0_tilde).IsWeightedHomogeneous
          wY (df 1 + (N1 + m) * weights 0) := by
        have h1_hom : (MvPolynomial.X 0 ^ m * P1_ext).IsWeightedHomogeneous wY (df 1 + (N1 + m) * weights 0) := by
          have hx : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m).IsWeightedHomogeneous wY (m * weights 0) := by
            simpa [wY, smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ wY 0).pow m
          have heq : m * weights 0 + (df 1 + N1 * weights 0) = df 1 + (N1 + m) * weights 0 := by ring
          have htot := hx.mul hP1_ext_hom; rwa [heq] at htot
        have h2_hom : (Q_H * iota02Hom g0_tilde).IsWeightedHomogeneous wY (df 1 + (N1 + m) * weights 0) := by
          have hiota_hom : (iota02Hom g0_tilde).IsWeightedHomogeneous wY (ℓ0 * wZ) :=
            isWeightedHomogeneous_iota02 (weights 0) (weights 1) wZ hg0t_hom
          have hQH_hom' : Q_H.IsWeightedHomogeneous wY (dh + (N1 + a) * weights 0 + weights 1) := by
            simpa [wY] using hQH_hom
          have hd_sum : (dh + (N1 + a) * weights 0 + weights 1) + ℓ0 * wZ =
              df 1 + (N1 + m) * weights 0 := by
            have hadd_a : (N1 + a) * weights 0 = N1 * weights 0 + a * weights 0 := Nat.add_mul _ _ _
            have hadd_m : (N1 + m) * weights 0 = N1 * weights 0 + m * weights 0 := Nat.add_mul _ _ _
            rw [hadd_a, hadd_m]
            omega
          have htot := hQH_hom'.mul hiota_hom; rwa [hd_sum] at htot
        exact h1_hom.sub h2_hom
      obtain ⟨g1_init, hg1_hom, hdiff_eq⟩ := exists_iota02_of_pderiv1_zero _ _ _ hdiff_hom hpd_diff
      refine ⟨ψ Q_H, g1_init, hg1_hom, ?_⟩
      have hψ_diff := congrArg ψ hdiff_eq
      rw [map_sub, map_mul, map_pow, show ψ (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [ψ],
        ← hP1_ext_eq, map_mul, hψ_iota02, hψ_iota02] at hψ_diff
      dsimp only [u0]
      rw [pow_add]; linear_combination hψ_diff
  obtain ⟨Q1_init, g1_init, hg1_init_hom, hf1_init⟩ := hex_g1_init
  have hstep_div_one : ∀ (V A B : MvPolynomial (Fin 3) ℚ) (ra qb : MvPolynomial (Fin 2) ℚ)
      (ℓb : ℕ) (αb : ℚ),
      αb ≠ 0 →
      pi0Hom (ψ2 qb) = MvPolynomial.C (αb * γ ^ ℓb) * MvPolynomial.X 0 ^ (ℓb * (s + 1)) →
      MvPolynomial.X 0 * V = A * ψ2 (MvPolynomial.X 0 * ra) + B * ψ2 qb →
      ∃ B' : MvPolynomial (Fin 3) ℚ, V = A * ψ2 ra + B' * ψ2 qb := by
    intro V A B ra qb ℓb αb hαb_ne hpi_qb heq_V
    have hψ2_X0 : ψ2 (MvPolynomial.X 0 * ra) = MvPolynomial.X 0 * ψ2 ra := by
      rw [map_mul]; simp [ψ2]
    rw [hψ2_X0] at heq_V
    have hpi_B : pi0Hom B = 0 := by
      have hpi := congrArg pi0Hom heq_V
      simp only [map_mul, map_add] at hpi
      have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
      simp only [hX0, hpi_qb, zero_mul, mul_zero, zero_add] at hpi
      have hqb_ne : MvPolynomial.C (αb * γ ^ ℓb) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (ℓb * (s + 1)) ≠ 0 := by
        intro hz
        have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 (ℓb * (s + 1)))) hz
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
          if_pos rfl, mul_one] at hc
        exact mul_ne_zero hαb_ne (pow_ne_zero ℓb hγ_ne) hc
      exact (mul_eq_zero.mp hpi.symm).resolve_right hqb_ne
    obtain ⟨B', hB'⟩ := Ideal.mem_span_singleton.mp ((pi0_eq_zero_iff_mem_span_X0 B).mp hpi_B)
    refine ⟨B', ?_⟩
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3))
    rw [heq_V, hB']; ring
  have hcancel_f1 : ∀ (k : ℕ) (Q : MvPolynomial (Fin 3) ℚ) (g : MvPolynomial (Fin 2) ℚ),
      g.IsWeightedHomogeneous w2Z (df 1 + k * weights 0) →
      MvPolynomial.X 0 ^ k * f 1 = Q * u0 + ψ2 g →
      ∃ (Q' : MvPolynomial (Fin 3) ℚ) (g' : MvPolynomial (Fin 2) ℚ),
        g'.IsWeightedHomogeneous w2Z (df 1) ∧ f 1 = Q' * u0 + ψ2 g' := by
    intro k
    induction k with
    | zero =>
      intro Q g hg hf1
      exact ⟨Q, g, by simpa using hg, by simpa using hf1⟩
    | succ k ih =>
      intro Q g hg hf1
      have hge_w0 : weights 0 ≤ df 1 + (k + 1) * weights 0 := by
        rw [Nat.succ_mul]; omega
      have hd_sub : df 1 + (k + 1) * weights 0 - weights 0 = df 1 + k * weights 0 := by
        rw [Nat.succ_mul]; omega
      rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hg with
          (⟨hlt, _⟩ | ⟨_, g', hg'_hom, rfl⟩) | ⟨ℓ, α, hα_ne, hℓ_wt, hc_eq, huniq, hpi0_g⟩
      · omega
      · have hV : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ k * f 1) =
            1 * ψ2 (MvPolynomial.X 0 * g') + Q * ψ2 g0_tilde := by
          calc MvPolynomial.X (0 : Fin 3) * (MvPolynomial.X 0 ^ k * f 1)
              = MvPolynomial.X 0 ^ (k + 1) * f 1 := by rw [pow_succ']; ring
            _ = Q * u0 + ψ2 (MvPolynomial.X 0 * g') := hf1
            _ = 1 * ψ2 (MvPolynomial.X 0 * g') + Q * ψ2 g0_tilde := by dsimp only [u0]; ring
        obtain ⟨Q', hQ'_eq⟩ := hstep_div_one (MvPolynomial.X 0 ^ k * f 1) 1 Q g' g0_tilde ℓ0 α0 hα0_ne hpi0_u0 hV
        rw [hd_sub] at hg'_hom
        exact ih Q' g' hg'_hom (by dsimp only [u0]; linear_combination hQ'_eq)
      · have hℓ0_le_ℓ : ℓ0 ≤ ℓ := by
          by_contra hnot_le
          have hlt_ℓ : ℓ < ℓ0 := by omega
          have hlt_pow : ℓ * (s + 1) < ℓ0 * (s + 1) := (Nat.mul_lt_mul_right (Nat.succ_pos s)).mpr hlt_ℓ
          have hpi := congrArg pi0Hom hf1
          simp only [map_mul, map_pow, map_add] at hpi
          have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
          dsimp only [u0] at hpi
          rw [hX0, zero_pow (Nat.succ_ne_zero k), zero_mul, hpi0_u0, hpi0_g] at hpi
          have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 (ℓ * (s + 1)))) hpi
          rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X_pow, if_pos rfl, mul_one] at hc
          have hfirst_z : (pi0Hom Q * (MvPolynomial.C (α0 * γ ^ ℓ0) *
              MvPolynomial.X 0 ^ (ℓ0 * (s + 1)))).coeff (Finsupp.single 0 (ℓ * (s + 1))) = 0 := by
            have hcomm : pi0Hom Q * (MvPolynomial.C (α0 * γ ^ ℓ0) * MvPolynomial.X 0 ^ (ℓ0 * (s + 1))) =
                MvPolynomial.monomial (Finsupp.single 0 (ℓ0 * (s + 1))) 1 *
                  (pi0Hom Q * MvPolynomial.C (α0 * γ ^ ℓ0)) := by
              rw [MvPolynomial.X_pow_eq_monomial]; ring
            rw [hcomm, MvPolynomial.coeff_monomial_mul', if_neg]
            intro hle_s
            have h0_le := hle_s 0
            simp only [Finsupp.single_eq_same] at h0_le
            omega
          rw [hfirst_z, zero_add] at hc
          exact mul_ne_zero hα_ne (pow_ne_zero ℓ hγ_ne) hc.symm
        obtain ⟨g', hg'_hom, hsub_g⟩ := sub_lead_div_X0 hw0 hg0t_hom hg hge_w0 hα0_ne rfl hℓ_wt
          hℓ0_le_ℓ hg0t_coeff hc_eq hg0t_uniq huniq
        let Q_adj := Q + MvPolynomial.C (α * α0⁻¹) * Z_tilde ^ (ℓ - ℓ0)
        have hψ2_shift : ψ2 (MvPolynomial.C (α * α0⁻¹) * MvPolynomial.X 1 ^ (ℓ - ℓ0) * g0_tilde) =
            MvPolynomial.C (α * α0⁻¹) * Z_tilde ^ (ℓ - ℓ0) * u0 := by
          simp [ψ2, u0]
        have hV : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ k * f 1) =
            1 * ψ2 (MvPolynomial.X 0 * g') + Q_adj * ψ2 g0_tilde := by
          have hg_eq : ψ2 g = MvPolynomial.C (α * α0⁻¹) * Z_tilde ^ (ℓ - ℓ0) * u0 +
              ψ2 (MvPolynomial.X 0 * g') := by
            rw [← hψ2_shift, ← map_add]
            congr 1; linear_combination hsub_g
          calc MvPolynomial.X (0 : Fin 3) * (MvPolynomial.X 0 ^ k * f 1)
              = MvPolynomial.X 0 ^ (k + 1) * f 1 := by rw [pow_succ']; ring
            _ = Q * u0 + ψ2 g := hf1
            _ = 1 * ψ2 (MvPolynomial.X 0 * g') + Q_adj * ψ2 g0_tilde := by
                rw [hg_eq]; dsimp only [Q_adj, u0]; ring
        obtain ⟨Q', hQ'_eq⟩ := hstep_div_one (MvPolynomial.X 0 ^ k * f 1) 1 Q_adj g' g0_tilde ℓ0 α0 hα0_ne hpi0_u0 hV
        rw [hd_sub] at hg'_hom
        exact ih Q' g' hg'_hom (by dsimp only [u0]; linear_combination hQ'_eq)
  obtain ⟨Q1_final, g1_hat, hg1_hat_hom, hf1_hat⟩ :=
    hcancel_f1 (N1 + m) Q1_init g1_init hg1_init_hom hf1_init
  exact ⟨a, ℓ0, α0, g0_tilde, g1_hat, Q1_final, hℓ0_pos, hα0_ne, ha_ℓ0_wt, hg0t_hom, hg1_hat_hom, hf0_u0, hf1_hat⟩

/- Step 3 (`f 2` 2-term colon descent & Krull dimension contradiction) with `Z_tilde` opaque -/
private lemma step3_descent_contradiction
    (hMemSpanHomElim : ∀ {n : ℕ} (w : Fin n → ℕ)
      (g : Fin n → MvPolynomial (Fin n) ℚ) (dg : Fin n → ℕ),
      (∀ j, (g j).IsWeightedHomogeneous w (dg j)) →
      ∀ {h : MvPolynomial (Fin n) ℚ} {m : ℕ},
      h.IsWeightedHomogeneous w m →
      h ∈ Ideal.ofList (List.ofFn g) →
      h ∈ Ideal.span {p | ∃ j : Fin n, dg j ≤ m ∧ p = g j})
    (hNotKerEval : ∀ {n : ℕ}
      (rels : Fin n → MvPolynomial (Fin n) ℚ),
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn rels) →
      ∀ (i : Fin n),
      (∀ k : Fin n,
        MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
          (rels k) = 0) →
      False)
    (weights : Fin 3 → ℕ) (hw0 : 0 < weights 0) (_hw01 : weights 0 < weights 1) (hw12 : weights 1 < weights 2)
    (drop m m' k_gap s : ℕ) (hdrop : 0 < drop) (hdrop1 : drop ≤ weights 1) (hm_wt : m * weights 0 = weights 1 - drop)
    (hm'_lt_m : m' < m) (hk_gap_eq : k_gap = m - m') (hk_gap_pos : 1 ≤ k_gap)
    (c2 γ : ℚ) (hc2_ne : c2 ≠ 0) (hγ_ne : γ ≠ 0)
    (r2 r2_tilde Z_tilde : MvPolynomial (Fin 3) ℚ)
    (hr2_hom : r2.IsWeightedHomogeneous weights (weights 2 - drop))
    (hr2_eq : r2 = MvPolynomial.X 0 ^ m' * r2_tilde)
    (hpi0_r2_t : pi0Hom r2_tilde = MvPolynomial.C c2 * MvPolynomial.X 0 ^ s)
    (hpi0_Z : pi0Hom Z_tilde = MvPolynomial.C γ * MvPolynomial.X 0 ^ (s + 1))
    (f : Fin 3 → MvPolynomial (Fin 3) ℚ) (df : Fin 3 → ℕ)
    (hdf0 : 0 < df 0) (hdf01 : df 0 ≤ df 1) (hdf12 : df 1 ≤ df 2)
    (hf_hom : ∀ j : Fin 3, (f j).IsWeightedHomogeneous weights (df j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn f))
    (hpres2 : MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (f 2) + r2 * MvPolynomial.pderiv 2 (f 2) ∈
      Ideal.ofList (List.ofFn f))
    (a ℓ0 : ℕ) (g0_tilde g1_hat : MvPolynomial (Fin 2) ℚ) (Q1_final : MvPolynomial (Fin 3) ℚ)
    (hℓ0_pos : 1 ≤ ℓ0) (ha_ℓ0_wt : a * weights 0 + ℓ0 * (k_gap * weights 0 + weights 2) = df 0)
    (hg0t_hom : g0_tilde.IsWeightedHomogeneous ![weights 0, k_gap * weights 0 + weights 2]
      (ℓ0 * (k_gap * weights 0 + weights 2)))
    (hg1_hat_hom : g1_hat.IsWeightedHomogeneous ![weights 0, k_gap * weights 0 + weights 2] (df 1))
    (hf0_u0 : f 0 = MvPolynomial.X 0 ^ a * MvPolynomial.aeval ![MvPolynomial.X 0, Z_tilde] g0_tilde)
    (hf1_hat : f 1 = Q1_final * MvPolynomial.aeval ![MvPolynomial.X 0, Z_tilde] g0_tilde +
      MvPolynomial.aeval ![MvPolynomial.X 0, Z_tilde] g1_hat) :
    False := by
  let wZ := k_gap * weights 0 + weights 2
  have hwZ_pos : 0 < wZ := by dsimp only [wZ]; omega
  let w2Z : Fin 2 → ℕ := ![weights 0, wZ]
  let ψ2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, Z_tilde]
  let δ2 : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (f 2) + r2 * MvPolynomial.pderiv 2 (f 2)
  have hδ_f2_span : δ2 ∈ Ideal.span {f 0, f 1} := by
    by_cases hlt : df 2 < drop
    · have h0 : δ2 = 0 := by
        dsimp only [δ2]
        rw [isWeightedHomogeneous_pderiv_lt weights (hf_hom 2) 1 (by omega),
          isWeightedHomogeneous_pderiv_lt weights (hf_hom 2) 2 (by omega), mul_zero, mul_zero, add_zero]
      rw [h0]; exact Ideal.zero_mem _
    · have hle := Nat.le_of_not_lt hlt
      have hhom_d : δ2.IsWeightedHomogeneous weights (df 2 - drop) := by
        dsimp only [δ2]
        have ht1 : (MvPolynomial.X 0 ^ m * MvPolynomial.pderiv 1 (f 2)).IsWeightedHomogeneous weights (df 2 - drop) := by
          by_cases hd1 : df 2 < weights 1
          · rw [isWeightedHomogeneous_pderiv_lt weights (hf_hom 2) 1 hd1, mul_zero]
            exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
          · have hx0m : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m).IsWeightedHomogeneous
                weights (weights 1 - drop) := by
              rw [← hm_wt]; simpa [smul_eq_mul] using (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0).pow m
            have hpd := isWeightedHomogeneous_pderiv_ge weights (hf_hom 2) 1 (Nat.le_of_not_lt hd1)
            have heq : (weights 1 - drop) + (df 2 - weights 1) = df 2 - drop := by omega
            have htot := hx0m.mul hpd; rwa [heq] at htot
        have ht2 : (r2 * MvPolynomial.pderiv 2 (f 2)).IsWeightedHomogeneous weights (df 2 - drop) := by
          by_cases hd2 : df 2 < weights 2
          · rw [isWeightedHomogeneous_pderiv_lt weights (hf_hom 2) 2 hd2, mul_zero]
            exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
          · have hpd := isWeightedHomogeneous_pderiv_ge weights (hf_hom 2) 2 (Nat.le_of_not_lt hd2)
            have heq : (weights 2 - drop) + (df 2 - weights 2) = df 2 - drop := by omega
            have htot := hr2_hom.mul hpd; rwa [heq] at htot
        exact ht1.add ht2
      have hspan := hMemSpanHomElim weights f df hf_hom hhom_d hpres2
      refine Ideal.span_mono ?_ hspan
      rintro p ⟨j, hj, rfl⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
  rw [Ideal.mem_span_pair] at hδ_f2_span
  obtain ⟨c0_f2, c1_f2, hc01_f2⟩ := hδ_f2_span
  let U : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X 0 ^ k_gap * MvPolynomial.pderiv 1 (f 2) + r2_tilde * MvPolynomial.pderiv 2 (f 2)
  have hδ_f2_U : δ2 = MvPolynomial.X 0 ^ m' * U := by
    dsimp only [δ2, U]
    have hpow_m : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ m =
        MvPolynomial.X 0 ^ m' * MvPolynomial.X 0 ^ k_gap := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_m, hr2_eq]; ring
  have hU_init : MvPolynomial.X 0 ^ m' * U =
      (c0_f2 * MvPolynomial.X 0 ^ a + c1_f2 * Q1_final) * ψ2 g0_tilde + c1_f2 * ψ2 g1_hat := by
    rw [← hδ_f2_U, ← hc01_f2, hf0_u0, hf1_hat]
    dsimp only [ψ2]; ring
  have hm'_lt_d0t : m' * weights 0 < ℓ0 * wZ := by
    have hw2_le_wZ : weights 2 ≤ wZ := by dsimp only [wZ]; omega
    have hwZ_le : wZ ≤ ℓ0 * wZ := Nat.le_mul_of_pos_left _ hℓ0_pos
    have hm'_lt_m_wt : m' * weights 0 < m * weights 0 := (Nat.mul_lt_mul_right hw0).mpr hm'_lt_m
    omega
  have hm'_lt_df1 : m' * weights 0 < df 1 := by
    have : ℓ0 * wZ ≤ df 0 := by dsimp only [wZ]; omega
    omega
  have hstep_div_one : ∀ (V A B : MvPolynomial (Fin 3) ℚ) (ra qb : MvPolynomial (Fin 2) ℚ)
      (ℓb : ℕ) (αb : ℚ),
      αb ≠ 0 →
      pi0Hom (ψ2 qb) = MvPolynomial.C (αb * γ ^ ℓb) * MvPolynomial.X 0 ^ (ℓb * (s + 1)) →
      MvPolynomial.X 0 * V = A * ψ2 (MvPolynomial.X 0 * ra) + B * ψ2 qb →
      ∃ B' : MvPolynomial (Fin 3) ℚ, V = A * ψ2 ra + B' * ψ2 qb := by
    intro V A B ra qb ℓb αb hαb_ne hpi_qb heq_V
    have hψ2_X0 : ψ2 (MvPolynomial.X 0 * ra) = MvPolynomial.X 0 * ψ2 ra := by
      rw [map_mul]; simp [ψ2]
    rw [hψ2_X0] at heq_V
    have hpi_B : pi0Hom B = 0 := by
      have hpi := congrArg pi0Hom heq_V
      simp only [map_mul, map_add] at hpi
      have hX0 : pi0Hom (MvPolynomial.X 0) = 0 := by simp [pi0Hom]
      simp only [hX0, hpi_qb, zero_mul, mul_zero, zero_add] at hpi
      have hqb_ne : MvPolynomial.C (αb * γ ^ ℓb) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (ℓb * (s + 1)) ≠ 0 := by
        intro hz
        have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 (ℓb * (s + 1)))) hz
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
          if_pos rfl, mul_one] at hc
        exact mul_ne_zero hαb_ne (pow_ne_zero ℓb hγ_ne) hc
      exact (mul_eq_zero.mp hpi.symm).resolve_right hqb_ne
    obtain ⟨B', hB'⟩ := Ideal.mem_span_singleton.mp ((pi0_eq_zero_iff_mem_span_X0 B).mp hpi_B)
    refine ⟨B', ?_⟩
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3))
    rw [heq_V, hB']; ring
  have hdescent : ∀ (rem : ℕ) (A0 A1 : MvPolynomial (Fin 3) ℚ)
      (q0 q1 : MvPolynomial (Fin 2) ℚ) (dq0 dq1 : ℕ),
      rem * weights 0 < dq0 → rem * weights 0 < dq1 →
      q0.IsWeightedHomogeneous w2Z dq0 → q1.IsWeightedHomogeneous w2Z dq1 →
      MvPolynomial.X 0 ^ rem * U = A0 * ψ2 q0 + A1 * ψ2 q1 →
      ∃ (B0 B1 : MvPolynomial (Fin 3) ℚ) (r0 r1 : MvPolynomial (Fin 2) ℚ) (dr0 dr1 : ℕ),
        0 < dr0 ∧ 0 < dr1 ∧
        r0.IsWeightedHomogeneous w2Z dr0 ∧ r1.IsWeightedHomogeneous w2Z dr1 ∧
        U = B0 * ψ2 r0 + B1 * ψ2 r1 := by
    intro rem
    induction rem with
    | zero =>
      intro A0 A1 q0 q1 dq0 dq1 h0 h1 hq0 hq1 hU
      rw [Nat.zero_mul] at h0 h1
      exact ⟨A0, A1, q0, q1, dq0, dq1, h0, h1, hq0, hq1, by simpa using hU⟩
    | succ rem ih =>
      intro A0 A1 q0 q1 dq0 dq1 h0 h1 hq0 hq1 hU
      have hmul_rem : (rem + 1) * weights 0 = rem * weights 0 + weights 0 := Nat.succ_mul _ _
      have hw0_le0 : weights 0 ≤ dq0 := by omega
      have hw0_le1 : weights 0 ≤ dq1 := by omega
      have hU' : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ rem * U) = A0 * ψ2 q0 + A1 * ψ2 q1 := by
        rw [← hU, pow_succ']; ring
      rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hq0 with
          (⟨hlt0, _⟩ | ⟨_, q0', hq0'_hom, rfl⟩) | ⟨ℓa, αa, hαa_ne, hℓa_wt, hca, hua, hpi_qa⟩
      · omega
      · rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hq1 with
            (⟨hlt1, _⟩ | ⟨_, q1', hq1'_hom, rfl⟩) | ⟨ℓb, αb, hαb_ne, hℓb_wt, _, _, hpi_qb⟩
        · omega
        · have hcancel : MvPolynomial.X 0 ^ rem * U = A0 * ψ2 q0' + A1 * ψ2 q1' := by
            apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3))
            rw [hU', map_mul, map_mul]
            have hx0 : ψ2 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψ2]
            rw [hx0]; ring
          exact ih A0 A1 q0' q1' (dq0 - weights 0) (dq1 - weights 0)
            (by omega) (by omega) hq0'_hom hq1'_hom hcancel
        · obtain ⟨A1', hV⟩ := hstep_div_one (MvPolynomial.X 0 ^ rem * U) A0 A1 q0' q1 ℓb αb hαb_ne hpi_qb hU'
          exact ih A0 A1' q0' q1 (dq0 - weights 0) dq1 (by omega) (by omega) hq0'_hom hq1 hV
      · rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hq1 with
            (⟨hlt1, _⟩ | ⟨_, q1', hq1'_hom, rfl⟩) | ⟨ℓb, αb, hαb_ne, hℓb_wt, hcb, hub, hpi_qb⟩
        · omega
        · have hU_comm : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ rem * U) =
              A1 * ψ2 (MvPolynomial.X 0 * q1') + A0 * ψ2 q0 := by rw [hU', add_comm]
          obtain ⟨A0', hV⟩ := hstep_div_one (MvPolynomial.X 0 ^ rem * U) A1 A0 q1' q0 ℓa αa hαa_ne hpi_qa hU_comm
          exact ih A0' A1 q0 q1' dq0 (dq1 - weights 0) (by omega) (by omega) hq0 hq1'_hom
            (by rw [hV, add_comm])
        · by_cases hℓ_le : ℓa ≤ ℓb
          · obtain ⟨q1', hq1'_hom, hsub_q1⟩ := sub_lead_div_X0 hw0 hq0 hq1 hw0_le1 hαa_ne hℓa_wt hℓb_wt
              hℓ_le hca hcb hua hub
            let A0_adj := A0 + A1 * MvPolynomial.C (αb * αa⁻¹) * Z_tilde ^ (ℓb - ℓa)
            have hq1_ψ2 : ψ2 q1 = MvPolynomial.C (αb * αa⁻¹) * Z_tilde ^ (ℓb - ℓa) * ψ2 q0 +
                ψ2 (MvPolynomial.X 0 * q1') := by
              have hshift : ψ2 (MvPolynomial.C (αb * αa⁻¹) * MvPolynomial.X 1 ^ (ℓb - ℓa) * q0) =
                  MvPolynomial.C (αb * αa⁻¹) * Z_tilde ^ (ℓb - ℓa) * ψ2 q0 := by simp [ψ2]
              rw [← hshift, ← map_add]; congr 1; linear_combination hsub_q1
            have hU_adj : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ rem * U) =
                A1 * ψ2 (MvPolynomial.X 0 * q1') + A0_adj * ψ2 q0 := by
              rw [hU', hq1_ψ2]; dsimp only [A0_adj]; ring
            obtain ⟨A0', hV⟩ := hstep_div_one (MvPolynomial.X 0 ^ rem * U) A1 A0_adj q1' q0 ℓa αa hαa_ne hpi_qa hU_adj
            exact ih A0' A1 q0 q1' dq0 (dq1 - weights 0) (by omega) (by omega) hq0 hq1'_hom
              (by rw [hV, add_comm])
          · have hℓ_ba : ℓb ≤ ℓa := by omega
            obtain ⟨q0', hq0'_hom, hsub_q0⟩ := sub_lead_div_X0 hw0 hq1 hq0 hw0_le0 hαb_ne hℓb_wt hℓa_wt
              hℓ_ba hcb hca hub hua
            let A1_adj := A1 + A0 * MvPolynomial.C (αa * αb⁻¹) * Z_tilde ^ (ℓa - ℓb)
            have hq0_ψ2 : ψ2 q0 = MvPolynomial.C (αa * αb⁻¹) * Z_tilde ^ (ℓa - ℓb) * ψ2 q1 +
                ψ2 (MvPolynomial.X 0 * q0') := by
              have hshift : ψ2 (MvPolynomial.C (αa * αb⁻¹) * MvPolynomial.X 1 ^ (ℓa - ℓb) * q1) =
                  MvPolynomial.C (αa * αb⁻¹) * Z_tilde ^ (ℓa - ℓb) * ψ2 q1 := by simp [ψ2]
              rw [← hshift, ← map_add]; congr 1; linear_combination hsub_q0
            have hU_adj : MvPolynomial.X 0 * (MvPolynomial.X 0 ^ rem * U) =
                A0 * ψ2 (MvPolynomial.X 0 * q0') + A1_adj * ψ2 q1 := by
              rw [hU', hq0_ψ2]; dsimp only [A1_adj]; ring
            obtain ⟨A1', hV⟩ := hstep_div_one (MvPolynomial.X 0 ^ rem * U) A0 A1_adj q0' q1 ℓb αb hαb_ne hpi_qb hU_adj
            exact ih A0 A1' q0' q1 (dq0 - weights 0) dq1 (by omega) (by omega) hq0'_hom hq1 hV
  obtain ⟨B0, B1, r0, r1, dr0, dr1, hdr0_pos, hdr1_pos, hr0_hom, hr1_hom, hU_final⟩ :=
    hdescent m' (c0_f2 * MvPolynomial.X 0 ^ a + c1_f2 * Q1_final) c1_f2
      g0_tilde g1_hat (ℓ0 * wZ) (df 1) hm'_lt_d0t hm'_lt_df1 hg0t_hom hg1_hat_hom hU_init
  have hdvd_pi0_psi2 : ∀ {r : MvPolynomial (Fin 2) ℚ} {dr : ℕ},
      0 < dr → r.IsWeightedHomogeneous w2Z dr →
      ∃ w : MvPolynomial (Fin 2) ℚ, pi0Hom (ψ2 r) = MvPolynomial.X 0 ^ (s + 1) * w := by
    intro r dr hdr hr
    rcases decomp_w2Z_hom hw0 hwZ_pos Z_tilde γ s hpi0_Z hr with
        (⟨_, rfl⟩ | ⟨_, r', _, rfl⟩) | ⟨ℓ, α, _, hℓ_wt, _, _, hpi_r⟩
    · exact ⟨0, by simp⟩
    · refine ⟨0, ?_⟩
      rw [map_mul, map_mul, show ψ2 (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [ψ2],
        show pi0Hom (MvPolynomial.X 0) = 0 by simp [pi0Hom], zero_mul, mul_zero]
    · have hℓ_pos : 1 ≤ ℓ := by
        by_contra h0; have hz : ℓ = 0 := by omega
        rw [hz, zero_mul] at hℓ_wt; omega
      have hge_s1 : s + 1 ≤ ℓ * (s + 1) := Nat.le_mul_of_pos_left _ hℓ_pos
      refine ⟨MvPolynomial.C (α * γ ^ ℓ) * MvPolynomial.X 0 ^ (ℓ * (s + 1) - (s + 1)), ?_⟩
      rw [hpi_r]
      have hpow_sp : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (ℓ * (s + 1)) =
          MvPolynomial.X 0 ^ (s + 1) * MvPolynomial.X 0 ^ (ℓ * (s + 1) - (s + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hge_s1]
      rw [hpow_sp]; ring
  obtain ⟨w_r0, hw_r0⟩ := hdvd_pi0_psi2 hdr0_pos hr0_hom
  obtain ⟨w_r1, hw_r1⟩ := hdvd_pi0_psi2 hdr1_pos hr1_hom
  have hpi0_U_dvd : pi0Hom U = MvPolynomial.X 0 ^ (s + 1) * (pi0Hom B0 * w_r0 + pi0Hom B1 * w_r1) := by
    rw [hU_final, map_add, map_mul, map_mul, hw_r0, hw_r1]; ring
  have hpi0_U_lhs : pi0Hom U =
      MvPolynomial.C c2 * MvPolynomial.X 0 ^ s * MvPolynomial.pderiv 1 (pi0Hom (f 2)) := by
    dsimp only [U]
    rw [map_add, map_mul, map_pow, map_mul,
      show pi0Hom (MvPolynomial.X 0) = 0 by simp [pi0Hom],
      zero_pow (Nat.ne_of_gt hk_gap_pos), zero_mul, zero_add, hpi0_r2_t, pi0_pderiv2]
  have hpd_f2_dvd : MvPolynomial.pderiv 1 (pi0Hom (f 2)) =
      MvPolynomial.X 0 * (MvPolynomial.C c2⁻¹ * (pi0Hom B0 * w_r0 + pi0Hom B1 * w_r1)) := by
    have hcancel_s : MvPolynomial.C c2 * MvPolynomial.pderiv 1 (pi0Hom (f 2)) =
        MvPolynomial.X 0 * (pi0Hom B0 * w_r0 + pi0Hom B1 * w_r1) := by
      apply mul_left_cancel₀ (pow_ne_zero s (MvPolynomial.X_ne_zero (0 : Fin 2)))
      calc (MvPolynomial.X (0 : Fin 2)) ^ s * (MvPolynomial.C c2 * MvPolynomial.pderiv 1 (pi0Hom (f 2)))
          = MvPolynomial.C c2 * MvPolynomial.X 0 ^ s * MvPolynomial.pderiv 1 (pi0Hom (f 2)) := by ring
        _ = pi0Hom U := hpi0_U_lhs.symm
        _ = MvPolynomial.X 0 ^ (s + 1) * (pi0Hom B0 * w_r0 + pi0Hom B1 * w_r1) := hpi0_U_dvd
        _ = MvPolynomial.X 0 ^ s * (MvPolynomial.X 0 * (pi0Hom B0 * w_r0 + pi0Hom B1 * w_r1)) := by
            rw [pow_succ]; ring
    have hm_c2 := congrArg (fun z => MvPolynomial.C c2⁻¹ * z) hcancel_s
    rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc2_ne, MvPolynomial.C_1, one_mul] at hm_c2
    rw [hm_c2]; ring
  let ev2 : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun j : Fin 3 => if j = 2 then (Polynomial.X : Polynomial ℚ) else 0)
  let ev2_fin2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![0, (Polynomial.X : Polynomial ℚ)]
  have hev2_factor : ∀ h : MvPolynomial (Fin 3) ℚ, ev2 h = ev2_fin2 (pi0Hom h) := by
    have hcomp : ev2 = ev2_fin2.comp pi0Hom := by
      apply MvPolynomial.algHom_ext
      intro j; fin_cases j <;> simp [ev2, ev2_fin2, pi0Hom]
    exact fun h => AlgHom.congr_fun hcomp h
  have hev2_psi2_pos : ∀ {r : MvPolynomial (Fin 2) ℚ} {dr : ℕ},
      0 < dr → r.IsWeightedHomogeneous w2Z dr → ev2 (ψ2 r) = 0 := by
    intro r dr hdr hr
    obtain ⟨w, hw_eq⟩ := hdvd_pi0_psi2 hdr hr
    rw [hev2_factor, hw_eq, map_mul, map_pow]
    have hx0 : ev2_fin2 (MvPolynomial.X 0) = 0 := by simp [ev2_fin2]
    rw [hx0, zero_pow (Nat.succ_ne_zero s), zero_mul]
  have hev2_f0 : ev2 (f 0) = 0 := by
    rw [hf0_u0, map_mul]
    have hu0_z : ev2 (ψ2 g0_tilde) = 0 := hev2_psi2_pos (Nat.mul_pos hℓ0_pos hwZ_pos) hg0t_hom
    rw [hu0_z, mul_zero]
  have hev2_f1 : ev2 (f 1) = 0 := by
    rw [hf1_hat, map_add, map_mul]
    have hu0_z : ev2 (ψ2 g0_tilde) = 0 := hev2_psi2_pos (Nat.mul_pos hℓ0_pos hwZ_pos) hg0t_hom
    have hg1_z : ev2 (ψ2 g1_hat) = 0 := hev2_psi2_pos (lt_of_lt_of_le hdf0 hdf01) hg1_hat_hom
    rw [hu0_z, hg1_z, mul_zero, add_zero]
  have hev2_f2 : ev2 (f 2) = 0 := by
    have hderiv_ev2 : ∀ h : MvPolynomial (Fin 3) ℚ,
        Polynomial.derivative (ev2 h) = ev2 (MvPolynomial.pderiv 2 h) := by
      intro h
      induction h using MvPolynomial.induction_on with
      | C c => simp [ev2]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p j ihp =>
        rw [map_mul, Polynomial.derivative_mul, ihp, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, map_add, map_mul, map_mul]
        fin_cases j
        · simp [ev2]
        · simp [ev2]
        · simp [ev2]; ring
    have hderiv0 : Polynomial.derivative (ev2 (f 2)) = 0 := by
      rw [hderiv_ev2 (f 2), hev2_factor, pi0_pderiv2, hpd_f2_dvd, map_mul]
      have hx0 : ev2_fin2 (MvPolynomial.X 0) = 0 := by simp [ev2_fin2]
      rw [hx0, zero_mul]
    have hc0_ev2 : ∀ h : MvPolynomial (Fin 3) ℚ, (ev2 h).coeff 0 = h.coeff 0 := by
      intro h
      rw [Polynomial.coeff_zero_eq_eval_zero]
      induction h using MvPolynomial.induction_on with
      | C c => simp [ev2]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p j ihp =>
        fin_cases j <;> simp [ev2, MvPolynomial.coeff_mul_X']
    have hc0_z : (ev2 (f 2)).coeff 0 = 0 := by
      rw [hc0_ev2]
      exact coeff_zero_of_isWeightedHomogeneous_pos weights (hf_hom 2)
        (lt_of_lt_of_le hdf0 (le_trans hdf01 hdf12))
    ext k
    cases k with
    | zero => simpa using hc0_z
    | succ k =>
      have hk := congrArg (fun p : Polynomial ℚ => p.coeff k) hderiv0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hk
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      simpa [Polynomial.coeff_zero] using (mul_eq_zero.mp hk).resolve_right hne
  exact hNotKerEval f hreg 2 (fun k => by
    fin_cases k
    · exact hev2_f0
    · exact hev2_f1
    · exact hev2_f2)

/- Main proof of `CaseBCoreProp` -/
private lemma prove_caseBCoreProp
    (hMemSpanHomElim : ∀ {n : ℕ} (w : Fin n → ℕ)
      (g : Fin n → MvPolynomial (Fin n) ℚ) (dg : Fin n → ℕ),
      (∀ j, (g j).IsWeightedHomogeneous w (dg j)) →
      ∀ {h : MvPolynomial (Fin n) ℚ} {m : ℕ},
      h.IsWeightedHomogeneous w m →
      h ∈ Ideal.ofList (List.ofFn g) →
      h ∈ Ideal.span {p | ∃ j : Fin n, dg j ≤ m ∧ p = g j})
    (hNotKerEval : ∀ {n : ℕ}
      (rels : Fin n → MvPolynomial (Fin n) ℚ),
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn rels) →
      ∀ (i : Fin n),
      (∀ k : Fin n,
        MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
          (rels k) = 0) →
      False) :
    CaseBCoreProp := by
  intro weights hw0 hw01 hw12 drop m hdrop hdrop1 _hm_pos hm_wt r2 hr2_ne hr2_hom hr2_supp
    f df hdf0 hdf01 hdf12 hf_hom hreg hno_only0 hpres
  obtain ⟨m', k_gap, s, c2, γ, r2_tilde, Z_tilde, hm'_lt_m, hk_gap_eq, hk_gap_pos, _hs_pos,
    hc2_ne, hγ_ne, hr2_eq, hpi0_r2_t, hpi0_Z, hψ_inj, hδ_ψ, hpull⟩ :=
    step0_construct_Z weights hw0 hw01 hw12 drop m hdrop hdrop1 hm_wt r2 hr2_ne hr2_hom hr2_supp
  obtain ⟨a, ℓ0, _α0, g0_tilde, g1_hat, Q1_final, hℓ0_pos, _hα0_ne, ha_ℓ0_wt, hg0t_hom, hg1_hat_hom,
    hf0_u0, hf1_hat⟩ :=
    step12_f0_f1 hMemSpanHomElim weights hw0 hw01 hw12 drop m m' k_gap s hdrop hdrop1 hm_wt hm'_lt_m
      γ hγ_ne r2 Z_tilde hr2_hom hpi0_Z hψ_inj hδ_ψ hpull f df hdf0 hdf01 hdf12 hf_hom hno_only0 hpres
  exact step3_descent_contradiction hMemSpanHomElim hNotKerEval weights hw0 hw01 hw12 drop m m' k_gap s
    hdrop hdrop1 hm_wt hm'_lt_m hk_gap_eq hk_gap_pos c2 γ hc2_ne hγ_ne r2 r2_tilde Z_tilde
    hr2_hom hr2_eq hpi0_r2_t hpi0_Z f df hdf0 hdf01 hdf12 hf_hom hreg (hpres 2)
    a ℓ0 g0_tilde g1_hat Q1_final hℓ0_pos ha_ℓ0_wt hg0t_hom hg1_hat_hom hf0_u0 hf1_hat


end HalperinCaseB2b

theorem OMA.solution :
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1.H1 := by
  refine HalperinBase.main_reduction ?_ ?_
  · intro weights relations _h01 _h12 hw hrel
    dsimp only
    intro hreg drop hdrop _heven _hdrop2 D hD hX0 hX1
    exact HalperinCaseA.halperin_rank_three_two_vars_zero weights (fun i => (hw i).1)
      relations hrel hreg drop hdrop D hD 2 (fun j hj => by
        fin_cases j
        · exact hX0
        · exact hX1
        · exact (hj rfl).elim)
  · intro weights relations h01 h12 hw hrel
    dsimp only
    intro hreg drop hdrop _heven hdrop1 D hD hX0 hX1
    exact HalperinCaseB2a.halperin_rank_three_two_var_deriv
      (HalperinCaseB2b.prove_caseBCoreProp
        (fun {n} w g dg hg {h} {m} hh hmem => HalperinBase.mem_span_hom_elim w g dg hg hh hmem)
        (fun {n} rels hreg' i hker => HalperinBase.not_le_ker_eval_single rels hreg' i hker))
      HalperinCaseA.halperin_rank_three_two_vars_zero
      (fun w3 hw3 rels3 d3 hd3 hhom3 hreg3 i =>
        HalperinCaseA.exists_X_pow_mem_of_isRegular w3 hw3 rels3 d3 hd3 hhom3 hreg3 i)
      (HalperinCaseB1.halperin_rank_three_of_rel_in_X0 HalperinBase.halperin_rank_two_sorted)
      (fun {w3} g dg hdg hg hreg3 σ =>
        HalperinCaseB1.isRegular_perm_hom3 g dg hdg hg hreg3 σ)
      weights relations h01 h12 (fun i => (hw i).1) hrel hreg drop hdrop hdrop1 D hD hX0 hX1
