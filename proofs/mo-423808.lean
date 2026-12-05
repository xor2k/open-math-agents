import OMAStatements.S_mo_423808
import Mathlib

open OMA.S_mo_423808
open MvPolynomial

namespace OMA.Mo423808

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

lemma component_mul {g r : P n} {a d : ℕ} (hg : g.IsHomogeneous a) :
    homogeneousComponent d (g * r) =
      if a ≤ d then g * homogeneousComponent (d - a) r else 0 := by
  classical
  ext u
  rw [coeff_homogeneousComponent]
  by_cases hu : u.degree = d
  · rw [if_pos hu]
    split_ifs with h
    · rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hv
      by_cases hv₁ : v.1.degree = a
      · have hv₂ : v.2.degree = d - a := by
          have hd := congrArg Finsupp.degree hv
          rw [map_add, hu, hv₁] at hd
          omega
        rw [coeff_homogeneousComponent, if_pos hv₂]
      · simp [hg.coeff_eq_zero hv₁]
    · rw [coeff_mul, coeff_zero]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hv
      have hv₁ : v.1.degree ≠ a := by
        intro he
        have hd := congrArg Finsupp.degree hv
        rw [map_add, hu, he] at hd
        omega
      simp [hg.coeff_eq_zero hv₁]
  · rw [if_neg hu]
    split_ifs with h
    · symm
      have hh := hg.mul (homogeneousComponent_isHomogeneous (d - a) r)
      rw [Nat.add_sub_of_le h] at hh
      exact hh.coeff_eq_zero hu
    · rw [coeff_zero]

def saturation (L : Ideal (P n)) : Ideal (P n) where
  carrier := {p | ∀ i : Fin n, ∃ m : ℕ, X i ^ m * p ∈ L}
  zero_mem' := fun i => ⟨0, by change (X i : P n) ^ 0 * 0 ∈ L; simp⟩
  add_mem' := by
    intro p q hp hq i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    refine ⟨a + b, ?_⟩
    rw [mul_add, pow_add]
    apply L.add_mem
    · rw [mul_comm (X i ^ a) (X i ^ b), mul_assoc]
      exact L.mul_mem_left _ ha
    · rw [mul_assoc]
      exact L.mul_mem_left _ hb
  smul_mem' := by
    intro r p hp i
    obtain ⟨a, ha⟩ := hp i
    refine ⟨a, ?_⟩
    change X i ^ a * (r * p) ∈ L
    rw [mul_left_comm]
    exact L.mul_mem_left _ ha

lemma uniform_bound (L : Ideal (P n))
    (hL : ∀ p ∈ L, ∀ d, homogeneousComponent d p ∈ L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ p : P n, p ∈ saturation L → p.IsHomogeneous d → p ∈ L := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (saturation L)
  have hg (g : P n) (hg : g ∈ S) : ∀ i : Fin n, ∃ m : ℕ, X i ^ m * g ∈ L :=
    show g ∈ saturation L from hS ▸ Ideal.subset_span (by simpa using hg)
  let e (g : P n) (i : Fin n) : ℕ := if h : g ∈ S then (hg g h i).choose else 0
  let M := (S.product (Finset.univ : Finset (Fin n))).sup fun v => e v.1 v.2
  let D := S.sup fun g => g.totalDegree
  have hm (g : P n) (hgs : g ∈ S) (i : Fin n) : X i ^ M * g ∈ L := by
    have he : e g i ≤ M := Finset.le_sup (s := S.product (Finset.univ : Finset (Fin n)))
      (f := fun v => e v.1 v.2) (b := (g, i)) (by simp [hgs])
    have hh : X i ^ e g i * g ∈ L := by
      simpa only [e, dif_pos hgs] using (hg g hgs i).choose_spec
    rw [← Nat.sub_add_cancel he, pow_add, mul_assoc]
    exact L.mul_mem_left _ hh
  refine ⟨n * M + D + 1, ?_⟩
  intro d hd p hp hph
  have hterm (g : P n) (hgs : g ∈ S) (u : Fin n →₀ ℕ) (c : ℂ) :
      homogeneousComponent d (monomial u c * g) ∈ L := by
    by_cases h : ∃ i, M ≤ u i
    · obtain ⟨i, hi⟩ := h
      let v := Finsupp.single i M
      have hv : v ≤ u := Finsupp.single_le_iff.mpr hi
      have heq : X i ^ M * monomial (u - v) c = (monomial u c : P n) := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le hv]
      rw [← heq, mul_comm (X i ^ M), mul_assoc]
      exact hL _ (L.mul_mem_left _ (hm g hgs i)) _
    · have hsmall : u.sum (fun _ z => z) ≤ n * M := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        calc
          ∑ i, u i ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ =>
            le_of_lt (lt_of_not_ge fun hi => h ⟨i, hi⟩)
          _ = n * M := by simp
      have hgd : g.totalDegree ≤ D := Finset.le_sup (f := fun g : P n => g.totalDegree) hgs
      have htt := totalDegree_mul (monomial u c) g
      have hmd : (monomial u c).totalDegree ≤ u.sum (fun _ z => z) :=
        totalDegree_monomial_le u c
      rw [homogeneousComponent_eq_zero d _ (by omega)]
      exact L.zero_mem
  have hprod (g : P n) (hgs : g ∈ S) (r : P n) :
      homogeneousComponent d (r * g) ∈ L := by
    conv in r * g => rw [MvPolynomial.as_sum r]
    rw [Finset.sum_mul, map_sum]
    exact L.sum_mem fun u _ => hterm g hgs u (coeff u r)
  have hp' : p ∈ Ideal.span (↑S : Set (P n)) := by
    change p ∈ Submodule.span (P n) (↑S : Set (P n))
    rw [hS]
    exact hp
  have hspan (t : P n) (ht : t ∈ Ideal.span (↑S : Set (P n))) :
      ∀ r : P n, homogeneousComponent d (r * t) ∈ L := by
    induction ht using Submodule.span_induction with
    | mem g hg => exact hprod g hg
    | zero => intro r; simp
    | add a b _ _ ha hb =>
      intro r
      rw [mul_add, map_add]
      exact L.add_mem (ha r) (hb r)
    | smul a b _ hb =>
      intro r
      change homogeneousComponent d (r * (a * b)) ∈ L
      rw [← mul_assoc]
      exact hb (r * a)
  simpa only [one_mul, homogeneousComponent_eq_self hph] using hspan p hp' 1

lemma principalExtension_components (I : Ideal (P n)) (i : Fin n)
    (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) :
    ∀ p ∈ (I ⊔ Ideal.span {X i}), ∀ d, homogeneousComponent d p ∈ (I ⊔ Ideal.span {X i}) := by
  intro p hp d
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_add]
  apply Submodule.mem_sup.mpr
  refine ⟨_, hI a ha d, _, ?_, rfl⟩
  rw [component_mul (isHomogeneous_X ℂ i)]
  split_ifs
  · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · exact (Ideal.span _).zero_mem

lemma lower_denominator (I : Ideal (P n)) (hP : I.IsPrime) (i : Fin n)
    (hi : X i ∉ I) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (B : ℕ) (hB : ∀ d ≥ B, ∀ p : P n,
      p ∈ saturation (I ⊔ Ideal.span {X i}) → p.IsHomogeneous d →
      p ∈ (I ⊔ Ideal.span {X i}))
    (k : ℕ) (hk : k ≥ B) (e : Fin n → ℕ) (b : Fin n → P n)
    (m : ℕ) (p : P n) (hp : p.IsHomogeneous (k + m))
    (hr : ∀ j, X j ^ e j * p - X i ^ m * b j ∈ I) :
    ∃ q : P n, q.IsHomogeneous k ∧ ∀ j, X j ^ e j * q - b j ∈ I := by
  induction m generalizing p with
  | zero =>
    exact ⟨p, by simpa using hp, fun j => by simpa using hr j⟩
  | succ m ih =>
    have hsat : p ∈ saturation (I ⊔ Ideal.span {X i}) := by
      intro j
      refine ⟨e j, ?_⟩
      apply Submodule.mem_sup.mpr
      refine ⟨_, hr j, X i ^ (m + 1) * b j, ?_, sub_add_cancel _ _⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨X i ^ m * b j, ?_⟩
      rw [pow_succ]
      ring
    obtain ⟨a, ha, z, hz, he⟩ :=
      Submodule.mem_sup.mp (hB (k + (m + 1)) (by omega) p hsat hp)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    let q := homogeneousComponent (k + m) r
    have hc : homogeneousComponent (k + (m + 1)) a + X i * q = p := by
      have hh := congrArg (homogeneousComponent (k + (m + 1)) : P n → P n) he
      rw [homogeneousComponent_eq_self hp] at hh
      change homogeneousComponent (k + (m + 1)) (a + X i * r) = p at hh
      rw [map_add, component_mul (isHomogeneous_X ℂ i), if_pos (by omega)] at hh
      rw [show k + (m + 1) - 1 = k + m by omega] at hh
      exact hh
    refine ih q (homogeneousComponent_isHomogeneous _ _) fun j => ?_
    have ht := I.sub_mem (hr j)
      (I.mul_mem_left (X j ^ e j) (hI a ha (k + (m + 1))))
    have ht' : X i * (X j ^ e j * q - X i ^ m * b j) ∈ I := by
      convert ht using 1
      rw [← hc, pow_succ]
      ring
    exact (hP.mem_or_mem ht').resolve_left hi

lemma eval_zero_on (I : Ideal (P n)) (v : Fin n → ℂ)
    (hv : v ∈ zeroLocus ℂ I) {p : P n} (hp : p ∈ I) : eval v p = 0 := by
  simpa [aeval_def] using hv p hp

lemma mem_of_eval_zero (I : Ideal (P n)) (hP : I.IsPrime) (f : P n)
    (hf : ∀ v ∈ zeroLocus ℂ I, eval v f = 0) : f ∈ I := by
  rw [← hP.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    mem_vanishingIdeal_iff]
  intro v hv
  simpa [aeval_def] using hf v hv

lemma nonzero_coordinate {v : Fin n → ℂ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

end OMA.Mo423808

open OMA.Mo423808

theorem OMA.solution : type_of% @OMA.S_mo_423808.main := by
  classical
  intro n I hI hP
  dsimp only
  intro hU
  let U := zeroLocus ℂ I \ {(0 : Fin (n + 1) → ℂ)}
  change U.Nonempty at hU
  obtain ⟨v₀, hv₀⟩ := hU
  obtain ⟨i, hi⟩ := nonzero_coordinate (v := v₀) (fun h => hv₀.2 (by simp [h]))
  have hXi : X i ∉ I := by
    intro h
    exact hi (by simpa using eval_zero_on I v₀ hv₀.1 h)
  obtain ⟨B, hB⟩ := uniform_bound (I ⊔ Ideal.span {X i})
    (principalExtension_components I i hI)
  refine ⟨B, ?_⟩
  intro k hk hkB s hs
  choose m p hp he using hs
  let b (j : Fin (n + 1)) := X j * p j
  have hr (j : Fin (n + 1)) : X j ^ (m j + 1) * p i - X i ^ m i * b j ∈ I := by
    have hv (v : Fin (n + 1) → ℂ) (hz : v ∈ zeroLocus ℂ I) :
        eval v (X i * (X j ^ (m j + 1) * p i - X i ^ m i * b j)) = 0 := by
      by_cases hvi : v i = 0
      · simp [hvi]
      by_cases hvj : v j = 0
      · simp [b, hvj, pow_succ]
      have hU' : v ∈ U := ⟨hz, fun h => hvi (by
        have h0 : v = 0 := Set.mem_singleton_iff.mp h
        simp [h0])⟩
      have ei := he i ⟨v, hU'⟩ hvi
      have ej := he j ⟨v, hU'⟩ hvj
      change s ⟨v, hU'⟩ * v i ^ m i = eval v (p i) at ei
      change s ⟨v, hU'⟩ * v j ^ m j = eval v (p j) at ej
      simp only [b, map_mul, map_sub, map_pow, eval_X]
      rw [← ei, ← ej, pow_succ]
      ring
    exact (hP.mem_or_mem (mem_of_eval_zero I hP _ hv)).resolve_left hXi
  obtain ⟨q, hq, hqr⟩ := lower_denominator I hP i hXi hI B hB k hkB
    (fun j => m j + 1) b (m i) (p i) (hp i) hr
  refine ⟨q, hq, ?_⟩
  intro v
  obtain ⟨j, hj⟩ := nonzero_coordinate (v := v.val) (fun h => v.property.2 (by simp [h]))
  have h := eval_zero_on I v.val v.property.1 (hqr j)
  simp only [b, map_sub, map_mul, map_pow, eval_X] at h
  have heq := he j v hj
  apply mul_left_cancel₀ (pow_ne_zero (m j + 1) hj)
  rw [sub_eq_zero.mp h, ← heq, pow_succ]
  ring
