import OMAStatements.S_mo_349780

namespace OMA.LinearFiber

open OMA.S_mo_349780

private theorem all_constructible {m : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → Set (Aff m)) (h : ∀ i, Constructible m (s i)) :
    Constructible m {y | ∀ i, y ∈ s i} := by
  classical
  have aux (t : Finset ι) : Constructible m {y | ∀ i ∈ t, y ∈ s i} := by
    induction t using Finset.induction_on with
    | empty =>
      simpa using (Constructible.zero (0 : Poly m))
    | @insert i t hi ht =>
      convert (h i).inter ht using 1
      ext y
      simp
  simpa using aux Finset.univ

private theorem any_constructible {m : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → Set (Aff m)) (h : ∀ i, Constructible m (s i)) :
    Constructible m {y | ∃ i, y ∈ s i} := by
  classical
  convert (all_constructible (fun i => (s i)ᶜ) (fun i => (h i).compl)).compl using 1
  ext y
  simp

private def solutionSet {m k n : ℕ}
    (A : Fin k → Fin n → Poly m) (b : Fin k → Poly m) : Set (Aff m) :=
  {y | ∃ x : Aff n, ∀ i,
    (∑ j, MvPolynomial.eval y (A i j) * x j) = MvPolynomial.eval y (b i)}

private theorem drop_head {n k : ℕ} (a : Fin k → Fin (n + 1) → ℝ)
    (b : Fin k → ℝ) (h : ∀ i, a i 0 = 0) :
    (∃ x : Aff (n + 1), ∀ i, (∑ j, a i j * x j) = b i) ↔
      (∃ z : Aff n, ∀ i, (∑ j, a i j.succ * z j) = b i) := by
  simp only [Fin.sum_univ_succ, h, zero_mul, zero_add]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun j => x j.succ, hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨Fin.cons 0 z, by simpa only [Fin.cons_succ] using hz⟩

private theorem eliminate_head {n k : ℕ} (a : Fin k → Fin (n + 1) → ℝ)
    (b : Fin k → ℝ) (p : Fin k) (hp : a p 0 ≠ 0) :
    (∃ x : Aff (n + 1), ∀ i, (∑ j, a i j * x j) = b i) ↔
      (∃ z : Aff n, ∀ i,
        (∑ j, (a p 0 * a i j.succ - a i 0 * a p j.succ) * z j) =
          a p 0 * b i - a i 0 * b p) := by
  have expand (i : Fin k) (z : Aff n) :
      (∑ j, (a p 0 * a i j.succ - a i 0 * a p j.succ) * z j) =
        a p 0 * (∑ j, a i j.succ * z j) - a i 0 * (∑ j, a p j.succ * z j) := by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [Fin.sum_univ_succ, expand]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.succ, fun i => ?_⟩
    linear_combination a p 0 * hx i - a i 0 * hx p
  · rintro ⟨z, hz⟩
    let q := (b p - ∑ j, a p j.succ * z j) / a p 0
    have hq : a p 0 * q + (∑ j, a p j.succ * z j) = b p := by
      have he : q * a p 0 = b p - ∑ j, a p j.succ * z j := div_mul_cancel₀ _ hp
      linear_combination he
    refine ⟨Fin.cons q z, fun i => ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ]
    apply mul_left_cancel₀ hp
    linear_combination hz i + a i 0 * hq

private theorem constructible_solutionSet {m k n : ℕ}
    (A : Fin k → Fin n → Poly m) (b : Fin k → Poly m) :
    Constructible m (solutionSet A b) := by
  classical
  induction n generalizing b with
  | zero =>
    convert (all_constructible (fun i : Fin k => {y | MvPolynomial.eval y (b i) = 0})
      (fun i => Constructible.zero (b i))) using 1
    ext y
    simp [solutionSet]
    exact forall_congr' fun _ => eq_comm
  | succ n ih =>
    let Z (i : Fin k) : Set (Aff m) := {y | MvPolynomial.eval y (A i 0) = 0}
    let T (i : Fin k) (j : Fin n) := A i j.succ
    let P (p i : Fin k) (j : Fin n) := A p 0 * T i j - A i 0 * T p j
    let d (p i : Fin k) := A p 0 * b i - A i 0 * b p
    have hZ (i : Fin k) : Constructible m (Z i) := Constructible.zero (A i 0)
    have hcases := ((all_constructible Z hZ).inter (ih T b)).union
      (any_constructible (fun p => (Z p)ᶜ ∩ solutionSet (P p) (d p))
        (fun p => (hZ p).compl.inter (ih (P p) (d p))))
    convert hcases using 1
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      solutionSet, Z, T, P, d, map_mul, map_sub]
    by_cases hz : ∀ i, MvPolynomial.eval y (A i 0) = 0
    · simp [hz]
      exact drop_head (fun i j => MvPolynomial.eval y (A i j))
        (fun i => MvPolynomial.eval y (b i)) hz
    · have hp : ∃ p, MvPolynomial.eval y (A p 0) ≠ 0 := not_forall.mp hz
      simp only [hz, false_and, false_or]
      constructor
      · intro hx
        obtain ⟨p, hp⟩ := hp
        exact ⟨p, hp, (eliminate_head (fun i j => MvPolynomial.eval y (A i j))
          (fun i => MvPolynomial.eval y (b i)) p hp).mp hx⟩
      · rintro ⟨p, hp, hx⟩
        exact (eliminate_head (fun i j => MvPolynomial.eval y (A i j))
          (fun i => MvPolynomial.eval y (b i)) p hp).mpr hx

end OMA.LinearFiber

theorem OMA.solution : type_of% @OMA.S_mo_349780.main := by
  intro n m F E k A b h
  convert LinearFiber.constructible_solutionSet A b using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (h _ _).mp ⟨hx, fun _ => rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hE, hF⟩ := (h y x).mpr hx
    exact ⟨x, hE, funext hF⟩
