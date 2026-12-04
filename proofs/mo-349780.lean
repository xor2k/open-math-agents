import OMAStatements.S_mo_349780

open OMA.S_mo_349780

lemma oma349780_all {m : ℕ} {ι : Type*} [Fintype ι] (S : ι → Set (Aff m))
    (hS : ∀ i, Constructible m (S i)) :
    Constructible m {y | ∀ i, y ∈ S i} := by
  classical
  have h (s : Finset ι) : Constructible m {y | ∀ i ∈ s, y ∈ S i} := by
    induction s using Finset.induction_on with
    | empty =>
      convert Constructible.zero (0 : Poly m) using 1
      ext y
      simp
    | @insert i s hi ih =>
      convert (hS i).inter ih using 1
      ext y
      simp [forall_eq_or_imp]
  simpa using h Finset.univ

lemma oma349780_any {m : ℕ} {ι : Type*} [Fintype ι] (S : ι → Set (Aff m))
    (hS : ∀ i, Constructible m (S i)) :
    Constructible m {y | ∃ i, y ∈ S i} := by
  classical
  convert (oma349780_all (fun i => (S i)ᶜ) (fun i => (hS i).compl)).compl using 1
  ext y
  simp

lemma oma349780_pivot {ι : Type*} (c d e : ι → ℝ) (p : ι) (hp : c p ≠ 0) :
    (∃ t : ℝ, ∀ i, c i * t + d i = e i) ↔
      ∀ i, c p * d i - c i * d p = c p * e i - c i * e p := by
  constructor
  · rintro ⟨t, h⟩ i
    linear_combination c p * h i - c i * h p
  · intro h
    refine ⟨(e p - d p) / c p, fun i => ?_⟩
    have ht : c p * ((e p - d p) / c p) = e p - d p := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hp
    apply mul_left_cancel₀ hp
    linear_combination h i + c i * ht

def oma349780_system {m n k : ℕ} (A : Fin k → Fin n → Poly m)
    (b : Fin k → Poly m) : Set (Aff m) :=
  {y | ∃ x : Aff n, ∀ i, (∑ j, MvPolynomial.eval y (A i j) * x j) =
    MvPolynomial.eval y (b i)}

lemma oma349780_system_constructible (m n k : ℕ) (A : Fin k → Fin n → Poly m)
    (b : Fin k → Poly m) : Constructible m (oma349780_system A b) := by
  classical
  induction n generalizing b with
  | zero =>
    have h := oma349780_all (fun i : Fin k => {y | MvPolynomial.eval y (b i) = 0})
      (fun i => Constructible.zero (b i))
    convert h using 1
    ext y
    change (∃ x : Aff 0, ∀ i, (∑ j, MvPolynomial.eval y (A i j) * x j) =
      MvPolynomial.eval y (b i)) ↔ ∀ i, MvPolynomial.eval y (b i) = 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨fun h i => (h.choose_spec i).symm, fun h => ⟨Fin.elim0, fun i => (h i).symm⟩⟩
  | succ n ih =>
    let C : Fin k → Poly m := fun i => A i 0
    let D : Fin k → Fin n → Poly m := fun i j => A i j.succ
    let P : Fin k → Fin k → Fin n → Poly m := fun p i j =>
      C p * D i j - C i * D p j
    let q : Fin k → Fin k → Poly m := fun p i => C p * b i - C i * b p
    have hC : Constructible m {y | ∀ i, MvPolynomial.eval y (C i) = 0} :=
      oma349780_all (fun i => {y | MvPolynomial.eval y (C i) = 0})
        (fun i => Constructible.zero (C i))
    have hP := oma349780_any
      (fun p : Fin k => {y | MvPolynomial.eval y (C p) = 0}ᶜ ∩ oma349780_system (P p) (q p))
      (fun p => (Constructible.zero (C p)).compl.inter (ih (P p) (q p)))
    convert (hC.inter (ih D b)).union hP using 1
    ext y
    let c : Fin k → ℝ := fun i => MvPolynomial.eval y (C i)
    let d (x : Aff n) (i : Fin k) : ℝ := ∑ j, MvPolynomial.eval y (D i j) * x j
    let e : Fin k → ℝ := fun i => MvPolynomial.eval y (b i)
    have hsplit : y ∈ oma349780_system A b ↔
        ∃ x : Aff n, ∃ t : ℝ, ∀ i, c i * t + d x i = e i := by
      change (∃ x : Aff (n + 1), ∀ i, (∑ j, MvPolynomial.eval y (A i j) * x j) =
        e i) ↔ _
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨fun j => x j.succ, x 0, fun i => ?_⟩
        simpa only [Fin.sum_univ_succ] using hx i
      · rintro ⟨x, t, hx⟩
        refine ⟨Fin.cons t x, fun i => ?_⟩
        simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hx i
    have hreduce (p : Fin k) : y ∈ oma349780_system (P p) (q p) ↔
        ∃ x : Aff n, ∀ i, c p * d x i - c i * d x p = c p * e i - c i * e p := by
      change (∃ x : Aff n, ∀ i, (∑ j, MvPolynomial.eval y (P p i j) * x j) =
        MvPolynomial.eval y (q p i)) ↔ _
      simp only [P, q, d, c, e, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hsplit]
    change (∃ x : Aff n, ∃ t : ℝ, ∀ i, c i * t + d x i = e i) ↔
      ((∀ i, c i = 0) ∧ (∃ x : Aff n, ∀ i, d x i = e i)) ∨
        ∃ p, c p ≠ 0 ∧ y ∈ oma349780_system (P p) (q p)
    constructor
    · rintro ⟨x, t, hx⟩
      by_cases hc : ∀ i, c i = 0
      · exact Or.inl ⟨hc, x, fun i => by simpa [hc i] using hx i⟩
      · obtain ⟨p, hp⟩ := not_forall.mp hc
        exact Or.inr ⟨p, hp, (hreduce p).2 ⟨x, (oma349780_pivot c (d x) e p hp).1 ⟨t, hx⟩⟩⟩
    · rintro (⟨hc, x, hx⟩ | ⟨p, hp, h⟩)
      · exact ⟨x, 0, fun i => by simpa using hx i⟩
      · obtain ⟨x, hx⟩ := (hreduce p).1 h
        exact ⟨x, (oma349780_pivot c (d x) e p hp).2 hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_349780.main := by
  intro n m F E k A b h
  convert oma349780_system_constructible m n k A b using 1
  ext y
  change (∃ x : Aff n, (∀ p ∈ E, MvPolynomial.eval x p = 0) ∧
    (fun j => MvPolynomial.eval x (F j)) = y) ↔ _
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, (h y x).1 ⟨hx, fun j => congrFun hxy j⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hE, hF⟩ := (h y x).2 hx
    exact ⟨x, hE, funext hF⟩
