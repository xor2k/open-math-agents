import OMAStatements.S_mo_265041

open OMA.S_mo_265041

open scoped BigOperators

lemma oma265041_mass_exact (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (Q : ℝ →₀ ℝ) (h : Exact μ Q 0) (S : Finset ℝ) (hS : Q.support ⊆ S) :
    (∑ a : S, Q a) = 1 := by
  classical
  have he := h (1 : Polynomial ℝ) (by simp)
  simp [MeasureTheory.measureReal_def] at he
  rw [Finsupp.sum_of_support_subset Q hS (fun _ w => w) (by simp)] at he
  exact (Finset.sum_coe_sort S (fun a => Q a)).trans he

lemma oma265041_tel (Q : ℕ → ℝ →₀ ℝ) (l : ℕ) (a : ℝ) :
    (∑ i ∈ Finset.range (l+1), delta Q i a) = Q l a := by
  induction l with
  | zero => simp [delta]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, delta]
    ring

lemma oma265041_delta_mass (Q : ℕ → ℝ →₀ ℝ) (S : Finset ℝ) (i : ℕ)
    (h : ∀ j ≤ i, (∑ a : S, Q j a) = 1) :
    (∑ a : S, delta Q i a) = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simpa [delta] using h 0 (by omega)
  | succ i =>
    simp only [delta, Finset.sum_sub_distrib, Nat.succ_ne_zero, if_false]
    rw [h (i+1) (by omega), h i (by omega), sub_self]

lemma oma265041_sum_cons {A : Type} [Fintype A] {n : ℕ}
    (f : (Fin (n+1) → A) → ℝ) :
    (∑ y, f y) = ∑ a : A, ∑ z : Fin n → A, f (Fin.cons a z) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma oma265041_factor {A : Type} [Fintype A] (val : A → ℝ) (Q : ℕ → ℝ →₀ ℝ)
    (n l : ℕ) (f : A → ℝ) (g : (Fin n → A) → ℝ) :
    (∑ a : A, ∑ z : Fin n → A, (f a * g z) *
      grid Q (n+1) l (fun j => val (@Fin.cons n (fun _ => A) a z j))) =
    ∑ i ∈ Finset.range (l+1), (∑ a : A, f a * delta Q i (val a)) *
      (∑ z : Fin n → A, g z * grid Q n (l-i) (fun j => val (z j))) := by
  classical
  conv_lhs => simp only [grid, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → A)))
    (t := Finset.range (l+1))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → A)))
    (t := (Finset.univ : Finset A))]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro z hz
  ring

lemma oma265041_grid_mass (Q : ℕ → ℝ →₀ ℝ) (S : Finset ℝ)
    (n l : ℕ) (h : ∀ j ≤ l, (∑ a : S, Q j a) = 1) :
    (∑ y : Fin n → S, grid Q n l (fun j => (y j : ℝ))) = 1 := by
  classical
  induction n generalizing l with
  | zero => simp [grid]
  | succ n ih =>
    rw [oma265041_sum_cons]
    have hf := oma265041_factor (fun a : S => (a : ℝ)) Q n l (fun _ => 1) (fun _ => 1)
    simp only [mul_one, one_mul] at hf
    rw [hf]
    calc
      _ = ∑ i ∈ Finset.range (l+1), (if i = 0 then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hil : i ≤ l := by simpa using hi
        rw [ih (l-i) (fun j hj => h j (by omega)), mul_one,
          oma265041_delta_mass Q S i (fun j hj => h j (by omega))]
      _ = 1 := by simp

lemma oma265041_marginal (Q : ℕ → ℝ →₀ ℝ) (S : Finset ℝ)
    (a : S) (n l : ℕ) (k : Fin n) (h : ∀ j ≤ l, (∑ b : S, Q j b) = 1) :
    (∑ y : Fin n → S, (if y k = a then 1 else 0) *
      grid Q n l (fun j => (y j : ℝ))) = Q l a := by
  classical
  induction n generalizing l with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [oma265041_sum_cons]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      have hf := oma265041_factor (fun b : S => (b : ℝ)) Q n l
        (fun b => if b = a then 1 else 0) (fun _ => 1)
      simp only [mul_one, one_mul] at hf
      rw [hf]
      calc
        _ = ∑ i ∈ Finset.range (l+1), delta Q i a := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [oma265041_grid_mass Q S n (l-i) (fun j hj => h j (by omega)), mul_one]
          simp [ite_mul]
        _ = Q l a := oma265041_tel Q l a
    · simp only [Fin.cons_succ]
      have hf := oma265041_factor (fun b : S => (b : ℝ)) Q n l
        (fun _ => 1) (fun z => if z k = a then 1 else 0)
      simp only [one_mul] at hf
      rw [hf]
      calc
        _ = ∑ i ∈ Finset.range (l+1), (if i = 0 then Q (l-i) a else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hil : i ≤ l := by simpa using hi
          rw [ih (l-i) k (fun j hj => h j (by omega)),
            oma265041_delta_mass Q S i (fun j hj => h j (by omega))]
          simp [ite_mul]
        _ = Q l a := by simp

lemma oma265041_vanish (Q : ℕ → ℝ →₀ ℝ) (S : Finset ℝ) (a : S) (ha : Q 0 a = 0)
    (n l : ℕ) (y : Fin n → S)
    (hc : l < ∑ j, if y j = a then (1 : ℕ) else 0) :
    grid Q n l (fun j => (y j : ℝ)) = 0 := by
  classical
  induction n generalizing l with
  | zero => simp at hc
  | succ n ih =>
    rw [grid]
    apply Finset.sum_eq_zero
    intro i hi
    have hil : i ≤ l := by simpa using hi
    rw [Fin.sum_univ_succ] at hc
    by_cases h : y 0 = a
    · by_cases hi0 : i = 0
      · subst i
        simp [delta, h, ha]
      · apply mul_eq_zero_of_right
        apply ih
        simp only [h, if_true] at hc
        omega
    · apply mul_eq_zero_of_right
      apply ih
      simp only [h, if_false, zero_add] at hc
      omega

lemma oma265041_common_support (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (Q : ℕ → ℝ →₀ ℝ)
    (he : ∀ i, Exact μ (Q i) 0)
    (hg : ∀ n l x, 0 ≤ grid Q n l x) (l : ℕ) :
    (Q l).support ⊆ (Q 0).support := by
  classical
  intro x hx
  by_contra hx0
  have ha0 : Q 0 x = 0 := by simpa [Finsupp.mem_support_iff] using hx0
  have hpos : 0 < Q l x := by
    have hn := hg 1 l (fun _ => x)
    simp only [grid, mul_one, oma265041_tel] at hn
    exact lt_of_le_of_ne hn (Ne.symm (Finsupp.mem_support_iff.mp hx))
  let S := (Finset.range (l+1)).biUnion (fun j => (Q j).support)
  have hS (i : ℕ) (hi : i ≤ l) : (Q i).support ⊆ S := by
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hb⟩
  let a : S := ⟨x, hS l le_rfl hx⟩
  have hm (i : ℕ) (hi : i ≤ l) : (∑ b : S, Q i b) = 1 :=
    oma265041_mass_exact μ (Q i) (he i) S (hS i hi)
  obtain ⟨n, hn⟩ := exists_nat_gt ((l : ℝ) / Q l x)
  have hbound :
      (∑ y : Fin n → S, ∑ k : Fin n, (if y k = a then (1 : ℝ) else 0) *
        grid Q n l (fun j => (y j : ℝ))) ≤ (l : ℝ) * 1 := by
    calc
      _ ≤ ∑ y : Fin n → S, (l : ℝ) * grid Q n l (fun j => (y j : ℝ)) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [← Finset.sum_mul]
        by_cases hc : (∑ k : Fin n, if y k = a then (1 : ℕ) else 0) ≤ l
        · apply mul_le_mul_of_nonneg_right _ (hg n l _)
          exact_mod_cast hc
        · rw [oma265041_vanish Q S a ha0 n l y (by omega), mul_zero, mul_zero]
      _ = _ := by rw [← Finset.mul_sum, oma265041_grid_mass Q S n l hm]
  rw [Finset.sum_comm] at hbound
  simp_rw [oma265041_marginal Q S a n l _ hm] at hbound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hn)

theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  classical
  intro μ hμ Q hnull hint he hall
  by_contra hneg
  push Not at hneg
  have hs := oma265041_common_support μ Q he hneg
  let S := (Q 0).support
  let p : Polynomial ℝ := (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ^ 2
  have hp (x : ℝ) : p.eval x = (∏ a ∈ S, (x - a)) ^ 2 := by
    simp [p, Polynomial.eval_prod]
  obtain ⟨i, hi⟩ := hall p.natDegree
  have heval := hi p le_rfl
  have hq : (Q i).sum (fun x w => w * p.eval x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    change Q i x * p.eval x = 0
    rw [hp, Finset.prod_eq_zero (hs i hx) (sub_self x)]
    simp
  rw [hq] at heval
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
    (f := fun x => p.eval x) (fun x => by
      change 0 ≤ p.eval x
      rw [hp]
      positivity) (hint p)).mp heval.symm
  have hroot : ∀ᵐ x ∂μ, x ∈ (↑S : Set ℝ) := by
    filter_upwards [hae] with x hx
    by_contra h
    have hn : (∏ a ∈ S, (x - a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun a ha => sub_ne_zero.mpr (fun e => h (e.symm ▸ ha)))
    change p.eval x = 0 at hx
    exact (pow_ne_zero 2 hn) (by simpa only [hp] using hx)
  have hout : ∀ᵐ x ∂μ, x ∉ (↑S : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using hnull S
  have hfalse : ∀ᵐ _ : ℝ ∂μ, False := by
    filter_upwards [hroot, hout] with x hx hx'
    exact hx' hx
  simp [MeasureTheory.ae_iff] at hfalse
