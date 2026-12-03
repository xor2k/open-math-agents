import OMAStatements.S_mo_306904

namespace OMA.S_mo_306904

private lemma card_mergedParts {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  classical
  simp only [mergedParts, Multiset.card_map, Finset.card_val, Finset.card_univ]
  rw [Nat.card_eq_fintype_card]
  convert Fintype.card_congr (Equiv.refl _)

private lemma abs_coefficient {m : ℕ} (a : Fin m → ℕ) (b : Multiset ℕ) :
    |coefficient a b| =
      (∑ σ : Equiv.Perm (Fin m), if mergedParts a σ = b then (1 : ℝ) else 0) /
        labelingFactor a := by
  classical
  have hsum : (∑ σ : Equiv.Perm (Fin m),
      if mergedParts a σ = b then (-1 : ℝ) ^ (m - Nat.card (Cycles σ)) else 0) =
      (-1 : ℝ) ^ (m - b.card) *
        ∑ σ : Equiv.Perm (Fin m), if mergedParts a σ = b then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [← h, card_mergedParts, mul_one]
    · rw [mul_zero]
  rw [coefficient, hsum, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]

private lemma mergedParts_pos {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) {x : ℕ} (hx : x ∈ mergedParts a σ) : 0 < x := by
  classical
  simp only [mergedParts, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨c, rfl⟩
  obtain ⟨i, hi⟩ := Quotient.exists_rep c
  refine lt_of_lt_of_le (ha i) ?_
  simpa [hi] using Finset.single_le_sum (f := fun j : Fin m =>
    if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j = c then a j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma mergedParts_sum {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i : Fin m, a i := by
  classical
  let := Fintype.ofFinite (Cycles σ)
  change (∑ c : Cycles σ, ∑ i : Fin m,
    if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c then a i else 0) = ∑ i : Fin m, a i
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private noncomputable def mergedPartsPartition {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) : Nat.Partition (∑ i, a i) where
  parts := mergedParts a σ
  parts_pos hx := mergedParts_pos a ha σ hx
  parts_sum := mergedParts_sum a σ

private lemma sameCycle_decomposeFin_zero_zero {n : ℕ} (e : Equiv.Perm (Fin n)) (z : ℤ) :
    (Equiv.Perm.decomposeFin.symm (0, e) ^ z) 0 = 0 := by
  have h1 : Equiv.Perm.decomposeFin.symm (0, e) 0 = 0 :=
    Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hinv : (Equiv.Perm.decomposeFin.symm (0, e))⁻¹ 0 = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h1, ih]
  | pred i ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma zpow_decomposeFin_zero_succ {n : ℕ} (e : Equiv.Perm (Fin n)) (z : ℤ) (x : Fin n) :
    (Equiv.Perm.decomposeFin.symm (0, e) ^ z) x.succ = ((e ^ z) x).succ := by
  have h1 : ∀ y : Fin n, Equiv.Perm.decomposeFin.symm (0, e) y.succ = (e y).succ := by
    intro y
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne] <;>
      simp [Fin.succ_ne_zero]
  have hinv : ∀ y : Fin n, (Equiv.Perm.decomposeFin.symm (0, e))⁻¹ y.succ = (e⁻¹ y).succ := by
    intro y
    rw [Equiv.Perm.inv_eq_iff_eq, h1]
    simp
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h1]
  | pred i ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv]

private lemma card_cycles_decomposeFin_zero {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (0, e))) = Nat.card (Cycles e) + 1 := by
  let σ := Equiv.Perm.decomposeFin.symm (0, e)
  have hsame : ∀ x y : Fin n, e.SameCycle x y ↔ σ.SameCycle x.succ y.succ := by
    intro x y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, zpow_decomposeFin_zero_succ e z x⟩
    · rintro ⟨z, hz⟩
      rw [zpow_decomposeFin_zero_succ] at hz
      exact ⟨z, Fin.succ_injective _ hz⟩
  have hzero : ∀ u v : Fin (n + 1), σ.SameCycle u v → (u = 0 ↔ v = 0) := by
    intro u v ⟨z, hz⟩
    constructor
    · rintro rfl
      rw [← hz, sameCycle_decomposeFin_zero_zero]
    · rintro rfl
      by_contra hu
      obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.mpr hu
      rw [zpow_decomposeFin_zero_succ] at hz
      exact Fin.succ_ne_zero _ hz
  let toFun : Option (Cycles e) → Cycles σ := fun o =>
    match o with
    | none => Quotient.mk _ 0
    | some c => Quotient.liftOn c (fun x => Quotient.mk _ x.succ)
        (fun _ _ h => Quotient.sound ((hsame _ _).mp h))
  let invFun : Cycles σ → Option (Cycles e) :=
    Quotient.lift
      (fun u => Fin.cases none (fun x => some (Quotient.mk _ x)) u)
      (fun u v (h : σ.SameCycle u v) => by
        cases u using Fin.cases with
        | zero =>
          have hv : v = 0 := (hzero 0 v h).mp rfl
          subst hv; rfl
        | succ x =>
          have hv : v ≠ 0 := fun h0 => Fin.succ_ne_zero x ((hzero x.succ v h).mpr h0)
          obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hv
          simp only [Fin.cases_succ]
          congr 1
          exact Quotient.sound ((hsame x y).mpr h))
  have equiv : Option (Cycles e) ≃ Cycles σ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some c => induction c using Quotient.ind with | _ x => rfl
      right_inv := fun c => by
        induction c using Quotient.ind with
        | _ u => cases u using Fin.cases <;> rfl }
  let := Fintype.ofFinite (Cycles e)
  rw [← Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

private lemma card_cycles_decomposeFin_succ {n : ℕ} (k : Fin n) (e : Equiv.Perm (Fin n)) :
    Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (k.succ, e))) = Nat.card (Cycles e) := by
  let σ := Equiv.Perm.decomposeFin.symm (k.succ, e)
  let rep : Fin (n + 1) → Fin n := Fin.cases k id
  have hσ0 : σ 0 = k.succ := Equiv.Perm.decomposeFin_symm_apply_zero k.succ e
  have hσsucc : ∀ x : Fin n, σ x.succ = if e x = k then 0 else (e x).succ := by
    intro x
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    split_ifs with h
    · rw [h, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr h)]
  have hstep : ∀ x : Fin n, σ.SameCycle x.succ (e x).succ := by
    intro x
    by_cases h : e x = k
    · refine ⟨2, ?_⟩
      change (σ * σ) x.succ = (e x).succ
      rw [Equiv.Perm.mul_apply, hσsucc, if_pos h, hσ0, h]
    · refine ⟨1, ?_⟩
      change σ x.succ = (e x).succ
      rw [hσsucc, if_neg h]
  have hfwd : ∀ x y : Fin n, e.SameCycle x y → σ.SameCycle x.succ y.succ := by
    rintro x y ⟨z, rfl⟩
    induction z using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
    | pred i ih =>
      have h1 : σ.SameCycle ((e ^ (-(i : ℤ) - 1)) x).succ ((e ^ (-(i : ℤ))) x).succ := by
        have := hstep ((e ^ (-(i : ℤ) - 1)) x)
        rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
      exact ih.trans h1.symm
  have hrep1 : ∀ u : Fin (n + 1), e.SameCycle (rep u) (rep (σ u)) := by
    intro u
    cases u using Fin.cases with
    | zero =>
      rw [hσ0]
      exact Equiv.Perm.SameCycle.refl _ _
    | succ x =>
      rw [hσsucc]
      split_ifs with h
      · simp only [rep, Fin.cases_zero, Fin.cases_succ, id_eq]
        exact ⟨1, by simp [h]⟩
      · simp only [rep, Fin.cases_succ, id_eq]
        exact ⟨1, by simp⟩
  have hbwd : ∀ u v : Fin (n + 1), σ.SameCycle u v → e.SameCycle (rep u) (rep v) := by
    rintro u v ⟨z, rfl⟩
    induction z using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hrep1 _)
    | pred i ih =>
      have h1 : e.SameCycle (rep ((σ ^ (-(i : ℤ) - 1)) u)) (rep ((σ ^ (-(i : ℤ))) u)) := by
        have := hrep1 ((σ ^ (-(i : ℤ) - 1)) u)
        rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
      exact ih.trans h1.symm
  let equiv : Cycles e ≃ Cycles σ :=
    { toFun := Quotient.map Fin.succ (fun _ _ h => hfwd _ _ h)
      invFun := Quotient.map rep (fun _ _ h => hbwd _ _ h)
      left_inv := fun c => by
        induction c using Quotient.ind with | _ x => rfl
      right_inv := fun c => by
        induction c using Quotient.ind with
        | _ u =>
          cases u using Fin.cases with
          | zero =>
            change Quotient.mk (Equiv.Perm.SameCycle.setoid σ) k.succ = Quotient.mk _ 0
            exact Quotient.sound ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]; exact hσ0⟩
          | succ x => rfl }
  exact (Nat.card_congr equiv).symm

private lemma sum_perm_pow_card_cycles (m : ℕ) (z : ℝ) :
    (∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (Cycles σ)) = ∏ i : Fin m, (z + i.val) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_succ, card_cycles_decomposeFin_zero, card_cycles_decomposeFin_succ]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    rw [← Finset.sum_mul]
    ring

end OMA.S_mo_306904

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  classical
  simp_rw [OMA.S_mo_306904.abs_coefficient, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      (∑ b : Nat.Partition (∑ i, a i),
        (if OMA.S_mo_306904.mergedParts a σ = b.parts then (1 : ℝ) else 0) * z ^ b.parts.card) =
        z ^ Nat.card (OMA.S_mo_306904.Cycles σ) := by
    intro σ
    let b₀ := OMA.S_mo_306904.mergedPartsPartition a ha σ
    have huniq : ∀ b : Nat.Partition (∑ i, a i),
        OMA.S_mo_306904.mergedParts a σ = b.parts ↔ b = b₀ := by
      intro b
      constructor
      · intro h
        ext1
        exact h.symm
      · rintro rfl
        rfl
    simp_rw [huniq]
    simp [b₀, OMA.S_mo_306904.mergedPartsPartition, OMA.S_mo_306904.card_mergedParts]
  simp_rw [hinner]
  exact OMA.S_mo_306904.sum_perm_pow_card_cycles m z
