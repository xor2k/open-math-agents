import OMAStatements.S_mo_247806
open OMA.S_mo_247806

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  intro s hs
  let f (n : ℕ) : ℂ := 1 / (n : ℂ) ^ s
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  let large : Set ℕ := {n | 1 < n}
  let prime : Set large := {n | (n : ℕ).Prime}
  have hlarge : Summable (fun n : large => f n) := hf.subtype _
  have hsmall : (∑' n : (largeᶜ : Set ℕ), f n) = 1 := by
    let one : (largeᶜ : Set ℕ) := ⟨1, by simp [large]⟩
    rw [tsum_eq_single one]
    · simp [one, f]
    · intro n hn
      have hle : (n : ℕ) ≤ 1 := Nat.le_of_not_gt n.property
      have hne : (n : ℕ) ≠ 1 := fun h => hn (Subtype.ext h)
      have hzero : (n : ℕ) = 0 := by omega
      simp [f, hzero, Complex.zero_cpow hs₀]
  have hsplit :
      (∑' n : large, f n) + (∑' n : (largeᶜ : Set ℕ), f n) = ∑' n : ℕ, f n :=
    hlarge.tsum_add_tsum_compl (hf.subtype _)
  have hsplitLarge :
      (∑' n : (primeᶜ : Set large), f n.val) + (∑' n : prime, f n.val) =
        ∑' n : large, f n := by
    rw [add_comm]
    exact Summable.tsum_add_tsum_compl (s := prime) (hlarge.subtype _) (hlarge.subtype _)
  let ePrime : prime ≃ {p : ℕ // p.Prime} :=
    { toFun := fun n => ⟨n.val.val, n.property⟩
      invFun := fun n => ⟨⟨n.val, n.property.one_lt⟩, n.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eComp : (primeᶜ : Set large) ≃ {n : ℕ // 1 < n ∧ ¬ n.Prime} :=
    { toFun := fun n => ⟨n.val.val, n.val.property, n.property⟩
      invFun := fun n => ⟨⟨n.val, n.property.1⟩, n.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change 1 + (∑' n : {n : ℕ // 1 < n ∧ ¬ n.Prime}, f n) +
    (∑' p : {p : ℕ // p.Prime}, f p) = riemannZeta s
  rw [← eComp.tsum_eq (fun n => f n.val), ← ePrime.tsum_eq (fun n => f n.val)]
  change 1 + (∑' n : (primeᶜ : Set large), f n.val) +
    (∑' n : prime, f n.val) = riemannZeta s
  rw [add_assoc, hsplitLarge, add_comm 1, ← hsmall, hsplit]
  exact (zeta_eq_tsum_one_div_nat_cpow hs).symm
