import OMAStatements.S_mo_186503

open scoped BigOperators

private def pairing {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private theorem pairing_swap {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (x y : ι → ℝ) : pairing A y x = pairing A x y := by
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]
  ring

private theorem pairing_add_self {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (x y : ι → ℝ) :
    pairing A (x + y) (x + y) = pairing A x x + pairing A y y + 2 * pairing A x y := by
  have h := pairing_swap hA x y
  simp only [pairing, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib] at h ⊢
  linarith

private theorem pairing_sub_self {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (x y : ι → ℝ) :
    pairing A (x - y) (x - y) = pairing A x x + pairing A y y - 2 * pairing A x y := by
  have h := pairing_swap hA x y
  simp only [pairing, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

private theorem pairing_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    pairing A (Pi.single i 1) (Pi.single j 1) = A i j := by
  classical
  unfold pairing
  simp [Pi.single_apply, ite_mul, mul_ite]

private def tensorMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ :=
  fun u v ↦ ∏ k, A (u k) (v k)

private def tensorVector {d n : ℕ} (x : Fin n → Fin d → ℝ) (u : Fin n → Fin d) : ℝ :=
  ∏ k, x k (u k)

private theorem tensorVector_nonneg {d n : ℕ} {x : Fin n → Fin d → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (u : Fin n → Fin d) : 0 ≤ tensorVector x u :=
  Finset.prod_nonneg fun k _ ↦ hx k (u k)

private theorem pairing_tensor {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin n → Fin d → ℝ) :
    pairing (tensorMatrix A n) (tensorVector x) (tensorVector y) =
      ∏ k, pairing A (x k) (y k) := by
  classical
  simp only [pairing, tensorMatrix, tensorVector, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ ↦
    (Fintype.prod_sum fun (k : Fin n) (j : Fin d) ↦ x k (u k) * A (u k) j * y k j).symm

private theorem power_amplification {a b s t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : 0 < t) :
    ∃ n : ℕ, s * a ^ n < t * b ^ n := by
  obtain rfl | ha := ha.eq_or_lt
  · exact ⟨1, by simpa using mul_pos ht hab⟩
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / t) ((one_lt_div ha).2 hab)
    refine ⟨n, ?_⟩
    rw [div_pow] at hn
    have h := (div_lt_div_iff₀ ht (pow_pos ha n)).1 hn
    rwa [mul_comm (b ^ n) t] at h

theorem OMA.solution : type_of% @OMA.S_mo_186503.main := by
  classical
  rintro ⟨d, A, hA, hcop, hnpsd, hneg⟩
  push Not at hneg
  obtain ⟨i, j, hij⟩ := hneg
  have cop {n : ℕ} (hn : 0 < n) (x : (Fin n → Fin d) → ℝ) (hx : ∀ u, 0 ≤ x u) :
      0 ≤ pairing (tensorMatrix A n) x x := hcop n hn x hx
  have cop_one (x : Fin d → ℝ) (hx : ∀ u, 0 ≤ x u) : 0 ≤ pairing A x x := by
    let f : Fin 1 → Fin d → ℝ := fun _ ↦ x
    simpa [pairing_tensor, f] using
      cop Nat.one_pos (tensorVector f) (tensorVector_nonneg fun _ ↦ hx)
  have hnform : ¬ ∀ z, 0 ≤ pairing A z z := by
    intro hz
    refine hnpsd (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hA) ?_)
    intro z
    simpa [pairing, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hz z
  push Not at hnform
  obtain ⟨z, hz⟩ := hnform
  let p := z⁺
  let q := z⁻
  have hp : ∀ k, 0 ≤ p k := posPart_nonneg z
  have hq : ∀ k, 0 ≤ q k := negPart_nonneg z
  have hzpq : z = p - q := (posPart_sub_negPart z).symm

  let a := pairing A p p
  let b := pairing A q q
  let c := pairing A p q
  have ha : 0 ≤ a := cop_one p hp
  have hb : 0 ≤ b := cop_one q hq
  have hcross : a + b < 2 * c := by
    rw [hzpq, pairing_sub_self hA] at hz
    change a + b - 2 * c < 0 at hz
    linarith
  have hab : a * b < c * c := by
    have hc : 0 < c := by linarith
    have h := mul_pos (sub_pos.mpr hcross) (show 0 < 2 * c + (a + b) by positivity)
    nlinarith [sq_nonneg (a - b)]

  -- Swapping the two blocks makes the two diagonal factors equal to a * b.
  obtain ⟨n, hn⟩ := power_amplification (s := A i i + A j j)
    (mul_nonneg ha hb) hab (show 0 < -(2 * A i j) by linarith)
  let f : Fin ((n + n) + 1) → Fin d → ℝ :=
    Fin.cons (Pi.single i 1) (Fin.append (fun _ : Fin n ↦ p) (fun _ : Fin n ↦ q))
  let g : Fin ((n + n) + 1) → Fin d → ℝ :=
    Fin.cons (Pi.single j 1) (Fin.append (fun _ : Fin n ↦ q) (fun _ : Fin n ↦ p))
  have hf : ∀ k u, 0 ≤ f k u := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_add, f, Fin.cons_zero, Fin.cons_succ,
      Fin.append_left, Fin.append_right]
    exact ⟨fun u ↦ by simp [Pi.single_apply, ite_nonneg], fun _ ↦ hp, fun _ ↦ hq⟩
  have hg : ∀ k u, 0 ≤ g k u := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_add, g, Fin.cons_zero, Fin.cons_succ,
      Fin.append_left, Fin.append_right]
    exact ⟨fun u ↦ by simp [Pi.single_apply, ite_nonneg], fun _ ↦ hq, fun _ ↦ hp⟩
  have ht : (tensorMatrix A ((n + n) + 1)).IsSymm := by
    apply Matrix.ext
    intro u v
    change (∏ k : Fin ((n + n) + 1), A (v k) (u k)) = ∏ k, A (u k) (v k)
    exact Finset.prod_congr rfl fun k _ ↦ hA.apply (u k) (v k)
  have h := cop (Nat.succ_pos (n + n)) (tensorVector f + tensorVector g)
      (fun u ↦ add_nonneg (tensorVector_nonneg hf u) (tensorVector_nonneg hg u))
  rw [pairing_add_self ht] at h
  simp only [pairing_tensor, Fin.prod_univ_succ, Fin.prod_univ_add, f, g, Fin.cons_zero,
    Fin.cons_succ, Fin.append_left, Fin.append_right, pairing_single, Fin.prod_const,
    pairing_swap hA p q] at h
  change 0 ≤ A i i * (a ^ n * b ^ n) + A j j * (b ^ n * a ^ n) +
    2 * (A i j * (c ^ n * c ^ n)) at h
  rw [← mul_pow, ← mul_pow, ← mul_pow, mul_comm b a] at h
  nlinarith only [h, hn]
