import OMAStatements.S_mo_219703

/-!
The weighted graph Laplacian realizes Max-Cut in the one-term objective of
https://mathoverflow.net/questions/219703. The triangle gives a strict gap for
the semidefinite lift discussed there by mycal and Suvrit.
-/

namespace OMA.P_mo_219703

open Finset Matrix LiftedBoxOptimization
open scoped BigOperators

private lemma energy_nonnegative {V E : Type*} (G : EdgeData V E) (x : V → ℝ) :
    0 ≤ energy G x := by
  exact Finset.sum_nonneg fun e he ↦ mul_nonneg (G.nonnegative e he) (sq_nonneg _)

private lemma sum_incidence {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) (e : E) (x : V → ℝ) :
    ∑ i, x i * incidence G e i = x (G.leftEndpoint e) - x (G.rightEndpoint e) := by
  simp [incidence, mul_sub, mul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private lemma quadratic_laplacian {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) (x : V → ℝ) :
    quadratic (laplacian G) x = energy G x := by
  calc
    quadratic (laplacian G) x =
        ∑ i, ∑ j, ∑ e ∈ G.edges, x i * (G.weight e * incidence G e i * incidence G e j) * x j := by
      simp only [quadratic, laplacian, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ e ∈ G.edges, ∑ j, x i * (G.weight e * incidence G e i * incidence G e j) * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ e ∈ G.edges, ∑ i, ∑ j, x i * (G.weight e * incidence G e i * incidence G e j) * x j :=
      Finset.sum_comm
    _ = energy G x := by
      unfold energy
      apply Finset.sum_congr rfl
      intro e _
      rw [← sum_incidence G e x]
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma quadratic_coordinate {V : Type*} [DecidableEq V] [Fintype V] (i : V)
    (x : V → ℝ) : quadratic (coordinateMatrix i) x = x i ^ 2 := by
  simp [quadratic, coordinateMatrix, ite_and, mul_ite, ite_mul, Finset.sum_ite_eq', pow_two]

private lemma posSemidef_of_quadratic {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hs : ∀ i j, M i j = M j i) (hq : ∀ x, 0 ≤ quadratic M x) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change Mᴴ = M
    ext i j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hs j i
  · intro x
    simpa only [dotProduct, mulVec, star_trivial, Finset.mul_sum, quadratic, mul_assoc]
      using hq x

private lemma laplacian_posSemidef {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) : (laplacian G).PosSemidef := by
  apply posSemidef_of_quadratic
  · intro i j
    unfold laplacian
    apply Finset.sum_congr rfl
    intro e _
    ring
  · intro x
    rw [quadratic_laplacian]
    exact energy_nonnegative G x

private lemma coordinate_posSemidef {V : Type*} [DecidableEq V] [Fintype V] (i : V) :
    (coordinateMatrix i).PosSemidef := by
  apply posSemidef_of_quadratic
  · intro j k
    simp [coordinateMatrix, and_comm]
  · intro x
    rw [quadratic_coordinate]
    exact sq_nonneg _

private lemma liftedEnergy_outer {V E : Type*} (G : EdgeData V E) (x : V → ℝ) :
    liftedEnergy G (fun i j => x i * x j) = energy G x := by
  unfold liftedEnergy energy
  apply Finset.sum_congr rfl
  intro e _
  ring

private lemma energy_mix_le {V E : Type*} (G : EdgeData V E) (x y : V → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    energy G (fun i ↦ t * x i + (1 - t) * y i) ≤
      t * energy G x + (1 - t) * energy G y := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  let a := x (G.leftEndpoint e) - x (G.rightEndpoint e)
  let b := y (G.leftEndpoint e) - y (G.rightEndpoint e)
  have hdiff :
      (t * x (G.leftEndpoint e) + (1 - t) * y (G.leftEndpoint e)) -
        (t * x (G.rightEndpoint e) + (1 - t) * y (G.rightEndpoint e)) =
          t * a + (1 - t) * b := by
    dsimp [a, b]
    ring
  rw [hdiff]
  calc
    _ ≤ G.weight e * (t * a ^ 2 + (1 - t) * b ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (G.nonnegative e he)
      have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (a - b))
      nlinarith only [h]
    _ = _ := by
      change _ = t * (G.weight e * a ^ 2) + (1 - t) * (G.weight e * b ^ 2)
      ring

/-- In a single coordinate the point is an interpolation of the two box endpoints. -/
private lemma round_coordinate {V E : Type*} [DecidableEq V] (G : EdgeData V E)
    (x : V → ℝ) (i : V) (hx : inBox x) :
    ∃ a : ℝ, (a = -1 ∨ a = 1) ∧ energy G x ≤ energy G (Function.update x i a) := by
  let t := (1 + x i) / 2
  let hi := Function.update x i 1
  let lo := Function.update x i (-1)
  obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have hmix : (fun j ↦ t * hi j + (1 - t) * lo j) = x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [hi, lo, Function.update_self]
      dsimp [t]
      ring
    · simp only [hi, lo, Function.update_of_ne hj]
      ring
  have h := energy_mix_le G hi lo ht ht'
  rw [hmix] at h
  have hmax : energy G x ≤ max (energy G hi) (energy G lo) := calc
    _ ≤ t * energy G hi + (1 - t) * energy G lo := h
    _ ≤ t * max (energy G hi) (energy G lo) + (1 - t) * max (energy G hi) (energy G lo) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht'))
    _ = _ := by ring
  rcases le_max_iff.mp hmax with hhi | hlo
  · exact ⟨1, Or.inr rfl, hhi⟩
  · exact ⟨-1, Or.inl rfl, hlo⟩

private lemma round_on {V E : Type*} [DecidableEq V] (G : EdgeData V E)
    (s : Finset V) (x : V → ℝ) (hx : inBox x) :
    ∃ y : V → ℝ, inBox y ∧ energy G x ≤ energy G y ∧
      ∀ i ∈ s, y i = -1 ∨ y i = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨y, hy, hxy, hprev⟩ := ih
    obtain ⟨a, ha, hea⟩ := round_coordinate G y i hy
    refine ⟨Function.update y i a, ?_, hxy.trans hea, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rcases ha with rfl | rfl <;> simp
      · simpa only [Function.update_of_ne hj] using hy j
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using ha
      · rw [Function.update_of_ne hji]
        exact hprev j ((Finset.mem_insert.mp hj).resolve_left hji)

private lemma exists_sign_energy_ge {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) (x : V → ℝ) (hx : inBox x) :
    ∃ b : V → Bool, energy G x ≤ energy G (sign b) := by
  classical
  obtain ⟨y, _, hxy, he⟩ := round_on G univ x hx
  let b : V → Bool := fun i ↦ decide (y i = 1)
  have hb : sign b = y := by
    funext i
    rcases he i (mem_univ i) with hi | hi <;> norm_num [sign, b, hi]
  exact ⟨b, hb.symm ▸ hxy⟩

private lemma sign_inBox {V : Type*} (b : V → Bool) : inBox (sign b) := by
  intro i
  cases h : b i <;> simp [sign, h]

private lemma energy_sign {V E : Type*} (G : EdgeData V E) (b : V → Bool) :
    energy G (sign b) = 4 * cut G b := by
  simp only [energy, cut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases hl : b (G.leftEndpoint e) <;> cases hr : b (G.rightEndpoint e) <;>
    norm_num [sign, hl, hr] <;> ring

private lemma maxCut_decision {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) {k : ℝ} (hk : 0 ≤ k) :
    (∃ x : V → ℝ, (∀ i, quadratic (coordinateMatrix i) x ≤ 1) ∧
      Real.log (1 + 4 * k) ≤ oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x) ↔
      ∃ b, k ≤ cut G b := by
  have threshold (x : V → ℝ) :
      Real.log (1 + 4 * k) ≤ oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x ↔
        4 * k ≤ energy G x := by
    have hz : quadratic (0 : Matrix V V ℝ) x = 0 := by simp [quadratic]
    have hobj : oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x =
        Real.log (1 + energy G x) := by
      simp [oneTerm, hz, quadratic_laplacian]
    rw [hobj, Real.log_le_log_iff (by linarith) (by linarith [energy_nonnegative G x])]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, hx, hlog⟩
    have hbox : inBox x := by
      simpa only [inBox, quadratic_coordinate, sq_le_one_iff_abs_le_one] using hx
    obtain ⟨b, hb⟩ := exists_sign_energy_ge G x hbox
    rw [energy_sign] at hb
    exact ⟨b, by linarith [(threshold x).mp hlog]⟩
  · rintro ⟨b, hb⟩
    refine ⟨sign b, ?_, (threshold (sign b)).mpr ?_⟩
    · simpa only [inBox, quadratic_coordinate, sq_le_one_iff_abs_le_one] using sign_inBox b
    · rw [energy_sign]
      linarith

private lemma triangle_cut (b : Fin 3 → Bool) :
    cut triangle b = (if b 0 ≠ b 1 then 1 else 0) +
      (if b 1 ≠ b 2 then 1 else 0) + (if b 2 ≠ b 0 then 1 else 0) := by
  simp only [cut, triangle, Fin.sum_univ_three, id_eq]
  rfl

private lemma triangle_cut_le (b : Fin 3 → Bool) : cut triangle b ≤ 2 := by
  rw [triangle_cut]
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> norm_num [h0, h1, h2]

private lemma triangle_box_max :
    (∀ x, inBox x → energy triangle x ≤ 8) ∧ (∃ x, inBox x ∧ energy triangle x = 8) := by
  constructor
  · intro x hx
    obtain ⟨b, hb⟩ := exists_sign_energy_ge triangle x hx
    rw [energy_sign] at hb
    linarith [triangle_cut_le b]
  · let b : Fin 3 → Bool := fun i ↦ decide (i = 0)
    refine ⟨sign b, sign_inBox b, ?_⟩
    have h0 : b 0 = true := rfl
    have h1 : b 1 = false := rfl
    have h2 : b 2 = false := rfl
    norm_num [energy_sign, triangle_cut, h0, h1, h2]

private lemma triangle_certificate :
    triangleCertificate.PosSemidef ∧ (∀ i, triangleCertificate i i = 1) ∧
      liftedEnergy triangle triangleCertificate = 9 := by
  refine ⟨?_, fun i ↦ by simp [triangleCertificate], ?_⟩
  · apply posSemidef_of_quadratic
    · intro i j
      simp [triangleCertificate, eq_comm]
    · intro x
      have hq : quadratic triangleCertificate x =
          ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 2 := by
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp only [quadratic, triangleCertificate, Fin.sum_univ_three, h01, h02, h12,
          h01.symm, h02.symm, h12.symm, if_false, if_true]
        ring
      rw [hq]
      positivity
  · norm_num [liftedEnergy, triangle, triangleCertificate, Fin.sum_univ_three]

end OMA.P_mo_219703

open OMA.P_mo_219703

theorem OMA.solution : type_of% @OMA.S_mo_219703.main := by
  refine ⟨?_, @liftedEnergy_outer, triangle_certificate, triangle_box_max⟩
  intro V E _ _ G k hk
  exact ⟨laplacian_posSemidef G, coordinate_posSemidef, maxCut_decision G hk⟩
