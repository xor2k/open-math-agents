import OMAStatements.S_mo_249515

open OMA.S_mo_249515
open scoped BigOperators

private lemma energy_nonneg {I : Type*} [Fintype I] (f : I → ℝ) :
    0 ≤ energy f :=
  Finset.sum_nonneg fun i _ => sq_nonneg (f i)

private lemma energy_comp_equiv {I : Type*} [Fintype I] (r : I ≃ I) (f : I → ℝ) :
    energy (f ∘ r) = energy f :=
  Equiv.sum_comp r (fun i => (f i)^2)

private lemma abs_pairing_le {I : Type*} [Fintype I] (f g : I → ℝ) {c E : ℝ}
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hg : energy g ≤ c^2 * E) :
    |pairing f g| ≤ c * (energy f + E) / 2 := by
  have hf := energy_nonneg f
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  calc
    |pairing f g| ^ 2 = pairing f g ^ 2 := sq_abs _
    _ ≤ energy f * energy g := Finset.sum_mul_sq_le_sq_mul_sq _ f g
    _ ≤ energy f * (c^2 * E) := mul_le_mul_of_nonneg_left hg hf
    _ ≤ (c * (energy f + E) / 2)^2 := by
      nlinarith only [sq_nonneg (c * (energy f - E))]

private lemma pairing_cloud {V P : Type*} [Fintype V] [Fintype P]
    (B : Matrix P P ℝ) (hsym : ∀ i j, B i j = B j i) (f g : V × P → ℝ) :
    pairing f (cloud B g) = pairing (cloud B f) g := by
  simp only [pairing, Fintype.sum_prod_type, cloud]
  apply Finset.sum_congr rfl
  intro v _
  calc
    (∑ p, f (v, p) * ∑ q, B p q * g (v, q)) =
        ∑ p, ∑ q, f (v, p) * (B p q * g (v, q)) := by
      simp only [Finset.mul_sum]
    _ = ∑ q, ∑ p, f (v, p) * (B p q * g (v, q)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [hsym p q]
      ring

private lemma pairing_rotate_swap {I : Type*} [Fintype I] (r : I ≃ I)
    (hr : Function.Involutive r) (f g : I → ℝ) :
    pairing g (f ∘ r) = pairing f (g ∘ r) := by
  unfold pairing
  calc
    (∑ x, g x * (f ∘ r) x) = ∑ x, g (r x) * f (r (r x)) :=
      (Equiv.sum_comp r (fun x => g x * f (r x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Function.comp_apply, hr x, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  classical
  intro V P _ _ _ r hr B hsym _hentry hrow α β hα hβ hOuter hInner f hf
  let n : ℝ := Fintype.card P
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let mean (v : V) : ℝ := (∑ p : P, f (v, p)) / n
  let a (x : V × P) : ℝ := mean x.1
  let d (x : V × P) : ℝ := f x - a x
  let b := cloud B d
  have sum_const (t : ℝ) : (∑ _p : P, t) = n * t := by
    simp [n, nsmul_eq_mul]
  have hmean_mul (v : V) : n * mean v = ∑ p : P, f (v, p) :=
    mul_div_cancel₀ _ hn.ne'
  have hmean_zero : (∑ v, mean v) = 0 := by
    have h : n * (∑ v, mean v) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [hmean_mul]
      simpa only [Fintype.sum_prod_type] using hf
    exact (mul_eq_zero.mp h).resolve_left hn.ne'
  have hd_zero (v : V) : (∑ p : P, d (v, p)) = 0 := by
    change (∑ p : P, (f (v, p) - mean v)) = 0
    rw [Finset.sum_sub_distrib, sum_const, hmean_mul, sub_self]
  -- The cloud averages and the cloudwise zero-mean part are orthogonal.
  have hdecomp : energy f = energy a + energy d := by
    unfold energy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    calc
      (∑ p, f (v, p)^2) =
          ∑ p, (a (v, p)^2 + d (v, p)^2 + (2 * mean v) * d (v, p)) := by
        apply Finset.sum_congr rfl
        intro p _
        dsimp [a, d]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hd_zero, mul_zero, add_zero]
  have hcloud (x : V × P) : cloud B f x = a x + b x := by
    unfold cloud
    calc
      (∑ q, B x.2 q * f (x.1, q)) =
          ∑ q, (B x.2 q * a x + B x.2 q * d (x.1, q)) := by
        apply Finset.sum_congr rfl
        intro q _
        dsimp [a, d]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul]
        rfl
  have hb : energy b ≤ β^2 * energy d := by
    unfold energy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    exact hInner (fun p => d (v, p)) (hd_zero v)
  have henergy_a : energy a = n * energy mean := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => sum_const ((mean v)^2)
  have houter : pairing a (a ∘ r) = n * pairing mean (outer r mean) := by
    unfold pairing
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Function.comp_apply, a, ← Finset.mul_sum]
    change mean v * (∑ p : P, mean (r (v, p)).1) =
      n * (mean v * ((∑ p : P, mean (r (v, p)).1) / n))
    rw [mul_left_comm n (mean v), mul_div_cancel₀ _ hn.ne']
  have haa : |pairing a (a ∘ r)| ≤ α * energy a := by
    rw [houter, abs_mul, abs_of_nonneg hn.le, henergy_a]
    calc
      n * |pairing mean (outer r mean)| ≤ n * (α * energy mean) :=
        mul_le_mul_of_nonneg_left (hOuter mean hmean_zero) hn.le
      _ = α * (n * energy mean) := mul_left_comm _ _ _
  have hmix : |pairing a (b ∘ r)| ≤ β * (energy a + energy d) / 2 :=
    abs_pairing_le a (b ∘ r) hβ (energy_nonneg d) (by rwa [energy_comp_equiv])
  have hbb : |pairing b (b ∘ r)| ≤ β^2 * energy d := by
    have h := abs_pairing_le b (b ∘ r) zero_le_one (energy_nonneg b)
      (by rw [energy_comp_equiv, one_pow, one_mul])
    refine le_trans ?_ hb
    linarith only [h]
  have hquad :
      pairing f (walk r B f) = pairing a (a ∘ r) +
        (pairing a (b ∘ r) + pairing a (b ∘ r)) + pairing b (b ∘ r) := by
    change pairing f (cloud B (cloud B f ∘ r)) = _
    rw [pairing_cloud B hsym]
    have hexpand :
        pairing (cloud B f) (cloud B f ∘ r) =
          pairing a (a ∘ r) + pairing a (b ∘ r) + pairing b (a ∘ r) +
            pairing b (b ∘ r) := by
      unfold pairing
      simp only [Function.comp_apply, ← Finset.sum_add_distrib, hcloud]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexpand, pairing_rotate_swap r hr a b, add_assoc (pairing a _) _ _]
  rw [hquad]
  calc
    _ ≤ (|pairing a (a ∘ r)| + (|pairing a (b ∘ r)| + |pairing a (b ∘ r)|)) +
          |pairing b (b ∘ r)| := by
      calc
        _ ≤ |pairing a (a ∘ r) + (pairing a (b ∘ r) + pairing a (b ∘ r))| +
            |pairing b (b ∘ r)| := abs_add_le _ _
        _ ≤ _ := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
    _ ≤ α * energy a + β * (energy a + energy d) + β^2 * energy d := by
      linarith only [haa, hmix, hbb]
    _ ≤ _ := by
      rw [hdecomp]
      nlinarith only [mul_nonneg hα (energy_nonneg d),
        mul_nonneg (sq_nonneg β) (energy_nonneg a)]
