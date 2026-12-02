import OMAStatements.S_mo_251794
import Mathlib

/-!
For MathOverflow 251794, take `A = ℂ³` with pointwise multiplication and the norm
`‖x₀‖ + ‖x₁‖ + ‖x₂ - x₀ - x₁‖`. Multiplication by `a = (1, 1, 0)` fixes
`m = e₀ ⊗ (1, 0) + e₁ ⊗ (0, 1)`. Give `B = ℂ²` the pointwise product and twice the
quotient norm induced by `(p, q, r) ↦ (p - r, q - r)` on `ℓ¹₃`.

Writing `m` using `e₀ + e₂`, `e₁ + e₂`, and `e₂` in its first factors gives a projective
cost at most `6`. The bilinear form `β(x, y) = 4 (y₀ x₀ + y₁ x₁)` takes value `8` on
`m` and satisfies `‖β(x, y)‖ ≤ ‖a * x‖ * ‖y‖`, so every representation of `m` has
twisted cost at least `8`.
-/

namespace OMA.MO251794
open OMA.S_mo_251794

def A3 : Type := Fin 3 → ℂ
instance : CommRing A3 := inferInstanceAs (CommRing (Fin 3 → ℂ))
instance : Algebra ℂ A3 := inferInstanceAs (Algebra ℂ (Fin 3 → ℂ))
lemma a3add (x y : A3) (i : Fin 3) : (x + y) i = x i + y i := rfl
lemma a3mul (x y : A3) (i : Fin 3) : (x * y) i = x i * y i := rfl
lemma a3neg (x : A3) (i : Fin 3) : (-x) i = - x i := rfl
lemma a3zero (i : Fin 3) : (0 : A3) i = 0 := rfl
lemma a3smul (c : ℂ) (x : A3) (i : Fin 3) : (c • x) i = c * x i := rfl
noncomputable def nA (x : A3) : ℝ := ‖x 0‖ + ‖x 1‖ + ‖x 2 - x 0 - x 1‖
lemma nA_zero : nA 0 = 0 := by simp [nA, a3zero]
lemma nA_neg (x : A3) : nA (-x) = nA x := by
  unfold nA
  rw [a3neg, a3neg, a3neg, norm_neg, norm_neg]
  congr 1
  rw [← norm_neg]
  congr 1
  ring
lemma nA_add (x y : A3) : nA (x + y) ≤ nA x + nA y := by
  unfold nA
  simp only [a3add]
  have h1 := norm_add_le (x 0) (y 0)
  have h2 := norm_add_le (x 1) (y 1)
  have h3 := norm_add_le (x 2 - x 0 - x 1) (y 2 - y 0 - y 1)
  have e : x 2 + y 2 - (x 0 + y 0) - (x 1 + y 1) = (x 2 - x 0 - x 1) + (y 2 - y 0 - y 1) := by ring
  rw [e]; linarith
lemma nA_eq_zero (x : A3) (h : nA x = 0) : x = 0 := by
  unfold nA at h
  have n0 := norm_nonneg (x 0)
  have n1 := norm_nonneg (x 1)
  have n2 := norm_nonneg (x 2 - x 0 - x 1)
  have h0 : x 0 = 0 := norm_eq_zero.mp (by linarith)
  have h1 : x 1 = 0 := norm_eq_zero.mp (by linarith)
  have h2 : x 2 - x 0 - x 1 = 0 := norm_eq_zero.mp (by linarith)
  rw [h0, h1, sub_zero, sub_zero] at h2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
lemma nA_mul (x y : A3) : nA (x * y) ≤ nA x * nA y := by
  unfold nA
  simp only [a3mul]
  have e : x 2 * y 2 - x 0 * y 0 - x 1 * y 1 =
      (x 2 - x 0 - x 1) * (y 2 - y 0 - y 1) + (x 2 - x 0 - x 1) * y 0 + (x 2 - x 0 - x 1) * y 1
        + x 0 * (y 2 - y 0 - y 1) + x 0 * y 1 + x 1 * (y 2 - y 0 - y 1) + x 1 * y 0 := by ring
  rw [e]
  set r := x 2 - x 0 - x 1
  set r' := y 2 - y 0 - y 1
  have h1 := norm_add_le (r * r' + r * y 0 + r * y 1 + x 0 * r' + x 0 * y 1 + x 1 * r') (x 1 * y 0)
  have h2 := norm_add_le (r * r' + r * y 0 + r * y 1 + x 0 * r' + x 0 * y 1) (x 1 * r')
  have h3 := norm_add_le (r * r' + r * y 0 + r * y 1 + x 0 * r') (x 0 * y 1)
  have h4 := norm_add_le (r * r' + r * y 0 + r * y 1) (x 0 * r')
  have h5 := norm_add_le (r * r' + r * y 0) (r * y 1)
  have h6 := norm_add_le (r * r') (r * y 0)
  simp only [norm_mul] at h1 h2 h3 h4 h5 h6 ⊢
  have e2 : (‖x 0‖ + ‖x 1‖ + ‖r‖) * (‖y 0‖ + ‖y 1‖ + ‖r'‖) = ‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖ +
      (‖r‖ * ‖r'‖ + ‖r‖ * ‖y 0‖ + ‖r‖ * ‖y 1‖ + ‖x 0‖ * ‖r'‖ + ‖x 0‖ * ‖y 1‖ + ‖x 1‖ * ‖r'‖
        + ‖x 1‖ * ‖y 0‖) := by ring
  rw [e2]
  linarith
lemma nA_smul (c : ℂ) (x : A3) : nA (c • x) = ‖c‖ * nA x := by
  unfold nA
  simp only [a3smul]
  have e : c * x 2 - c * x 0 - c * x 1 = c * (x 2 - x 0 - x 1) := by ring
  rw [e, norm_mul, norm_mul, norm_mul]
  ring
noncomputable instance : NormedRing A3 :=
  { (inferInstance : Ring A3) with
    norm := nA
    dist := fun x y => nA (-x + y)
    dist_self := fun x => by
      show nA (-x + x) = 0
      rw [neg_add_cancel]; exact nA_zero
    dist_comm := fun x y => by
      show nA (-x + y) = nA (-y + x)
      rw [← nA_neg]; congr 1; abel
    dist_triangle := fun x y z => by
      show nA (-x + z) ≤ nA (-x + y) + nA (-y + z)
      have h := nA_add (-x + y) (-y + z)
      have e : -x + y + (-y + z) = -x + z := by abel
      rwa [e] at h
    eq_of_dist_eq_zero := fun {x y} h => by
      have h' : nA (-x + y) = 0 := h
      exact neg_add_eq_zero.mp (nA_eq_zero _ h')
    dist_eq := fun x y => rfl
    norm_mul_le := nA_mul }
noncomputable instance : NormedAlgebra ℂ A3 :=
  { (inferInstance : Algebra ℂ A3) with
    norm_smul_le := fun c x => le_of_eq (nA_smul c x) }
instance : FiniteDimensional ℂ A3 := inferInstanceAs (FiniteDimensional ℂ (Fin 3 → ℂ))
instance : CompleteSpace A3 := FiniteDimensional.complete ℂ A3

/-! The algebra `B2 = ℂ²` with pointwise product and twice the quotient norm of `ℓ¹₃`. -/

def B2 : Type := Fin 2 → ℂ
instance : CommRing B2 := inferInstanceAs (CommRing (Fin 2 → ℂ))
instance : Algebra ℂ B2 := inferInstanceAs (Algebra ℂ (Fin 2 → ℂ))
lemma b2add (x y : B2) (i : Fin 2) : (x + y) i = x i + y i := rfl
lemma b2mul (x y : B2) (i : Fin 2) : (x * y) i = x i * y i := rfl
lemma b2neg (x : B2) (i : Fin 2) : (-x) i = - x i := rfl
lemma b2zero (i : Fin 2) : (0 : B2) i = 0 := rfl
lemma b2smul (c : ℂ) (x : B2) (i : Fin 2) : (c • x) i = c * x i := rfl

noncomputable def gB (y : B2) (c : ℂ) : ℝ := ‖y 0 + c‖ + ‖y 1 + c‖ + ‖c‖
noncomputable def NB (y : B2) : ℝ := ⨅ c : ℂ, gB y c

lemma gB_nonneg (y : B2) (c : ℂ) : 0 ≤ gB y c := by unfold gB; positivity
lemma gB_bdd (y : B2) : BddBelow (Set.range (gB y)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact gB_nonneg y c⟩
lemma NB_le (y : B2) (c : ℂ) : NB y ≤ gB y c := ciInf_le (gB_bdd y) c
lemma le_NB (y : B2) (r : ℝ) (h : ∀ c, r ≤ gB y c) : r ≤ NB y := le_ciInf h
lemma NB_nonneg (y : B2) : 0 ≤ NB y := le_NB y 0 (gB_nonneg y)

lemma NB_zero : NB 0 = 0 :=
  le_antisymm ((NB_le 0 0).trans_eq (by simp [gB, b2zero])) (NB_nonneg 0)

lemma NB_add (u v : B2) : NB (u + v) ≤ NB u + NB v := by
  have key : ∀ c c', NB (u + v) ≤ gB u c + gB v c' := by
    intro c c'
    refine (NB_le (u + v) (c + c')).trans ?_
    unfold gB
    simp only [b2add]
    have h1 := norm_add_le (u 0 + c) (v 0 + c')
    have h2 := norm_add_le (u 1 + c) (v 1 + c')
    have h3 := norm_add_le c c'
    have e1 : u 0 + v 0 + (c + c') = (u 0 + c) + (v 0 + c') := by ring
    have e2 : u 1 + v 1 + (c + c') = (u 1 + c) + (v 1 + c') := by ring
    rw [e1, e2]
    linarith
  have h1 : ∀ c', NB (u + v) - gB v c' ≤ NB u :=
    fun c' => le_NB u _ (fun c => by linarith [key c c'])
  have h2 : NB (u + v) - NB u ≤ NB v := le_NB v _ (fun c' => by linarith [h1 c'])
  linarith

lemma NB_neg_le (u : B2) : NB (-u) ≤ NB u := by
  apply le_NB
  intro c
  refine (NB_le (-u) (-c)).trans_eq ?_
  unfold gB
  rw [b2neg, b2neg, ← neg_add, ← neg_add, norm_neg, norm_neg, norm_neg]

lemma NB_neg (u : B2) : NB (-u) = NB u := by
  apply le_antisymm (NB_neg_le u)
  have := NB_neg_le (-u)
  rwa [neg_neg] at this

lemma coord0_le (u : B2) : ‖u 0‖ ≤ NB u := by
  apply le_NB
  intro c
  unfold gB
  have h := norm_sub_le (u 0 + c) c
  rw [add_sub_cancel_right] at h
  have := norm_nonneg (u 1 + c)
  linarith

lemma coord1_le (u : B2) : ‖u 1‖ ≤ NB u := by
  apply le_NB
  intro c
  unfold gB
  have h := norm_sub_le (u 1 + c) c
  rw [add_sub_cancel_right] at h
  have := norm_nonneg (u 0 + c)
  linarith

lemma NB_le_sum (u : B2) : NB u ≤ ‖u 0‖ + ‖u 1‖ :=
  (NB_le u 0).trans_eq (by simp [gB])

lemma NB_eq_zero (u : B2) (h : NB u = 0) : u = 0 := by
  have h0 : u 0 = 0 := norm_eq_zero.mp (le_antisymm (h ▸ coord0_le u) (norm_nonneg _))
  have h1 : u 1 = 0 := norm_eq_zero.mp (le_antisymm (h ▸ coord1_le u) (norm_nonneg _))
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma NB_mul (u v : B2) : NB (u * v) ≤ 2 * NB u * NB v := by
  have h := NB_le_sum (u * v)
  rw [b2mul, b2mul, norm_mul, norm_mul] at h
  have a0 := coord0_le u
  have a1 := coord1_le u
  have b0 := coord0_le v
  have b1 := coord1_le v
  have p0 : ‖u 0‖ * ‖v 0‖ ≤ NB u * NB v :=
    mul_le_mul a0 b0 (norm_nonneg _) (NB_nonneg u)
  have p1 : ‖u 1‖ * ‖v 1‖ ≤ NB u * NB v :=
    mul_le_mul a1 b1 (norm_nonneg _) (NB_nonneg u)
  linarith

lemma NB_smul_le (c : ℂ) (u : B2) : NB (c • u) ≤ ‖c‖ * NB u := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, NB_zero, norm_zero, zero_mul]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have h : NB (c • u) / ‖c‖ ≤ NB u := by
      apply le_NB
      intro z
      rw [div_le_iff₀ hpos]
      refine (NB_le (c • u) (c * z)).trans_eq ?_
      unfold gB
      rw [b2smul, b2smul, ← mul_add, ← mul_add, norm_mul, norm_mul, norm_mul]
      ring
    rw [div_le_iff₀ hpos] at h
    linarith

noncomputable def nB (y : B2) : ℝ := 2 * NB y

noncomputable instance : NormedRing B2 :=
  { (inferInstance : Ring B2) with
    norm := nB
    dist := fun x y => nB (-x + y)
    dist_self := fun x => by
      show nB (-x + x) = 0
      rw [neg_add_cancel]; unfold nB; rw [NB_zero]; norm_num
    dist_comm := fun x y => by
      show nB (-x + y) = nB (-y + x)
      unfold nB
      rw [← NB_neg]; congr 2; abel
    dist_triangle := fun x y z => by
      show nB (-x + z) ≤ nB (-x + y) + nB (-y + z)
      unfold nB
      have h := NB_add (-x + y) (-y + z)
      have e : -x + y + (-y + z) = -x + z := by abel
      rw [e] at h
      linarith
    eq_of_dist_eq_zero := fun {x y} h => by
      have h' : nB (-x + y) = 0 := h
      unfold nB at h'
      exact neg_add_eq_zero.mp (NB_eq_zero _ (by linarith))
    dist_eq := fun x y => rfl
    norm_mul_le := fun x y => by
      show nB (x * y) ≤ nB x * nB y
      unfold nB
      have := NB_mul x y
      nlinarith [NB_nonneg x, NB_nonneg y] }

noncomputable instance : NormedAlgebra ℂ B2 :=
  { (inferInstance : Algebra ℂ B2) with
    norm_smul_le := fun c x => by
      show nB (c • x) ≤ ‖c‖ * nB x
      unfold nB
      have := NB_smul_le c x
      linarith }

noncomputable instance : FiniteDimensional ℂ B2 := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
noncomputable instance : CompleteSpace B2 := FiniteDimensional.complete ℂ B2

lemma normA (x : A3) : ‖x‖ = nA x := rfl
lemma normB (y : B2) : ‖y‖ = 2 * NB y := rfl

/-! The elements. -/

def e1 : A3 := ![1, 0, 0]
def e2 : A3 := ![0, 1, 0]
def u1 : A3 := ![1, 0, 1]
def u2 : A3 := ![0, 1, 1]
def u3 : A3 := ![0, 0, 1]
def aa : A3 := ![1, 1, 0]
def w1 : B2 := ![1, 0]
def w2 : B2 := ![0, 1]
def w3 : B2 := ![-1, -1]

lemma aa_e1 : aa * e1 = e1 := by
  funext i; rw [a3mul]; fin_cases i <;> simp [aa, e1]
lemma aa_e2 : aa * e2 = e2 := by
  funext i; rw [a3mul]; fin_cases i <;> simp [aa, e2]
lemma u1_eq : u1 = e1 + u3 := by
  funext i; rw [a3add]; fin_cases i <;> simp [u1, e1, u3]
lemma u2_eq : u2 = e2 + u3 := by
  funext i; rw [a3add]; fin_cases i <;> simp [u2, e2, u3]
lemma w3_eq : w3 = -w1 + -w2 := by
  funext i; rw [b2add, b2neg, b2neg]; fin_cases i <;> simp [w3, w1, w2]

lemma norm_u1 : ‖u1‖ = 1 := by rw [normA]; simp [nA, u1]
lemma norm_u2 : ‖u2‖ = 1 := by rw [normA]; simp [nA, u2]
lemma norm_u3 : ‖u3‖ = 1 := by rw [normA]; simp [nA, u3]
lemma norm_w1 : ‖w1‖ ≤ 2 := by
  rw [normB]
  have := (NB_le w1 0).trans_eq (show gB w1 0 = 1 by simp [gB, w1])
  linarith
lemma norm_w2 : ‖w2‖ ≤ 2 := by
  rw [normB]
  have := (NB_le w2 0).trans_eq (show gB w2 0 = 1 by simp [gB, w2])
  linarith
lemma norm_w3 : ‖w3‖ ≤ 2 := by
  rw [normB]
  have := (NB_le w3 1).trans_eq (show gB w3 1 = 1 by simp [gB, w3])
  linarith

/-- The sequences of the tensor `m = e1 ⊗ w1 + e2 ⊗ w2`. -/
def xs (n : ℕ) : A3 := if n = 0 then e1 else if n = 1 then e2 else 0
def ys (n : ℕ) : B2 := if n = 0 then w1 else if n = 1 then w2 else 0
/-- The cheaper representation `u1 ⊗ w1 + u2 ⊗ w2 + u3 ⊗ w3` of the same tensor. -/
def cs (n : ℕ) : A3 := if n = 0 then u1 else if n = 1 then u2 else if n = 2 then u3 else 0
def ds (n : ℕ) : B2 := if n = 0 then w1 else if n = 1 then w2 else if n = 2 then w3 else 0

lemma xs_big (n : ℕ) (h : 3 ≤ n) : xs n = 0 := by
  unfold xs; rw [if_neg (by omega), if_neg (by omega)]
lemma cs_big (n : ℕ) (h : 3 ≤ n) : cs n = 0 := by
  unfold cs; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma tsum3 {E : Type} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] (f : ℕ → E)
    (h : ∀ n, 3 ≤ n → f n = 0) : ∑' n, f n = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => h n (by simpa using hn))]
  simp [Finset.sum_range_succ]

lemma summable3 (f : ℕ → ℝ) (h : ∀ n, 3 ≤ n → f n = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.range 3) (fun n hn => h n (by simpa using hn))

lemma ax_eq : (fun n => aa * xs n) = xs := by
  funext n
  unfold xs
  split_ifs
  · exact aa_e1
  · exact aa_e2
  · exact mul_zero aa

lemma rep_xs : IsRep xs ys :=
  summable3 _ (fun n h => by rw [xs_big n h, norm_zero, zero_mul])

lemma rep_cs : IsRep cs ds :=
  summable3 _ (fun n h => by rw [cs_big n h, norm_zero, zero_mul])

lemma same_cs : SameTensor cs ds xs ys := by
  intro β
  rw [tsum3 _ (fun n h => by rw [cs_big n h, map_zero]; rfl),
    tsum3 _ (fun n h => by rw [xs_big n h, map_zero]; rfl)]
  simp only [cs, ds, xs, ys]
  norm_num
  rw [u1_eq, u2_eq, w3_eq]
  simp only [map_add, map_neg, add_apply]
  ring

lemma proj_le : projNorm (fun n => aa * xs n) ys ≤ 6 := by
  rw [ax_eq]
  have hmem : (∑' n, ‖cs n‖ * ‖ds n‖) ∈ {r : ℝ | ∃ (c : ℕ → A3) (d : ℕ → B2), IsRep c d ∧
      SameTensor c d xs ys ∧ r = ∑' n, ‖c n‖ * ‖d n‖} := ⟨cs, ds, rep_cs, same_cs, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ (c : ℕ → A3) (d : ℕ → B2), IsRep c d ∧
      SameTensor c d xs ys ∧ r = ∑' n, ‖c n‖ * ‖d n‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨c, d, -, -, rfl⟩
    exact tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (csInf_le hbdd hmem).trans ?_
  rw [tsum3 _ (fun n h => by rw [cs_big n h, norm_zero, zero_mul])]
  simp only [cs, ds]
  norm_num
  rw [norm_u1, norm_u2, norm_u3]
  have := norm_w1
  have := norm_w2
  have := norm_w3
  linarith

/-- The certificate: the bilinear form `4 (y₀ x₀ + y₁ x₁)`. -/
noncomputable def bet0 : A3 →ₗ[ℂ] B2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun (x : A3) (y : B2) => 4 * (y 0 * x 0 + y 1 * x 1))
    (fun x x' y => by simp only [a3add]; ring)
    (fun c x y => by simp only [a3smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [b2add]; ring)
    (fun c x y => by simp only [b2smul, smul_eq_mul]; ring)

lemma bet0_apply (x : A3) (y : B2) : bet0 x y = 4 * (y 0 * x 0 + y 1 * x 1) := rfl

lemma norm_aa_mul (x : A3) : ‖aa * x‖ = ‖x 0‖ + ‖x 1‖ + ‖x 0 + x 1‖ := by
  rw [normA]
  unfold nA
  simp only [a3mul]
  have h0 : aa 0 = 1 := rfl
  have h1 : aa 1 = 1 := rfl
  have h2 : aa 2 = 0 := rfl
  rw [h0, h1, h2, one_mul, one_mul, zero_mul]
  congr 1
  rw [← norm_neg]
  congr 1
  ring

lemma bet0_bound (x : A3) (y : B2) : ‖bet0 x y‖ ≤ ‖aa * x‖ * ‖y‖ := by
  rw [bet0_apply, norm_aa_mul, normB]
  set H := ‖x 0‖ + ‖x 1‖ + ‖x 0 + x 1‖ with hH
  have hH0 : 0 ≤ H := by positivity
  have t0 : 2 * ‖x 0‖ ≤ H := by
    have h := norm_sub_le (x 0 + x 1) (x 1)
    rw [add_sub_cancel_right] at h
    linarith
  have t1 : 2 * ‖x 1‖ ≤ H := by
    have h := norm_sub_le (x 0 + x 1) (x 0)
    rw [add_sub_cancel_left] at h
    linarith
  have t2 : 2 * ‖x 0 + x 1‖ ≤ H := by
    have h := norm_add_le (x 0) (x 1)
    linarith
  have key : ∀ c : ℂ, ‖2 * (y 0 * x 0 + y 1 * x 1)‖ ≤ H * gB y c := by
    intro c
    have e : 2 * (y 0 * x 0 + y 1 * x 1)
        = (y 0 + c) * (2 * x 0) + (y 1 + c) * (2 * x 1) - c * (2 * (x 0 + x 1)) := by ring
    rw [e]
    have h1 := norm_sub_le ((y 0 + c) * (2 * x 0) + (y 1 + c) * (2 * x 1)) (c * (2 * (x 0 + x 1)))
    have h2 := norm_add_le ((y 0 + c) * (2 * x 0)) ((y 1 + c) * (2 * x 1))
    simp only [norm_mul, Complex.norm_ofNat] at h1 h2
    have m0 : ‖y 0 + c‖ * (2 * ‖x 0‖) ≤ ‖y 0 + c‖ * H :=
      mul_le_mul_of_nonneg_left t0 (norm_nonneg _)
    have m1 : ‖y 1 + c‖ * (2 * ‖x 1‖) ≤ ‖y 1 + c‖ * H :=
      mul_le_mul_of_nonneg_left t1 (norm_nonneg _)
    have m2 : ‖c‖ * (2 * ‖x 0 + x 1‖) ≤ ‖c‖ * H :=
      mul_le_mul_of_nonneg_left t2 (norm_nonneg _)
    unfold gB
    nlinarith
  have key2 : ‖2 * (y 0 * x 0 + y 1 * x 1)‖ ≤ H * NB y := by
    by_cases hz : H = 0
    · have := key 0
      rw [hz, zero_mul] at this
      rw [hz, zero_mul]
      exact this
    · have hpos : 0 < H := lt_of_le_of_ne hH0 (Ne.symm hz)
      have h : ‖2 * (y 0 * x 0 + y 1 * x 1)‖ / H ≤ NB y := by
        apply le_NB
        intro c
        rw [div_le_iff₀ hpos]
        have := key c
        linarith
      rw [div_le_iff₀ hpos] at h
      linarith
  have e4 : (4 : ℂ) * (y 0 * x 0 + y 1 * x 1) = 2 * (2 * (y 0 * x 0 + y 1 * x 1)) := by ring
  rw [e4, norm_mul, Complex.norm_ofNat]
  linarith

/-- The certificate as a bounded bilinear form. -/
noncomputable def bet : A3 →L[ℂ] B2 →L[ℂ] ℂ :=
  bet0.mkContinuous₂ ‖aa‖ (fun x y => by
    refine (bet0_bound x y).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_mul_le aa x) (norm_nonneg y))

lemma bet_apply (x : A3) (y : B2) : bet x y = 4 * (y 0 * x 0 + y 1 * x 1) := rfl

lemma twisted_ge : 8 ≤ twisted aa xs ys := by
  apply le_csInf
  · exact ⟨_, xs, ys, rep_xs, fun β => rfl, rfl⟩
  · rintro r ⟨c, d, hrep, hsame, rfl⟩
    have hsum1 : Summable (fun n => ‖aa * c n‖ * ‖d n‖) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun n => ?_) (hrep.mul_left ‖aa‖)
      have := mul_le_mul_of_nonneg_right (norm_mul_le aa (c n)) (norm_nonneg (d n))
      linarith [mul_assoc ‖aa‖ ‖c n‖ ‖d n‖]
    have hsum2 : Summable (fun n => ‖bet (c n) (d n)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => bet0_bound (c n) (d n)) hsum1
    have h1 : ‖∑' n, bet (c n) (d n)‖ ≤ ∑' n, ‖bet (c n) (d n)‖ := norm_tsum_le_tsum_norm hsum2
    have h2 : ∑' n, ‖bet (c n) (d n)‖ ≤ ∑' n, ‖aa * c n‖ * ‖d n‖ :=
      hsum2.tsum_le_tsum (fun n => bet0_bound (c n) (d n)) hsum1
    have h3 : ∑' n, bet (c n) (d n) = 8 := by
      rw [hsame bet, tsum3 _ (fun n h => by rw [xs_big n h, map_zero]; rfl)]
      have hx0 : xs 0 = e1 := rfl
      have hx1 : xs 1 = e2 := rfl
      have hx2 : xs 2 = 0 := rfl
      have hy0 : ys 0 = w1 := rfl
      have hy1 : ys 1 = w2 := rfl
      have hy2 : ys 2 = 0 := rfl
      have a1 : e1 0 = 1 := rfl
      have a2 : e1 1 = 0 := rfl
      have a3 : e2 0 = 0 := rfl
      have a4 : e2 1 = 1 := rfl
      have b1 : w1 0 = 1 := rfl
      have b2 : w1 1 = 0 := rfl
      have b3 : w2 0 = 0 := rfl
      have b4 : w2 1 = 1 := rfl
      rw [hx0, hx1, hx2, hy0, hy1, hy2, bet_apply, bet_apply, bet_apply, a1, a2, a3, a4, b1, b2,
        b3, b4, a3zero, a3zero, b2zero, b2zero]
      norm_num
    rw [h3] at h1
    have h4 : ‖(8 : ℂ)‖ = 8 := by norm_num
    linarith

end OMA.MO251794

open OMA.S_mo_251794 OMA.MO251794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) := by
  intro h
  have h1 := h A3 B2 aa xs ys rep_xs
  have h2 := proj_le
  have h3 := twisted_ge
  rw [h1] at h2
  linarith
