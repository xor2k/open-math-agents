import OMAStatements.S_mo_269738

open OMA.S_mo_269738

namespace OMA.P_mo_269738

def area (u v : ℂ) : ℝ := u.im * v.re - u.re * v.im

theorem area_cross (u v : ℂ) : (u * starRingEnd ℂ v).im = area u v := by
  simp [Complex.mul_im, area, sub_eq_add_neg, add_comm]

theorem area_smul (r s : ℝ) (u v : ℂ) : area (r • u) (s • v) = r * s * area u v := by
  simp [area, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

theorem strict_triangle (u v : ℂ) (h : area u v ≠ 0) : ‖u + v‖ < ‖u‖ + ‖v‖ := by
  refine lt_of_le_of_ne (norm_add_le u v) fun he => ?_
  have hv : ‖v‖ ≠ 0 := by
    intro hz
    apply h
    simp [norm_eq_zero.mp hz, area]
  have he' := congrArg (fun w : ℂ => area w ((1 : ℝ) • v)) (norm_add_eq_iff_real.mp he)
  rw [area_smul, area_smul, mul_one, mul_one] at he'
  have hz : area v v = 0 := by unfold area; ring
  rw [hz, mul_zero] at he'
  exact (mul_ne_zero hv h) he'

theorem split_length (a b : ℂ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let p := a + s • (b - a)
    ‖a - p‖ + ‖b - p‖ = ‖a - b‖ := by
  dsimp only
  rw [show a - (a + s • (b - a)) = (-s) • (b - a) by simp [Complex.real_smul],
      show b - (a + s • (b - a)) = (1 - s) • (b - a) by
        push_cast [Complex.real_smul]; ring,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr hs'), norm_sub_rev a b]
  ring

theorem shorter {a b c d : ℂ} (h : properlyCross a b c d) :
    ‖a - c‖ + ‖b - d‖ < ‖a - b‖ + ‖c - d‖ := by
  obtain ⟨⟨s, t, hs, hs', ht, ht', hst⟩, harea⟩ := h
  rw [area_cross] at harea
  let p := a + s • (b - a)
  have hp : p = c + t • (d - c) := by
    simp only [p, Complex.real_smul]
    push_cast at hst
    linear_combination hst
  have hc : area (a - p) (p - c) ≠ 0 := by
    rw [show a - p = (-s) • (b - a) by simp [p, Complex.real_smul],
        show p - c = t • (d - c) by rw [hp]; abel, area_smul]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs.ne') ht.ne') harea
  have h₁ := strict_triangle _ _ hc
  rw [sub_add_sub_cancel, norm_sub_rev p c] at h₁
  have h₂ := norm_add_le (b - p) (p - d)
  rw [sub_add_sub_cancel, norm_sub_rev p d] at h₂
  have h₃ := split_length a b s hs.le hs'.le
  have h₄ := split_length c d t ht.le ht'.le
  change ‖a - p‖ + ‖b - p‖ = ‖a - b‖ at h₃
  rw [← hp] at h₄
  linarith

theorem cross_swap {a b c d : ℂ} (h : properlyCross a b c d) : properlyCross c d a b := by
  obtain ⟨⟨s, t, hs, hs', ht, ht', e⟩, h⟩ := h
  refine ⟨⟨t, s, ht, ht', hs, hs', e.symm⟩, ?_⟩
  rw [area_cross] at h ⊢
  convert neg_ne_zero.mpr h using 1
  simp [area]
  ring

def flip {n : ℕ} (l r : ℕ) (hr : r < n) (k : Fin n) : Fin n :=
  if h : l ≤ k.val ∧ k.val ≤ r then ⟨l + r - k.val, by omega⟩ else k

theorem flip_val {n l r : ℕ} (hr : r < n) (k : Fin n) :
    (flip l r hr k).val = if l ≤ k.val ∧ k.val ≤ r then l + r - k.val else k.val := by
  unfold flip
  split <;> simp_all

theorem flip_involutive {n l r : ℕ} (hr : r < n) : Function.Involutive (flip l r hr) := by
  intro k
  apply Fin.ext
  rw [flip_val, flip_val]
  by_cases h : l ≤ k.val ∧ k.val ≤ r
  · have h' : l ≤ l + r - k.val ∧ l + r - k.val ≤ r := by omega
    rw [if_pos h, if_pos h']
    omega
  · simp only [h, if_false]

def reversal {n : ℕ} (l r : ℕ) (hr : r < n) : Equiv.Perm (Fin n) where
  toFun := flip l r hr
  invFun := flip l r hr
  left_inv := flip_involutive hr
  right_inv := flip_involutive hr

theorem next_val {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (cycNext hn k).val = if k.val + 1 < n then k.val + 1 else 0 := by
  change (k.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show k.val + 1 = n by omega, Nat.mod_self]

set_option maxHeartbeats 1500000 in
theorem uncross {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : i.val < j.val) (hi : cycNext hn i ≠ j) (hj : cycNext hn j ≠ i)
    (hc : properlyCross (z (σ i)) (z (σ (cycNext hn i))) (z (σ j)) (z (σ (cycNext hn j)))) :
    ∃ τ : Equiv.Perm (Fin n), tourLength hn z τ < tourLength hn z σ := by
  classical
  let v := reversal (i.val + 1) j.val j.isLt
  let e := reversal (i.val + 1) (j.val - 1) (by omega : j.val - 1 < n)
  let w := z ∘ σ
  let f : Fin n → ℝ := fun k => ‖w k - w (cycNext hn k)‖
  let g : Fin n → ℝ := fun k => ‖w (v k) - w (v (cycNext hn k))‖
  let A := ‖w i - w j‖ - f i
  let B := ‖w (cycNext hn i) - w (cycNext hn j)‖ - f j
  have hs := shorter hc
  have hnij : i.val + 1 < j.val := by
    by_contra! h
    apply hi
    apply Fin.ext
    rw [next_val, if_pos (by omega)]
    omega
  have vv (k : Fin n) : (v k).val =
      if i.val + 1 ≤ k.val ∧ k.val ≤ j.val then i.val + 1 + j.val - k.val else k.val :=
    flip_val j.isLt k
  have ev (k : Fin n) : (e k).val =
      if i.val + 1 ≤ k.val ∧ k.val ≤ j.val - 1 then i.val + 1 + (j.val - 1) - k.val else k.val :=
    flip_val (by omega) k
  have hiN : i.val + 1 < n := by omega
  have hfixi : v i = i := by
    apply Fin.ext
    rw [vv, if_neg (by omega)]
  have hvj : v j = cycNext hn i := by
    apply Fin.ext
    rw [vv, next_val, if_pos hiN, if_pos (by omega)]
    omega
  have hvi : v (cycNext hn i) = j := by
    apply Fin.ext
    rw [vv, next_val, if_pos hiN, if_pos (by omega)]
    omega
  have hvnextj : v (cycNext hn j) = cycNext hn j := by
    apply Fin.ext
    rw [vv, next_val]
    by_cases hjn : j.val + 1 < n <;> simp only [hjn, if_true, if_false] <;>
      split <;> omega
  have he (k : Fin n) (hk : ¬ (i.val < k.val ∧ k.val < j.val)) : e k = k := by
    apply Fin.ext
    rw [ev, if_neg (by omega)]
  have hpoint (k : Fin n) : g k = f (e k) + (if k = i then A else 0) + (if k = j then B else 0) := by
    by_cases hki : k = i
    · subst k
      have hij' : i ≠ j := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      simp [g, A, hfixi, hvi, he i (by omega), hij']
    by_cases hkj : k = j
    · subst k
      simp [g, B, hvj, hvnextj, he j (by omega), hki]
    simp only [if_neg hki, if_neg hkj, add_zero, g, f]
    have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    by_cases hk : i.val < k.val ∧ k.val < j.val
    · have hek : i.val + 1 ≤ k.val ∧ k.val ≤ j.val - 1 := by omega
      have hvk : i.val + 1 ≤ k.val ∧ k.val ≤ j.val := by omega
      have hkn : k.val + 1 < n := by omega
      have hvkn : i.val + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ j.val := by omega
      have hen : i.val + 1 + (j.val - 1) - k.val + 1 < n := by omega
      have hl : v k = cycNext hn (e k) := by
        apply Fin.ext
        rw [vv, next_val, ev, if_pos hvk, if_pos hek, if_pos hen]
        omega
      have hr : v (cycNext hn k) = e k := by
        apply Fin.ext
        rw [vv, ev, next_val, if_pos hkn, if_pos hek, if_pos hvkn]
        omega
      rw [hl, hr, norm_sub_rev]
    · have hl : v k = k := by
        apply Fin.ext
        rw [vv, if_neg (by omega)]
      have hr : v (cycNext hn k) = cycNext hn k := by
        apply Fin.ext
        rw [vv, next_val]
        by_cases hkn : k.val + 1 < n <;> simp only [hkn, if_true, if_false] <;>
          split <;> omega
      rw [hl, hr, he k hk]
  refine ⟨v.trans σ, ?_⟩
  change ∑ k, g k < ∑ k, f k
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e f]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change ‖w i - w j‖ + ‖w (cycNext hn i) - w (cycNext hn j)‖ < f i + f j at hs
  dsimp only [A, B]
  linarith

noncomputable def circlePoint (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x / n : ℝ) : ℂ))

theorem root_eq (n : ℕ) (k : Fin n) : OMA.S_mo_269738.rootsOfUnity n k = circlePoint n k.val := by
  unfold OMA.S_mo_269738.rootsOfUnity circlePoint
  push_cast
  congr 1
  ring

theorem chord {n : ℕ} (hn : 0 < n) {x y : ℝ} (hxy : x ≤ y) (hd : y - x ≤ n) :
    ‖circlePoint n x - circlePoint n y‖ = 2 * Real.sin (Real.pi * (y - x) / n) := by
  let θ := 2 * Real.pi * (y - x) / (n : ℝ)
  rw [norm_sub_rev]
  unfold circlePoint
  rw [show Complex.I * (↑(2 * Real.pi * y / (n : ℝ)) : ℂ) =
      Complex.I * (↑(2 * Real.pi * x / (n : ℝ)) : ℂ) + Complex.I * (θ : ℂ) by
        dsimp [θ]; push_cast; ring,
      Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one,
      show θ / 2 = Real.pi * (y - x) / n by dsimp [θ]; ring, Real.norm_eq_abs]
  have hπ := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_iff₀ hn').2 (by gcongr))))

theorem min_chord {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a.val < b.val) :
    2 * Real.sin (Real.pi / n) ≤ ‖OMA.S_mo_269738.rootsOfUnity n a - OMA.S_mo_269738.rootsOfUnity n b‖ := by
  have h₁ : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
    have : a.val + 1 ≤ b.val := by omega
    have h : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast this
    linarith
  have h₂ : (b.val : ℝ) - (a.val : ℝ) ≤ n - 1 := by
    have : b.val + 1 ≤ n := b.isLt
    have h : (b.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith [Nat.cast_nonneg (α := ℝ) a.val]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [root_eq, root_eq, chord (by omega) (by linarith) (by linarith)]
  have hl : Real.pi / n ≤ Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / n := by
    exact div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le) hn'.le
  have hu : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / n ≤ Real.pi - Real.pi / n := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn', ← mul_add_one]
    gcongr
    linarith
  have hp : 0 ≤ Real.pi / (n : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases h : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / n ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hl
  · rw [← Real.sin_pi_sub (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / n)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

theorem next_chord {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    ‖OMA.S_mo_269738.rootsOfUnity n k - OMA.S_mo_269738.rootsOfUnity n (cycNext (by omega) k)‖ =
      2 * Real.sin (Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hend : circlePoint n 0 = circlePoint n n := by
    unfold circlePoint
    rw [mul_zero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_div_cancel_right₀ _ hn'.ne']
    push_cast
    rw [mul_comm Complex.I, Complex.exp_two_pi_mul_I]
  rw [root_eq, root_eq, next_val]
  have h : ‖circlePoint n k.val - circlePoint n (k.val + 1 : ℝ)‖ =
      2 * Real.sin (Real.pi / n) := by
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [chord (by omega) (by linarith) (by linarith), add_sub_cancel_left, mul_one]
  split
  · simpa using h
  · have hk : k.val + 1 = n := by omega
    rw [Nat.cast_zero, hend]
    conv_lhs => rw [show (n : ℝ) = (k.val : ℝ) + 1 by exact_mod_cast hk.symm]
    exact h

end OMA.P_mo_269738

open OMA.P_mo_269738

theorem OMA.solution : type_of% @OMA.S_mo_269738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn z a b σ
    unfold tourLength
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show a * z (σ k) + b - (a * z (σ (cycNext hn k)) + b) =
        a * (z (σ k) - z (σ (cycNext hn k))) by ring, norm_mul]
  · intro n hn z σ hopt i j hij hi hj hc
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · obtain ⟨τ, ht⟩ := uncross (by omega) z σ i j h hi hj hc
      exact (hopt τ).not_gt ht
    · obtain ⟨τ, ht⟩ := uncross (by omega) z σ j i h hj hi (cross_swap hc)
      exact (hopt τ).not_gt ht
  · intro n hn
    have hconst : (∑ _ : Fin n, 2 * Real.sin (Real.pi / n)) =
        2 * (n : ℝ) * Real.sin (Real.pi / n) := by
      simp
      ring
    constructor
    · intro σ
      rw [← hconst, tourLength]
      apply Finset.sum_le_sum
      intro k _
      have hne : k ≠ cycNext (by omega : 0 < n) k := by
        intro h
        have hv := congrArg Fin.val h
        rw [next_val] at hv
        split at hv <;> omega
      have hne' : (σ k).val ≠ (σ (cycNext (by omega) k)).val :=
        fun h => hne (σ.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne' with h | h
      · exact min_chord hn h
      · rw [norm_sub_rev]
        exact min_chord hn h
    · rw [← hconst, tourLength]
      exact Finset.sum_congr rfl fun k _ => next_chord hn k
