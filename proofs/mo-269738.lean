import OMAStatements.S_mo_269738

namespace OMA_Helpers
open OMA.S_mo_269738

lemma next_val {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (cycNext hn k).1 = if k.1 + 1 = n then 0 else k.1 + 1 := by
  have := k.2
  unfold cycNext
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

/-- reversal of the block of indices between `p` and `q` -/
def rev {n : ℕ} (p q : ℕ) (hq : q < n) (k : Fin n) : Fin n :=
  if h : p ≤ k.1 ∧ k.1 ≤ q then ⟨p + q - k.1, by omega⟩ else k

lemma rev_val {n : ℕ} (p q : ℕ) (hq : q < n) (k : Fin n) :
    (rev p q hq k).1 = if p ≤ k.1 ∧ k.1 ≤ q then p + q - k.1 else k.1 := by
  unfold rev
  split_ifs <;> rfl

lemma rev_inv {n : ℕ} (p q : ℕ) (hq : q < n) : Function.Involutive (rev (n := n) p q hq) := by
  intro k
  apply Fin.ext
  rw [rev_val, rev_val]
  split_ifs <;> omega

lemma two_opt {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → ℝ) (hf : ∀ a b, f a b = f b a)
    (i j : Fin n) (hij : i < j) :
    ∑ k, f (rev (i.1+1) j.1 j.2 k) (rev (i.1+1) j.1 j.2 (cycNext hn k)) =
      ∑ k, f k (cycNext hn k) - f i (cycNext hn i) - f j (cycNext hn j)
        + f i j + f (cycNext hn i) (cycNext hn j) := by
  have hij' : i.1 < j.1 := hij
  have hj := j.2
  have hq : j.1 - 1 < n := by omega
  have e1 : ∑ k, f k (cycNext hn k) =
      ∑ k, f (rev (i.1+1) (j.1-1) hq k) (cycNext hn (rev (i.1+1) (j.1-1) hq k)) :=
    (Equiv.sum_comp (rev_inv (i.1+1) (j.1-1) hq).toPerm (fun k => f k (cycNext hn k))).symm
  have key : ∑ k, (f (rev (i.1+1) j.1 j.2 k) (rev (i.1+1) j.1 j.2 (cycNext hn k)) -
      f (rev (i.1+1) (j.1-1) hq k) (cycNext hn (rev (i.1+1) (j.1-1) hq k))) =
      (f i j - f i (cycNext hn i)) + (f (cycNext hn i) (cycNext hn j) - f j (cycNext hn j)) := by
    rw [Finset.sum_eq_add i j hij.ne]
    · have h1 : rev (i.1+1) j.1 j.2 i = i := by
        apply Fin.ext; rw [rev_val]; split_ifs <;> omega
      have h2 : rev (i.1+1) j.1 j.2 (cycNext hn i) = j := by
        apply Fin.ext; rw [rev_val, next_val]; split_ifs <;> omega
      have h3 : rev (i.1+1) (j.1-1) hq i = i := by
        apply Fin.ext; rw [rev_val]; split_ifs <;> omega
      have h4 : rev (i.1+1) j.1 j.2 j = cycNext hn i := by
        apply Fin.ext; rw [rev_val, next_val]; split_ifs <;> omega
      have h5 : rev (i.1+1) j.1 j.2 (cycNext hn j) = cycNext hn j := by
        apply Fin.ext; rw [rev_val, next_val]; split_ifs <;> omega
      have h6 : rev (i.1+1) (j.1-1) hq j = j := by
        apply Fin.ext; rw [rev_val]; split_ifs <;> omega
      rw [h1, h2, h3, h4, h5, h6]
    · rintro k - ⟨hki, hkj⟩
      have hki' : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
      have hk := k.2
      by_cases h : i.1 < k.1 ∧ k.1 < j.1
      · have h1 : rev (i.1+1) j.1 j.2 k = cycNext hn (rev (i.1+1) (j.1-1) hq k) := by
          apply Fin.ext; rw [rev_val, next_val, rev_val]; split_ifs <;> omega
        have h2 : rev (i.1+1) j.1 j.2 (cycNext hn k) = rev (i.1+1) (j.1-1) hq k := by
          apply Fin.ext; rw [rev_val, next_val, rev_val]; split_ifs <;> omega
        rw [h1, h2, hf, sub_self]
      · have h1 : rev (i.1+1) j.1 j.2 k = k := by
          apply Fin.ext; rw [rev_val]; split_ifs <;> omega
        have h2 : rev (i.1+1) j.1 j.2 (cycNext hn k) = cycNext hn k := by
          apply Fin.ext; rw [rev_val, next_val]; split_ifs <;> omega
        have h3 : rev (i.1+1) (j.1-1) hq k = k := by
          apply Fin.ext; rw [rev_val]; split_ifs <;> omega
        rw [h1, h2, h3, sub_self]
    · simp
    · simp
  rw [Finset.sum_sub_distrib] at key
  linarith

lemma cross_lt (a b c d : ℂ) (h : properlyCross a b c d) :
    ‖a - c‖ + ‖b - d‖ < ‖a - b‖ + ‖c - d‖ := by
  obtain ⟨⟨s, t, hs, hs1, ht, ht1, he⟩, him⟩ := h
  push_cast at he
  have e1 : a - c = (s : ℂ) * (a - b) + (t : ℂ) * (d - c) := by linear_combination he
  have e2 : b - d = ((1 - s : ℝ) : ℂ) * (b - a) + ((1 - t : ℝ) : ℂ) * (c - d) := by
    push_cast; linear_combination he
  have n1 : ‖(s : ℂ) * (a - b)‖ = s * ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have n2 : ‖(t : ℂ) * (d - c)‖ = t * ‖c - d‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_sub_rev]
  have n3 : ‖((1 - s : ℝ) : ℂ) * (b - a)‖ = (1 - s) * ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  have n4 : ‖((1 - t : ℝ) : ℂ) * (c - d)‖ = (1 - t) * ‖c - d‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have l2 : ‖b - d‖ ≤ (1 - s) * ‖a - b‖ + (1 - t) * ‖c - d‖ := by
    rw [e2, ← n3, ← n4]; exact norm_add_le _ _
  have l1 : ‖a - c‖ < s * ‖a - b‖ + t * ‖c - d‖ := by
    rw [e1, ← n1, ← n2]
    refine lt_of_le_of_ne (norm_add_le _ _) fun h => him ?_
    obtain ⟨u, x, y, -, -, -, hx, hy⟩ := (sameRay_iff_norm_add.2 h).exists_eq_smul
    have hz : (((s : ℂ) * (a - b)) * starRingEnd ℂ ((t : ℂ) * (d - c))).im = 0 := by
      rw [hx, hy]; simp; ring
    have hz2 : (((s : ℂ) * (a - b)) * starRingEnd ℂ ((t : ℂ) * (d - c))).im =
        -(s * t) * ((b - a) * starRingEnd ℂ (d - c)).im := by
      simp; ring
    rw [hz2] at hz
    exact (mul_eq_zero.1 hz).resolve_left (neg_ne_zero.2 (mul_pos hs ht).ne')
  linarith

lemma no_cross {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ∀ τ : Equiv.Perm (Fin n), tourLength hn z σ ≤ tourLength hn z τ)
    (i j : Fin n) (hij : i < j) :
    ¬ properlyCross (z (σ i)) (z (σ (cycNext hn i))) (z (σ j)) (z (σ (cycNext hn j))) := by
  intro hc
  have h1 := cross_lt _ _ _ _ hc
  have h2 := h ((rev_inv (i.1+1) j.1 j.2).toPerm.trans σ)
  have h3 := two_opt hn (fun a b => ‖z (σ a) - z (σ b)‖) (fun a b => norm_sub_rev _ _) i j hij
  have h4 : tourLength hn z ((rev_inv (i.1+1) j.1 j.2).toPerm.trans σ) =
    ∑ k, ‖z (σ (rev (i.1+1) j.1 j.2 k)) - z (σ (rev (i.1+1) j.1 j.2 (cycNext hn k)))‖ := rfl
  rw [h4] at h2
  unfold tourLength at h2
  linarith

lemma cross_symm (a b c d : ℂ) (h : properlyCross a b c d) : properlyCross c d a b := by
  obtain ⟨⟨s, t, hs, hs1, ht, ht1, he⟩, him⟩ := h
  refine ⟨⟨t, s, ht, ht1, hs, hs1, he.symm⟩, fun h => him ?_⟩
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  linarith

lemma root_dist {n : ℕ} (k l : Fin n) (hlk : l.1 < k.1) :
    ‖OMA.S_mo_269738.rootsOfUnity n k - OMA.S_mo_269738.rootsOfUnity n l‖ =
      2 * |Real.sin (Real.pi * ((k.1 - l.1 : ℕ) : ℝ) / n)| := by
  have e : OMA.S_mo_269738.rootsOfUnity n k - OMA.S_mo_269738.rootsOfUnity n l =
      Complex.exp (((2 * Real.pi * l.1 / n : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (Complex.I * ((2 * Real.pi * ((k.1 - l.1 : ℕ) : ℝ) / n : ℝ) : ℂ)) - 1) := by
    unfold OMA.S_mo_269738.rootsOfUnity
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast [Nat.cast_sub hlk.le]
    congr 2 <;> ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 3
  ring

lemma sin_compl {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    Real.sin (Real.pi * ((n - d : ℕ) : ℝ) / n) = Real.sin (Real.pi * d / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.sin_pi_sub]
  congr 1
  push_cast [Nat.cast_sub hd]
  field_simp
  ring

lemma sin_ge_half {n d : ℕ} (h1 : 1 ≤ d) (h2 : 2 * d ≤ n) :
    Real.sin (Real.pi / n) ≤ Real.sin (Real.pi * d / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp := Real.pi_pos
  have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h2' : 2 * (d : ℝ) ≤ n := by exact_mod_cast h2
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have : 0 < Real.pi / n := by positivity
    linarith
  · rw [div_le_div_iff₀ hn (by norm_num)]
    nlinarith
  · gcongr
    nlinarith

lemma sin_ge {n d : ℕ} (h1 : 1 ≤ d) (h2 : d < n) :
    Real.sin (Real.pi / n) ≤ Real.sin (Real.pi * d / n) := by
  by_cases h : 2 * d ≤ n
  · exact sin_ge_half h1 h
  · rw [← sin_compl (by omega) h2.le]
    exact sin_ge_half (by omega) (by omega)

lemma root_ge {n : ℕ} (k l : Fin n) (h : k ≠ l) :
    2 * Real.sin (Real.pi / n) ≤
      ‖OMA.S_mo_269738.rootsOfUnity n k - OMA.S_mo_269738.rootsOfUnity n l‖ := by
  wlog hlk : l < k generalizing k l
  · rw [norm_sub_rev]
    exact this l k h.symm (lt_of_le_of_ne (not_lt.1 hlk) h)
  have hlk' : l.1 < k.1 := hlk
  have := k.2
  rw [root_dist k l hlk']
  have := (sin_ge (n := n) (d := k.1 - l.1) (by omega) (by omega)).trans (le_abs_self _)
  linarith

lemma root_next {n : ℕ} (hn : 2 ≤ n) (h0 : 0 < n) (k : Fin n) :
    ‖OMA.S_mo_269738.rootsOfUnity n k - OMA.S_mo_269738.rootsOfUnity n (cycNext h0 k)‖ =
      2 * Real.sin (Real.pi / n) := by
  have hv := next_val h0 k
  have hk := k.2
  have hs : 0 ≤ Real.sin (Real.pi / n) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast h0)
  split_ifs at hv with h
  · rw [root_dist _ _ (by omega), hv, show k.1 - 0 = n - 1 by omega,
      sin_compl h0 (by omega), Nat.cast_one, mul_one, abs_of_nonneg hs]
  · rw [norm_sub_rev, root_dist _ _ (by omega), hv, show k.1 + 1 - k.1 = 1 by omega,
      Nat.cast_one, mul_one, abs_of_nonneg hs]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_269738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn z a b σ
    unfold OMA.S_mo_269738.tourLength
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← norm_mul]
    congr 1
    ring
  · intro n hn z σ h i j hij _ _ hc
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact OMA_Helpers.no_cross _ z σ h i j h1 hc
    · exact OMA_Helpers.no_cross _ z σ h j i h1 (OMA_Helpers.cross_symm _ _ _ _ hc)
  · intro n hn
    refine ⟨fun σ => ?_, ?_⟩
    · have : ∑ _i : Fin n, 2 * Real.sin (Real.pi / n) ≤
          OMA.S_mo_269738.tourLength (by omega) (OMA.S_mo_269738.rootsOfUnity n) σ := by
        refine Finset.sum_le_sum fun i _ => OMA_Helpers.root_ge _ _ fun h => ?_
        have h2 := congrArg Fin.val (σ.injective h)
        rw [OMA_Helpers.next_val] at h2
        split_ifs at h2 <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    · unfold OMA.S_mo_269738.tourLength
      simp only [Equiv.refl_apply, OMA_Helpers.root_next hn, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
