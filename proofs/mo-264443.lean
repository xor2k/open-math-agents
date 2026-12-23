import OMAStatements.S_mo_264443

open OMA.S_mo_264443 Polynomial Polynomial.Chebyshev
namespace OMA_Helpers

lemma vanish {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (h : ∀ i ≤ n, p.eval (node n i) = 0) : p = 0 := by
  apply eq_of_degrees_lt_of_eval_finset_eq ((Finset.range (n+1)).image (node n))
  · rw [Finset.card_image_of_injOn (strictAntiOn_node n).injOn, Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  · simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simpa using h i (Finset.mem_range_succ_iff.mp hi)

lemma alternate {n : ℕ} (p : ℝ[X]) (hp : p.natDegree < n)
    (h : ∀ i ≤ n, 0 ≤ (-1 : ℝ)^i * p.eval (node n i)) : p = 0 := by
  have hd : p.degree < (Finset.range (n+1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp.le)
  have he := Lagrange.coeff_eq_sum (strictAntiOn_node n).injOn hd
  rw [Finset.card_range, Nat.add_sub_cancel, coeff_eq_zero_of_natDegree_lt hp] at he
  apply vanish p hp.le
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => ?_)).mp he.symm i
    (Finset.mem_range_succ_iff.mpr hi)
  · exact (div_eq_zero_iff.mp hz).resolve_right (right_ne_zero_of_mul
      (zero_lt_prod_node_sub_node hi).ne')
  · have hj' := Finset.mem_range_succ_iff.mp hj
    rw [← mul_div_mul_left _ _ (show (-1 : ℝ)^j ≠ 0 by simp)]
    exact div_nonneg (h j hj') (zero_lt_prod_node_sub_node hj').le

lemma best (n : ℕ) (hn : 0 < n) :
    ∃ f ∈ lower n, ∀ w, residual n f w = zonal n w := by
  let P := T ℝ n
  have hd : P.natDegree = n := by simp [P]
  have hl : P.eraseLead.natDegree < n := by
    have := P.eraseLead_natDegree_le
    omega
  refine ⟨fun w => -P.eraseLead.eval w.1, Submodule.subset_span
    ⟨-P.eraseLead, 0, 0, by simpa, by simp⟩, ?_⟩
  intro w
  have he := congrArg (Polynomial.eval w.1) P.eraseLead_add_C_mul_X_pow
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hd,
    show P.leadingCoeff = 2^(n-1) by simp [P]] at he
  change 2^(n-1) * w.1^n - -P.eraseLead.eval w.1 = P.eval w.1
  linarith

lemma pair {n : ℕ} {f : Point → ℝ} (hn : 0 < n) (hf : f ∈ lower n)
    (a b : ℝ) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree < n + k ∧ ∀ x t : ℝ, t^2 = 1 - x^2 →
      p.eval x = t^k * f (x,t*a,t*b) + (-t)^k * f (x,-t*a,-t*b) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, i, j, hd, he⟩ := hf
    let d := k+i+j
    have H (x t : ℝ) : t^k * f (x,t*a,t*b) = p.eval x * (a^i*b^j) * t^d := by
      rw [he]
      simp only [d, pow_add, mul_pow]
      ring
    rcases Nat.even_or_odd d with h | h
    · obtain ⟨m, hm⟩ := h
      refine ⟨p * C (2*a^i*b^j) * (1-X^2)^m, ?_, ?_⟩
      · have hb : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
          (natDegree_sub_le _ _).trans (by simp)
        apply lt_of_le_of_lt (natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_mul_le) (natDegree_pow_le.trans
            (Nat.mul_le_mul_left m hb))))
        rw [natDegree_C]
        unfold d at hm
        omega
      · intro x t ht
        rw [H, H, show d = 2*m by omega, pow_mul, pow_mul, neg_sq, ht]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
        ring
    · refine ⟨0, by simp; omega, ?_⟩
      intro x t ht
      rw [H, H, h.neg_pow, eval_zero]
      ring
  | zero =>
    exact ⟨0, by simp; omega, by simp⟩
  | add f g hf hg ih ig =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ig
    refine ⟨p+q, (natDegree_add_le _ _).trans_lt (max_lt hp hq), ?_⟩
    intro x t ht
    rw [eval_add, ep x t ht, eq x t ht, Pi.add_apply, Pi.add_apply]
    ring
  | smul r f hf ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨C r * p, natDegree_mul_le.trans_lt (by simpa), ?_⟩
    intro x t ht
    rw [eval_mul, eval_C, ep x t ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

lemma circle {n : ℕ} (hn : 0 < n) {f : Point → ℝ} (hf : f ∈ lower n)
    (h : ∀ i ≤ n, ∀ y z : ℝ, (node n i,y,z) ∈ sphere →
      0 ≤ (-1 : ℝ)^i * f (node n i,y,z))
    (a b : ℝ) (hab : a^2+b^2 = 1) (x t : ℝ) (ht : t^2 = 1-x^2) :
    f (x,t*a,t*b) = 0 := by
  obtain ⟨p,hp,ep⟩ := pair hn hf a b 0
  obtain ⟨q,hq,eq⟩ := pair hn hf a b 1
  simp only [pow_zero, one_mul, Nat.add_zero] at ep hp
  simp only [pow_one] at eq
  have H (i : ℕ) (hi : i ≤ n) : ∃ r : ℝ, r^2 = 1-(node n i)^2 ∧
      0 ≤ (-1 : ℝ)^i * f (node n i,r*a,r*b) ∧
      0 ≤ (-1 : ℝ)^i * f (node n i,-r*a,-r*b) := by
    obtain ⟨hl,hu⟩ := node_mem_Icc (n := n) (i := i)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r^2 = 1-(node n i)^2 :=
      ⟨_, Real.sq_sqrt (by nlinarith)⟩
    refine ⟨r,hr,h i hi _ _ ?_,h i hi _ _ ?_⟩ <;>
      simp only [sphere, Set.mem_ofPred_eq, mul_pow, neg_sq] <;>
      nlinarith [congrArg (fun u => r^2*u) hab]
  have P : p = 0 := by
    apply alternate p hp
    intro i hi
    obtain ⟨r,hr,h₁,h₂⟩ := H i hi
    rw [ep _ _ hr, mul_add]
    exact add_nonneg h₁ h₂
  have Q : q = 0 := by
    apply vanish q (Nat.le_of_lt_succ hq)
    intro i hi
    obtain ⟨r,hr,h₁,h₂⟩ := H i hi
    have e := ep _ _ hr
    rw [P, eval_zero] at e
    have hz : (-1 : ℝ)^i * f (node n i,r*a,r*b) = 0 := by
      linarith [congrArg (fun u => (-1 : ℝ)^i*u) e]
    have h0 := (mul_eq_zero.mp hz).resolve_left (by simp)
    rw [eq _ _ hr, h0, show f (node n i,-r*a,-r*b) = 0 by linarith]
    ring
  have e := ep x t ht
  have u := eq x t ht
  rw [P, eval_zero] at e
  rw [Q, eval_zero] at u
  by_cases ht0 : t = 0
  · rw [ht0, neg_zero] at e
    rw [ht0]
    linarith
  apply (mul_eq_zero.mp (show t * f (x,t*a,t*b) = 0 by nlinarith [congrArg (t * ·) e])).resolve_left ht0

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_264443.main := by
  intro n hn
  obtain ⟨g,hg,eg⟩ := best n hn
  have bound : ∀ w ∈ sphere, |zonal n w| ≤ 1 := by
    rintro ⟨x,y,z⟩ hw
    change x^2+y^2+z^2 = 1 at hw
    exact abs_eval_T_real_le_one _ (x := x) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have unique (f) (hf : f ∈ lower n) (hb : ∀ w ∈ latitudes n, |residual n f w| ≤ 1) :
      ∀ w ∈ sphere, residual n f w = zonal n w := by
    have H (i : ℕ) (hi : i ≤ n) (y z : ℝ) (hw : (node n i,y,z) ∈ sphere) :
        0 ≤ (-1 : ℝ)^i * (f - g) (node n i,y,z) := by
      let w : Point := (node n i,y,z)
      have e : residual n g w = (-1 : ℝ)^i :=
        (eg w).trans (eval_T_real_node (Finset.mem_Iic.mpr hi))
      have l : (-1 : ℝ)^i * residual n f w ≤ 1 := by
        apply le_of_abs_le
        rw [abs_mul, abs_neg_one_pow, one_mul]
        exact hb w ⟨hw,i,hi,rfl⟩
      change 0 ≤ (-1 : ℝ)^i * (f w - g w)
      rw [show f w - g w = (-1 : ℝ)^i - residual n f w by
            rw [← e]; unfold OMA.S_mo_264443.residual; ring,
          mul_sub, ← pow_add, ← two_mul, pow_mul]
      norm_num
      exact l
    rintro ⟨x,y,z⟩ hw
    change x^2+y^2+z^2 = 1 at hw
    let t := Real.sqrt (y^2+z^2)
    have ht : t^2 = y^2+z^2 := Real.sq_sqrt (by positivity)
    obtain ⟨a,b,hab,hy,hz⟩ : ∃ a b : ℝ, a^2+b^2 = 1 ∧ t*a = y ∧ t*b = z := by
      by_cases h : t = 0
      · rw [h] at ht
        exact ⟨1,0,by norm_num,by rw [h]; nlinarith,by rw [h]; nlinarith⟩
      · refine ⟨y/t,z/t,?_,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h⟩
        rw [div_pow, div_pow, ← add_div, ← ht, div_self (by positivity)]
    have u := circle hn ((lower n).sub_mem hf hg) H a b hab x t (by linarith)
    rw [hy,hz,Pi.sub_apply,sub_eq_zero] at u
    rw [← eg]
    simp [OMA.S_mo_264443.residual,u]
  refine ⟨⟨g,hg,eg⟩,bound,?_,fun f hf => ⟨unique f hf,
    fun h w hw => by rw [h w hw.1]; exact bound w hw.1⟩⟩
  intro f hf
  by_contra! h
  have hw : (1,0,0) ∈ latitudes n :=
    ⟨by norm_num [sphere],0,Nat.zero_le _,node_eq_one.symm⟩
  have u := h _ hw
  rw [unique f hf (fun w e => (h w e).le) _ hw.1] at u
  norm_num [zonal] at u
