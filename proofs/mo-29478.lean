import OMAStatements.S_mo_29478

/-!
For (n=4), (k=3), the two distinct generators are sine quotients in
the (26)-th cyclotomic field. The embedding taking a primitive root
(zeta) to (zeta^9) makes both generators lie in ((0,1)) and sends
the target at (j=1) to a negative number.
-/

namespace OMA.Mo29478Proof

open OMA.S_mo_29478

open Polynomial

private noncomputable abbrev cyclo : ℚ[X] := Polynomial.cyclotomic 26 ℚ
private abbrev K := AdjoinRoot cyclo

private instance : Fact (Irreducible cyclo) :=
  ⟨Polynomial.cyclotomic.irreducible_rat (by decide)⟩

private noncomputable abbrev root : K := AdjoinRoot.root cyclo

private noncomputable def angle (r : ℕ) : ℝ := Real.pi * r / 13

private noncomputable def sine (r m : ℕ) : ℝ := Real.sin ((m : ℝ) * angle r)

private noncomputable def z (r : ℕ) : ℂ := Complex.exp ((angle r : ℂ) * Complex.I)

private lemma z_root (r : ℕ) (hr : r.Coprime 26) : IsPrimitiveRoot (z r) 26 := by
  convert Complex.isPrimitiveRoot_exp_of_coprime r 26 (by decide) hr using 2
  unfold z angle
  push_cast
  ring_nf

private lemma z_eval (r : ℕ) (hr : r.Coprime 26) :
    cyclo.eval₂ (algebraMap ℚ ℂ) (z r) = 0 := by
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact (z_root r hr).isRoot_cyclotomic (by decide)

private noncomputable def emb (r : ℕ) (hr : r.Coprime 26) : K →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (z r) (z_eval r hr)

private lemma emb_root (r : ℕ) (hr : r.Coprime 26) : emb r hr root = z r :=
  AdjoinRoot.lift_root (z_eval r hr)

private noncomputable def d (m : ℕ) : K :=
  root ^ m - root⁻¹ ^ m

private lemma emb_d (r : ℕ) (hr : r.Coprime 26) (m : ℕ) :
    emb r hr (d m) = (2 * Complex.I) * (sine r m : ℂ) := by
  rw [d, map_sub, map_pow, map_pow, map_inv₀, emb_root, z, ← Complex.exp_neg,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  let t : ℂ := ((m : ℝ) * angle r : ℝ)
  have he : (m : ℂ) * ((angle r : ℂ) * Complex.I) = t * Complex.I := by
    dsimp [t]
    push_cast
    ring
  have hn : (m : ℂ) * -((angle r : ℂ) * Complex.I) = -t * Complex.I := by
    rw [mul_neg, he, neg_mul]
  rw [he, hn]
  have hs := congrArg (· * Complex.I) (Complex.two_sin t)
  rw [mul_assoc (Complex.exp (-t * Complex.I) - Complex.exp (t * Complex.I)),
    Complex.I_mul_I, mul_neg_one, neg_sub] at hs
  rw [← hs, sine, Complex.ofReal_sin]
  change 2 * Complex.sin t * Complex.I = _
  ring

private noncomputable def gen {F : Type*} [Field F] (s : ℕ → F) (i : Idx 4) : F :=
  if i.val = 2 then s 2 * s 3 / (s 4 * s 5) else s 2 / s 5

private lemma gen_scale {F : Type*} [Field F] (s : ℕ → F) (c : F) (hc : c ≠ 0)
    (i : Idx 4) : gen (fun m => c * s m) i = gen s i := by
  unfold gen
  split_ifs
  · rw [show c * s 2 * (c * s 3) = c ^ 2 * (s 2 * s 3) by ring,
      show c * s 4 * (c * s 5) = c ^ 2 * (s 4 * s 5) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hc)]
  · exact mul_div_mul_left _ _ hc

private lemma map_gen {F G : Type*} [Field F] [Field G] (f : F →+* G)
    (s : ℕ → F) (i : Idx 4) : f (gen s i) = gen (f ∘ s) i := by
  unfold gen
  split_ifs <;> simp [map_div₀]

private lemma emb_gen (r : ℕ) (hr : r.Coprime 26) (i : Idx 4) :
    emb r hr (gen d i) = (↑(gen (sine r) i) : ℂ) := by
  rw [map_gen]
  simp_rw [Function.comp_def, emb_d]
  rw [gen_scale _ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  exact (map_gen Complex.ofRealHom (sine r) i).symm

private lemma emb_target (r : ℕ) (hr : r.Coprime 26) :
    emb r hr (d 1 / d 5) = (↑(sine r 1 / sine r 5) : ℂ) := by
  rw [map_div₀, emb_d, emb_d, mul_div_mul_left _ _
    (mul_ne_zero (by norm_num) Complex.I_ne_zero), Complex.ofReal_div]

private def fct {F : Type*} [Field F] (x : Idx 4 → F) (t : Factor 4) : F :=
  let p := x t.2.1 * (t.2.2.map x).prod
  if t.1 then 1 + p else 1 - p

private def prd {F : Type*} [Field F] (x : Idx 4 → F) (L : List (Factor 4)) : F :=
  (L.map (fct x)).prod

private lemma map_prd {F G : Type*} [Field F] [Field G] (f : F →+* G)
    (x : Idx 4 → F) (L : List (Factor 4)) : f (prd x L) = prd (f ∘ x) L := by
  have hf (t : Factor 4) : f (fct x t) = fct (f ∘ x) t := by
    cases h : t.1 <;> simp [fct, h, map_list_prod, List.map_map]
  simp [prd, map_list_prod, List.map_map, Function.comp_def, hf]

private lemma emb_prd (r : ℕ) (hr : r.Coprime 26) (L : List (Factor 4)) :
    emb r hr (prd (gen d) L) = (↑(prd (gen (sine r)) L) : ℂ) := by
  change _ = Complex.ofRealHom (prd (gen (sine r)) L)
  rw [map_prd, map_prd Complex.ofRealHom]
  congr 1
  funext i
  exact emb_gen r hr i

private lemma emb_quotient (r : ℕ) (hr : r.Coprime 26) (P Q : List (Factor 4)) :
    emb r hr (prd (gen d) P / prd (gen d) Q) =
      (↑(prd (gen (sine r)) P / prd (gen (sine r)) Q) : ℂ) := by
  rw [map_div₀, emb_prd, emb_prd, Complex.ofReal_div]

private lemma sine_one_pos (m : ℕ) (hm : 0 < m) (hm' : m < 13) : 0 < sine 1 m := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    unfold angle
    positivity
  · have hmR : (m : ℝ) < 13 := by exact_mod_cast hm'
    unfold angle
    norm_num
    nlinarith [mul_pos (sub_pos.mpr hmR) Real.pi_pos]

private lemma bracket_eq (m : ℕ) : bracket 4 3 m = sine 1 m := by
  unfold bracket sine angle
  push_cast
  ring_nf

private lemma orig_gen (i : Idx 4) : a (bracket 4 3) 4 3 i.val = gen (sine 1) i := by
  have hi := i.property
  have hi' : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  have hpos (m : ℕ) (hm : 0 < m) (hm' : m < 13) :
      bracket 4 3 m ≠ 0 := by rw [bracket_eq]; exact (sine_one_pos m hm hm').ne'
  rcases hi' with h | h | h <;>
    simp [a, sineFact, gen, h, Finset.prod_range_succ] <;>
    simp only [← bracket_eq] <;>
    field_simp [hpos 1 (by decide) (by decide), hpos 2 (by decide) (by decide),
      hpos 3 (by decide) (by decide), hpos 4 (by decide) (by decide),
      hpos 5 (by decide) (by decide)]

private def j : Idx 4 := ⟨1, by decide⟩

private lemma orig_target :
    target (bracket 4 3) 4 3 j.val = sine 1 1 / sine 1 5 := by
  simp only [target, j]
  norm_num
  rw [bracket_eq, bracket_eq, bracket_eq, bracket_eq]
  have h₃ := (sine_one_pos 3 (by decide) (by decide)).ne'
  have h₅ := (sine_one_pos 5 (by decide) (by decide)).ne'
  have he : sine 1 3 * sine 1 5 - sine 1 2 * sine 1 6 = sine 1 1 * sine 1 3 := by
    norm_num only [sine, Nat.cast_one, Nat.cast_ofNat]
    let t := angle 1
    change Real.sin (3 * t) * Real.sin (5 * t) - Real.sin (2 * t) * Real.sin (6 * t) =
      Real.sin (1 * t) * Real.sin (3 * t)
    have h35 := Real.two_mul_sin_mul_sin (3 * t) (5 * t)
    have h26 := Real.two_mul_sin_mul_sin (2 * t) (6 * t)
    have h13 := Real.two_mul_sin_mul_sin (1 * t) (3 * t)
    ring_nf at h35 h26 h13 ⊢
    simp only [Real.cos_neg] at h35 h26 h13
    linarith only [h35, h26, h13]
  field_simp
  linear_combination he

private lemma sine9_values :
    sine 9 1 = sine 1 4 ∧ sine 9 2 = -sine 1 5 ∧ sine 9 3 = sine 1 1 ∧
    sine 9 4 = sine 1 3 ∧ sine 9 5 = -sine 1 6 := by
  let t := Real.pi / 13
  have ht : 13 * t = Real.pi := by dsimp [t]; ring
  have hs (r m : ℕ) : sine r m = Real.sin ((m : ℝ) * r * t) := by
    unfold sine angle t
    congr 1
    ring
  simp only [hs]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 9 * t = Real.pi - 4 * t by linarith, Real.sin_pi_sub]
  · rw [show 18 * t = 5 * t + Real.pi by linarith, Real.sin_add_pi]
  · rw [show 27 * t = t + 2 * Real.pi by linarith, Real.sin_add_two_pi]
  · rw [show 36 * t = (Real.pi - 3 * t) + 2 * Real.pi by linarith,
      Real.sin_add_two_pi, Real.sin_pi_sub]
  · rw [show 45 * t = (6 * t + Real.pi) + 2 * Real.pi by linarith,
      Real.sin_add_two_pi, Real.sin_add_pi]

private lemma sine_one_lt (m n : ℕ) (hmn : m < n) (hn : n ≤ 6) :
    sine 1 m < sine 1 n := by
  have hmnR : (m : ℝ) < n := by exact_mod_cast hmn
  have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hnR : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have hmR' := hmR.trans (le_of_lt hmnR)
  have ht : 0 < angle 1 := by unfold angle; positivity
  have ht' : 6 * angle 1 ≤ Real.pi / 2 := by
    unfold angle
    linarith [Real.pi_pos]
  have hinterval (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 6) :
      x * angle 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(by linarith [mul_nonneg hx ht.le, Real.pi_pos]),
      (mul_le_mul_of_nonneg_right hx' ht.le).trans ht'⟩
  exact Real.strictMonoOn_sin (hinterval m hmR (hmnR.le.trans hnR))
    (hinterval n hmR' hnR) (mul_lt_mul_of_pos_right hmnR ht)

private lemma gen9_bounds (i : Idx 4) : 0 < gen (sine 9) i ∧ gen (sine 9) i < 1 := by
  obtain ⟨_, h₂, h₃, h₄, h₅⟩ := sine9_values
  have hs (m : ℕ) (hm : 0 < m) (hm' : m < 13) := sine_one_pos m hm hm'
  have hp₁ := hs 1 (by decide) (by decide)
  have hp₃ := hs 3 (by decide) (by decide)
  have hp₅ := hs 5 (by decide) (by decide)
  have hp₆ := hs 6 (by decide) (by decide)
  have hl₁₃ := sine_one_lt 1 3 (by decide) (by decide)
  have hl₅₆ := sine_one_lt 5 6 (by decide) (by decide)
  unfold gen
  split_ifs
  · rw [h₂, h₃, h₄, h₅, neg_mul, mul_neg, neg_div_neg_eq]
    exact ⟨div_pos (mul_pos hp₅ hp₁) (mul_pos hp₃ hp₆),
      (div_lt_one (mul_pos hp₃ hp₆)).mpr (by
        calc
          sine 1 5 * sine 1 1 < sine 1 6 * sine 1 3 :=
            mul_lt_mul hl₅₆ hl₁₃.le hp₁ hp₆.le
          _ = sine 1 3 * sine 1 6 := mul_comm _ _)⟩
  · rw [h₂, h₅, neg_div_neg_eq]
    exact ⟨div_pos hp₅ hp₆, (div_lt_one hp₆).mpr hl₅₆⟩

private lemma target9_neg : sine 9 1 / sine 9 5 < 0 := by
  obtain ⟨h₁, _, _, _, h₅⟩ := sine9_values
  rw [h₁, h₅]
  exact div_neg_of_pos_of_neg (sine_one_pos 4 (by decide) (by decide))
    (neg_neg_of_pos (sine_one_pos 6 (by decide) (by decide)))

private lemma prd_pos (x : Idx 4 → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (L : List (Factor 4)) : 0 < prd x L := by
  have hp (I : List (Idx 4)) : 0 < (I.map x).prod ∧ (I.map x).prod ≤ 1 := by
    induction I with
    | nil => simp
    | cons i I ih =>
      simpa only [List.map_cons, List.prod_cons] using
        And.intro (mul_pos (hx i).1 ih.1)
          ((mul_le_of_le_one_right (hx i).1.le ih.2).trans (hx i).2.le)
  unfold prd
  apply List.prod_pos
  intro u hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
  have hpos := mul_pos (hx t.2.1).1 (hp t.2.2).1
  have hlt := (mul_le_of_le_one_right (hx t.2.1).1.le (hp t.2.2).2).trans_lt (hx t.2.1).2
  cases h : t.1 <;> simp only [fct, h, Bool.false_eq_true, if_false, if_true] <;> linarith

end OMA.Mo29478Proof

open OMA.S_mo_29478 OMA.Mo29478Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro h
  obtain ⟨P, Q, _, he⟩ := h 4 3 (by decide) (by decide) j
  change target (bracket 4 3) 4 3 j.val =
    prd (fun i => a (bracket 4 3) 4 3 i.val) P / prd (fun i => a (bracket 4 3) 4 3 i.val) Q at he
  simp_rw [orig_target, orig_gen] at he
  have heK : d 1 / d 5 = prd (gen d) P / prd (gen d) Q := by
    apply (emb 1 (by decide)).injective
    rw [emb_target, emb_quotient]
    exact congrArg Complex.ofReal he
  have he9 : sine 9 1 / sine 9 5 = prd (gen (sine 9)) P / prd (gen (sine 9)) Q := by
    apply Complex.ofReal_injective
    have heC : emb 9 (by decide) (d 1 / d 5) =
        emb 9 (by decide) (prd (gen d) P / prd (gen d) Q) :=
      congrArg (emb 9 (by decide)) heK
    rw [emb_target, emb_quotient] at heC
    exact heC
  have hneg := target9_neg
  rw [he9] at hneg
  exact (not_lt_of_gt (div_pos (prd_pos _ gen9_bounds P) (prd_pos _ gen9_bounds Q))) hneg
