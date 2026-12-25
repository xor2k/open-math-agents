import OMAStatements.S_arxiv_2205_11430

namespace OMA.P_arxiv_2205_11430

open OMA.S_arxiv_2205_11430 LaurentPolynomial

/-- The indicator of m = k. -/
def e (m k : ℤ) : ℤ := if m = k then 1 else 0

lemma cT (m k : ℤ) : (T m : LaurentPolynomial ℤ).coeff k = e m k := T_apply k m

lemma cadd (f g : LaurentPolynomial ℤ) (k : ℤ) : (f + g).coeff k = f.coeff k + g.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma csub (f g : LaurentPolynomial ℤ) (k : ℤ) : (f - g).coeff k = f.coeff k - g.coeff k := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

lemma one_sub_ne : (1 - T 2 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 2) h
  rw [← T_zero] at this
  simp only [csub, cT, e] at this
  norm_num at this

lemma one_add_ne : (1 + T 1 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) h
  rw [← T_zero] at this
  simp only [cadd, cT, e] at this
  norm_num at this

/-- The exponent (p-1)(q-1)/2 is positive for nontrivial torus knots. -/
lemma expo {p q : ℕ} (hp : 2 ≤ p) (hq : p < q) : (1 : ℤ) ≤ (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) := by
  have h : 1 * 2 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  have : 1 ≤ (p - 1) * (q - 1) / 2 := by omega
  exact_mod_cast this

section
variable {V : LaurentPolynomial ℤ}

lemma torus_coeff {p q : ℕ} (h : IsTorusJones p q V) (k : ℤ) : ((1 - T 2) * V).coeff k =
    e (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) k - e ((((p - 1) * (q - 1) / 2 : ℕ) : ℤ) + p + 1) k
      - e ((((p - 1) * (q - 1) / 2 : ℕ) : ℤ) + q + 1) k + e ((((p - 1) * (q - 1) / 2 : ℕ) : ℤ) + p + q) k := by
  unfold IsTorusJones at h
  rw [h]
  generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
  simp only [← cT, ← cadd, ← csub]
  congr 2
  simp only [T_add]
  ring

lemma mirror_eq (m : ℤ) (h : LaurentPolynomial ℤ) (c : LaurentPolynomial ℤ) (hc : c * invert V = h) : T m * (invert c * V) = T m * invert h := by
  rw [← hc, map_mul]
  congr 2
  exact (involutive_invert (R := ℤ) V).symm

lemma torus_mirror_coeff {p q : ℕ} (h : IsTorusJones p q (invert V)) (k : ℤ) : ((1 - T 2) * V).coeff k =
    e (1 - (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) - p) k + e (1 - (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) - q) k
      - e (2 - (((p - 1) * (q - 1) / 2 : ℕ) : ℤ)) k - e (2 - (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) - p - q) k := by
  unfold IsTorusJones at h
  have h2 := mirror_eq 2 _ _ h
  revert h2
  generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
  intro h2
  simp only [← cT, ← cadd, ← csub]
  congr 2
  simp only [map_mul, map_add, map_sub, map_one, invert_T] at h2
  have e1 : (T 2 : LaurentPolynomial ℤ) * T (-2) = 1 := by rw [← T_add]; norm_num
  have e2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by rw [← T_add]; norm_num
  have e3 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h3 : (1 - T 2) * V = - (T 2 * ((1 - T (-2)) * V)) := by linear_combination (-V) * e1
  rw [h3, h2]
  simp only [T_sub, T_add, neg_add, e2]
  linear_combination (-(T (-a)) * T 1 * (T (-(p : ℤ)) + T (-(q : ℤ)))) * (- e3)

lemma twist_odd {n : ℕ} (hn : Odd n) (h : IsTwistJones n V) :
    (1 + T 1) * V = T 0 + T (-2) + T (-(n : ℤ)) - T (-(n : ℤ) - 3) := by
  unfold IsTwistJones at h
  rw [h, if_pos hn, T_zero]

lemma twist_even {n : ℕ} (hn : ¬ Odd n) (h : IsTwistJones n V) :
    (1 + T 1) * V = T 3 + T 1 - T (3 - (n : ℤ)) + T (-(n : ℤ)) := by
  unfold IsTwistJones at h
  rw [h, if_neg hn]

lemma swap_one (h : LaurentPolynomial ℤ) (hc : T 1 * (invert (1 + T 1) * V) = h) : (1 + T 1) * V = h := by
  rw [← hc]
  simp only [map_add, map_one, invert_T]
  have e1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; norm_num
  linear_combination (-V) * e1

lemma mirror_odd {n : ℕ} (hn : Odd n) (h : IsTwistJones n (invert V)) :
    (1 + T 1) * V = T 1 + T 3 + T ((n : ℤ) + 1) - T ((n : ℤ) + 4) := by
  refine swap_one _ ?_
  rw [mirror_eq 1 _ _ (twist_odd hn h)]
  simp only [map_add, map_sub, invert_T, mul_add, mul_sub, ← T_add]
  have e1 : 1 + - -(n : ℤ) = (n : ℤ) + 1 := by ring
  have e2 : 1 + -(-(n : ℤ) - 3) = (n : ℤ) + 4 := by ring
  rw [e1, e2]
  norm_num

lemma mirror_even {n : ℕ} (hn : ¬ Odd n) (h : IsTwistJones n (invert V)) :
    (1 + T 1) * V = T (-2) + T 0 - T ((n : ℤ) - 2) + T ((n : ℤ) + 1) := by
  refine swap_one _ ?_
  rw [mirror_eq 1 _ _ (twist_even hn h)]
  simp only [map_add, map_sub, invert_T, mul_add, mul_sub, ← T_add]
  have e1 : 1 + -(3 - (n : ℤ)) = (n : ℤ) - 2 := by ring
  have e2 : 1 + - -(n : ℤ) = (n : ℤ) + 1 := by ring
  rw [e1, e2]
  norm_num

/-- Passage from the denominator 1 + t to the denominator 1 - t^2. -/
lemma pass (s₁ s₂ : LaurentPolynomial ℤ) (h : (1 + T 1) * V = s₁) (h2 : s₂ = T 1 * s₁) (k : ℤ) :
    ((1 - T 2) * V).coeff k = s₁.coeff k - s₂.coeff k := by
  rw [← csub, h2, ← h]
  congr 2
  have e2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by rw [← T_add]; norm_num
  rw [e2]
  ring

lemma pass_coeff (s : LaurentPolynomial ℤ) (h : (1 + T 1) * V = s) (k : ℤ) :
    ((1 - T 2) * V).coeff k = s.coeff k - (T 1 * s).coeff k :=
  pass s _ h rfl k

end

lemma dvd_even (m : ℕ) (hm : Even m) : (1 + T 1 : LaurentPolynomial ℤ) ∣ T (m : ℤ) - 1 := by
  obtain ⟨r, rfl⟩ := hm
  have h1 : (T ((r + r : ℕ) : ℤ) : LaurentPolynomial ℤ) = (T 1 ^ 2) ^ r := by
    rw [← pow_mul, T_pow]
    congr 1
    push_cast
    ring
  rw [h1]
  refine Dvd.dvd.trans ⟨T 1 - 1, by ring⟩ (sub_one_dvd_pow_sub_one (T 1 ^ 2 : LaurentPolynomial ℤ) r)

lemma dvd_odd (m : ℕ) (hm : Odd m) : (1 + T 1 : LaurentPolynomial ℤ) ∣ T (m : ℤ) + 1 := by
  have h1 : (T (m : ℤ) : LaurentPolynomial ℤ) = T 1 ^ m := by
    rw [T_pow, mul_one]
  rw [h1, add_comm 1]
  simpa using hm.add_dvd_pow_add_pow (T 1 : LaurentPolynomial ℤ) 1

lemma dvd_two (m : ℕ) (hm : Even m) : (1 - T 2 : LaurentPolynomial ℤ) ∣ 1 - T (m : ℤ) := by
  obtain ⟨r, rfl⟩ := hm
  have h1 : (T ((r + r : ℕ) : ℤ) : LaurentPolynomial ℤ) = (T 2) ^ r := by
    rw [T_pow]
    congr 1
    push_cast
    ring
  rw [h1]
  exact one_sub_dvd_one_sub_pow _ _

lemma torus_exists (p q : ℕ) (h : Nat.Coprime p q) : ∃! V, IsTorusJones p q V := by
  unfold IsTorusJones
  generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
  have hd : (1 - T 2 : LaurentPolynomial ℤ) ∣ (1 - T ((p + 1 : ℕ) : ℤ)) * (1 - T ((q + 1 : ℕ) : ℤ)) := by
    rcases Nat.even_or_odd p with hp | hp
    · rcases Nat.even_or_odd q with hq | hq
      · exact absurd (Nat.dvd_gcd hp.two_dvd hq.two_dvd) (by rw [h]; norm_num)
      · exact Dvd.dvd.mul_left (dvd_two _ hq.add_one) _
    · exact Dvd.dvd.mul_right (dvd_two _ hp.add_one) _
  obtain ⟨W, hW⟩ := hd
  have key : (1 - T 2 : LaurentPolynomial ℤ) * (T a * (W + T ((p : ℤ) + q)))
      = T a * (1 - T ((p : ℤ) + 1) - T ((q : ℤ) + 1) + T ((p : ℤ) + q)) := by
    have e2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by rw [← T_add]; norm_num
    push_cast at hW
    simp only [T_add, e2] at hW ⊢
    linear_combination (-(T a)) * hW
  exact ⟨_, key, fun V hV => mul_left_cancel₀ one_sub_ne (hV.trans key.symm)⟩

lemma twist_exists (n : ℕ) : ∃! V, IsTwistJones n V := by
  have hd : (1 + T 1 : LaurentPolynomial ℤ) ∣
      if Odd n then 1 + T (-2) + T (-(n : ℤ)) - T (-(n : ℤ) - 3) else T 3 + T 1 - T (3 - (n : ℤ)) + T (-(n : ℤ)) := by
    have e0 : (T (n : ℤ) : LaurentPolynomial ℤ) * T (-(n : ℤ)) = 1 := by rw [← T_add]; simp
    split_ifs with hn
    · have h1 := (dvd_odd n hn).mul_left (T (-(n : ℤ)))
      have h2 := (dvd_even (n + 1) hn.add_one).mul_left (T (-(n : ℤ) - 3))
      refine (dvd_add h1 h2).trans (dvd_of_eq ?_)
      have e1 : (T (-(n : ℤ) - 3) : LaurentPolynomial ℤ) * T ((n + 1 : ℕ) : ℤ) = T (-2) := by
        rw [← T_add]; congr 1; push_cast; ring
      linear_combination e0 + e1
    · have hn' := Nat.not_odd_iff_even.1 hn
      have h1 := (dvd_even n hn').mul_left (T (3 - (n : ℤ)))
      have h2 := (dvd_odd (n + 1) hn'.add_one).mul_left (T (-(n : ℤ)))
      refine (dvd_add h1 h2).trans (dvd_of_eq ?_)
      have e1 : (T (-(n : ℤ)) : LaurentPolynomial ℤ) * T ((n + 1 : ℕ) : ℤ) = T 1 := by
        rw [← T_add]; congr 1; push_cast; ring
      have e2 : (T (3 - (n : ℤ)) : LaurentPolynomial ℤ) * T (n : ℤ) = T 3 := by
        rw [← T_add]; congr 1; ring
      linear_combination e1 + e2
  obtain ⟨W, hW⟩ := hd
  exact ⟨W, hW.symm, fun V hV => mul_left_cancel₀ one_add_ne (Eq.trans hV hW)⟩

end OMA.P_arxiv_2205_11430

open OMA.S_arxiv_2205_11430 OMA.P_arxiv_2205_11430 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11430.main := by
  refine ⟨torus_exists, twist_exists, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q p' q' hp hq hp' hq' V h h'
    have E := fun k => (torus_coeff h k).symm.trans (torus_coeff h' k)
    have ha := expo hp hq
    have ha' := expo hp' hq'
    revert E ha ha'
    generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
    generalize (((p' - 1) * (q' - 1) / 2 : ℕ) : ℤ) = a'
    intro E ha ha'
    unfold e at E
    have h1 : a = a' := by
      have c1 := E a
      have c2 := E a'
      rcases lt_trichotomy a a' with h | h | h
      · clear c2
        omega
      · exact h
      · clear c1
        omega
    subst h1
    have h5 : p = p' := by
      have c1 := E (a + p + 1)
      have c2 := E (a + p' + 1)
      rcases lt_trichotomy p p' with h | h | h
      · clear c2
        omega
      · exact h
      · clear c1
        omega
    subst h5
    refine ⟨rfl, ?_⟩
    have c1 := E (a + q + 1)
    omega
  · intro p q p' q' hp hq hp' hq' V h h'
    have E := (torus_coeff h (((((p - 1) * (q - 1) / 2 : ℕ) : ℤ)) + p + q)).symm.trans (torus_mirror_coeff h' _)
    have ha := expo hp hq
    have ha' := expo hp' hq'
    revert E ha ha'
    generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
    generalize (((p' - 1) * (q' - 1) / 2 : ℕ) : ℤ) = a'
    intro E ha ha'
    unfold e at E
    omega
  · intro n n' hn hn' V h h'
    by_cases o : Odd n <;> by_cases o' : Odd n'
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-(n : ℤ) - 3)) ((twist_odd o h).symm.trans (twist_odd o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 3) ((twist_odd o h).symm.trans (twist_even o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 3) ((twist_even o h).symm.trans (twist_odd o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-(n : ℤ))) ((twist_even o h).symm.trans (twist_even o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
  · intro n n' hn hn' V h h'
    by_cases o : Odd n <;> by_cases o' : Odd n'
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-(n : ℤ) - 3)) ((twist_odd o h).symm.trans (mirror_odd o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have o2 : n' ≠ 1 := by rintro rfl; exact o' odd_one
      have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff ((n' : ℤ) + 1)) ((twist_odd o h).symm.trans (mirror_even o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-(n : ℤ))) ((twist_even o h).symm.trans (mirror_odd o' h'))
      simp only [cadd, csub, cT] at E
      unfold e at E
      omega
    · have o1 : n ≠ 1 := by rintro rfl; exact o odd_one
      have o2 : n' ≠ 1 := by rintro rfl; exact o' odd_one
      have E := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-(n : ℤ))) ((twist_even o h).symm.trans (mirror_even o' h'))
      have E' := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 3) ((twist_even o h).symm.trans (mirror_even o' h'))
      simp only [cadd, csub, cT] at E E'
      unfold e at E E'
      constructor
      · omega
      · omega
  · intro p q n hp hq hn V h h'
    have ha := expo hp hq
    by_cases o : Odd n
    · have E := (torus_coeff h (-(n : ℤ) - 3)).symm.trans (pass_coeff _ (twist_odd o h') _)
      revert E ha
      generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
      intro ha E
      simp only [mul_add, mul_sub, ← T_add, cadd, csub, cT] at E
      unfold e at E
      omega
    · have E := (torus_coeff h (-(n : ℤ))).symm.trans (pass_coeff _ (twist_even o h') _)
      revert E ha
      generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
      intro ha E
      simp only [mul_add, mul_sub, ← T_add, cadd, csub, cT] at E
      unfold e at E
      omega
  · intro p q n hp hq hn V h h'
    have ha := expo hp hq
    by_cases o : Odd n
    · have E := fun k => (torus_coeff h k).symm.trans (pass_coeff _ (mirror_odd o h') k)
      revert E ha
      generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
      intro ha E
      simp only [mul_add, mul_sub, ← T_add, cadd, csub, cT] at E
      unfold e at E
      obtain ⟨m, hm⟩ := o
      have h1 : a = 1 := by
        have := E 1
        omega
      subst h1
      have h2 : n = 1 := by
        by_contra hne
        have := E 2
        omega
      subst h2
      have h3 := E 4
      have h4 := E 5
      have h5 : p = 2 := by
        omega
      subst h5
      refine ⟨rfl, ?_, rfl⟩
      omega
    · have o1 : n ≠ 1 := by rintro rfl; exact o odd_one
      have E := (torus_coeff h (-2)).symm.trans (pass_coeff _ (mirror_even o h') _)
      revert E ha
      generalize (((p - 1) * (q - 1) / 2 : ℕ) : ℤ) = a
      intro ha E
      simp only [mul_add, mul_sub, ← T_add, cadd, csub, cT] at E
      unfold e at E
      omega
