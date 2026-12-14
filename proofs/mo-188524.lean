import OMAStatements.S_mo_188524

open Matrix OMA.S_mo_188524 Polynomial

namespace Counter

def J (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![t, t^2, -(1+t^2+t^4), -t^3;
     t^2, 0, -t^3, -(1+t^4);
     1, 0, -t, -t^2;
     0, 1, -t^2, 0]

def H : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0]

lemma valid (t : ℝ) : complexStructure (J t) ∧ polarizable (J t) := by
  refine ⟨?_, H, ?_, ?_, ?_⟩
  · unfold complexStructure
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, mul_apply, Fin.sum_univ_succ, one_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, H, mul_apply, Fin.sum_univ_succ] <;> ring
  · intro x hx
    have e : dotProduct x ((H.map (fun z => (z : ℝ)) * J t) *ᵥ x) =
        (x 0 - t*x 2 - t^2*x 3)^2 + (x 1 - t^2*x 2)^2 + x 2^2 + x 3^2 := by
      norm_num [mulVec, dotProduct, J, H, mul_apply, Fin.sum_univ_succ]
      ring!
    rw [e]
    by_contra! h
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - t*x 2 - t^2*x 3), sq_nonneg (x 1 - t^2*x 2)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0 - t*x 2 - t^2*x 3), sq_nonneg (x 1 - t^2*x 2)]
    simp [h2, h3] at h
    apply hx
    funext i
    fin_cases i <;> simp [h2, h3] <;> nlinarith

lemma independent {t : ℝ} (ht : Transcendental ℤ t)
    (a b c d u v w : ℤ) (ha : a ≠ 0)
    (h : (a*t + b*t^2 + c)*u + (a*t^2 + d)*v +
      (a * (-(1+t^2+t^4)) + b * (-t^3) + c * (-t) + d * (-t^2))*w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let P : ℤ[X] := C (c*u+d*v-a*w) + C (a*u-c*w)*X +
    C (b*u+a*v-a*w-d*w)*X^2 + C (-b*w)*X^3 + C (-a*w)*X^4
  have hp : P = 0 := by
    apply (transcendental_iff_injective.mp ht)
    simp [P]
    linear_combination h
  have h4 := congrArg (fun p : ℤ[X] => p.coeff 4) hp
  have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) hp
  have h2 := congrArg (fun p : ℤ[X] => p.coeff 2) hp
  simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at h4 h1 h2
  norm_num [ha] at h4 h1 h2
  subst w
  simp [ha] at h1
  subst u
  simp [ha] at h2
  exact ⟨rfl, h2, rfl⟩

lemma impossible {t : ℝ} (ht : Transcendental ℤ t)
    (a b c d p q r : ℤ) (A B : ℝ) (ha : a ≠ 0)
    (e₀ : a*t + b*t^2 + c = A*a + B*p)
    (e₁ : a*t^2 + d = A*b + B*q)
    (e₂ : a * (-(1+t^2+t^4)) + b * (-t^3) + c * (-t) + d * (-t^2) = A*c + B*r) :
    False := by
  have f (u v w : ℤ) (h : a*u+b*v+c*w = 0) (k : p*u+q*v+r*w = 0) :
      u = 0 ∧ v = 0 ∧ w = 0 := by
    apply independent ht a b c d u v w ha
    rw [e₀, e₁, e₂]
    have h' : (a:ℝ)*u+b*v+c*w = 0 := by exact_mod_cast h
    have k' : (p:ℝ)*u+q*v+r*w = 0 := by exact_mod_cast k
    linear_combination A*h' + B*k'
  obtain ⟨_, _, h⟩ := f (b*r-c*q) (c*p-a*r) (a*q-b*p) (by ring) (by ring)
  exact ha (f (-b) a 0 (by ring) (by linear_combination h)).2.1

abbrev I₂ := Fin 2 ⊕ Fin 2
abbrev U := I₂ ⊕ I₂
abbrev V := Fin 4 ⊕ Fin 4

lemma row {t : ℝ} (ht : Transcendental ℤ t)
    (S : Matrix U V ℤ) (K L : Matrix (Fin 2) (Fin 2) ℝ)
    (e : S.map (fun z => (z : ℝ)) * doubled (J t) =
       doubled (fromBlocks K 0 0 L) * S.map (fun z => (z : ℝ)))
    (i : U) : S i (.inl 0) = 0 := by
  by_contra hi
  have h (j : Fin 4) := congrArg (fun M : Matrix U V ℝ => M i (.inl j)) e
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  suffices ∃ (y : V → ℤ) (A B : ℝ), ∀ j : Fin 4,
      (doubled (fromBlocks K 0 0 L) * S.map (fun z => (z : ℝ))) i (.inl j) =
        A * S i (.inl j) + B * y (.inl j) by
    obtain ⟨y, A, B, hy⟩ := this
    rw [hy] at h0 h1 h2
    simp [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_succ, J] at h0 h1 h2
    apply impossible ht _ (S i (.inl 1)) (S i (.inl 2)) (S i (.inl 3))
      (y (.inl 0)) (y (.inl 1)) (y (.inl 2)) A B hi
    · linear_combination h0
    · exact h1
    · linear_combination h2
  rcases i with ((i|i)|(i|i))
  · refine ⟨S (.inl (.inl (1-i))), K i i, K i (1-i), ?_⟩
    intro j
    fin_cases i <;> norm_num [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring!
  · refine ⟨S (.inl (.inr (1-i))), L i i, L i (1-i), ?_⟩
    intro j
    fin_cases i <;> norm_num [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring!
  · refine ⟨S (.inr (.inl (1-i))), -K i i, -K (1-i) i, ?_⟩
    intro j
    fin_cases i <;> norm_num [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring!
  · refine ⟨S (.inr (.inr (1-i))), -L i i, -L (1-i) i, ?_⟩
    intro j
    fin_cases i <;> norm_num [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring!

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188524.main) := by
  intro h
  have ht := transcendental_liouvilleNumber (m := 2) le_rfl
  obtain ⟨hc, hp⟩ := valid (liouvilleNumber 2)
  obtain ⟨K, L, _, _, S, T, _, inv, e, _⟩ := h _ hc hp
  have hz := row ht S K L e
  have bad := congrArg (fun M : Matrix V V ℤ => M (.inl 0) (.inl 0)) inv
  simp [mul_apply, hz] at bad
