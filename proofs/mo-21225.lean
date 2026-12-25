import OMAStatements.S_mo_21225

/-!
Source: https://mathoverflow.net/questions/21225
Credit: @Kay0k1

The monomials with exponents at most one at the tau_i are a basis over the coefficients. This is shown by solving the
relations for tau_(i+1) after inverting a.
-/

namespace OMA.P_mo_21225

open MvPolynomial OMA.S_mo_21225

/-- The field with two elements. -/
abbrev K : Type := ZMod 2

/-! ### Monomials and their degrees -/

noncomputable def em (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) : Poly :=
  rename (fun i => Sum.inl (Sum.inl i)) (monomial c (1 : K)) * rename (fun i => Sum.inl (Sum.inr i)) (monomial x (1 : K)) *
    rename (fun i => Sum.inr i) (monomial t (1 : K))

lemma em_mul (c c' : Fin 2 →₀ ℕ) (x t x' t' : ℕ →₀ ℕ) : em c x t * em c' x' t' = em (c + c') (x + x') (t + t') := by
  have h : ∀ {σ : Type} (d d' : σ →₀ ℕ), (monomial (d + d') (1 : K)) = monomial d 1 * monomial d' 1 := by
    intro σ d d'; rw [monomial_mul, one_mul]
  unfold em
  rw [h, h, h, map_mul, map_mul, map_mul]
  ring

lemma em_zero : em 0 0 0 = 1 := by simp [em]
lemma em_a : em (Finsupp.single 0 1) 0 0 = a := by simp [em, a, X, rename_monomial]
lemma em_u : em (Finsupp.single 1 1) 0 0 = u := by simp [em, u, X, rename_monomial]
lemma em_xi (i : ℕ) : em 0 (Finsupp.single i 1) 0 = xi i := by simp [em, xi, X, rename_monomial]
lemma em_tau (i : ℕ) : em 0 0 (Finsupp.single i 1) = tau i := by simp [em, tau, X, rename_monomial]

lemma exists_em (d : Gen →₀ ℕ) : ∃ c x t, monomial d (1 : K) = em c x t := by
  have hg : ∀ g : Gen, ∃ c x t, (X g : Poly) = em c x t := by
    rintro ((i | i) | i)
    · fin_cases i
      · exact ⟨_, _, _, em_a.symm⟩
      · exact ⟨_, _, _, em_u.symm⟩
    · exact ⟨_, _, _, (em_xi i).symm⟩
    · exact ⟨_, _, _, (em_tau i).symm⟩
  have hp : ∀ (g : Gen) (n : ℕ), ∃ c x t, (X g : Poly) ^ n = em c x t := by
    intro g n
    induction n with
    | zero => exact ⟨0, 0, 0, by rw [pow_zero, em_zero]⟩
    | succ n ih =>
      obtain ⟨c, x, t, h⟩ := ih
      obtain ⟨c', x', t', h'⟩ := hg g
      exact ⟨_, _, _, by rw [pow_succ, h, h', em_mul]⟩
  induction d using Finsupp.induction with
  | zero => exact ⟨0, 0, 0, by rw [em_zero]; rfl⟩
  | single_add g n d _ _ ih =>
    obtain ⟨c, x, t, h⟩ := ih
    obtain ⟨c', x', t', h'⟩ := hp g n
    refine ⟨c' + c, x' + x, t' + t, ?_⟩
    rw [← em_mul, ← h, ← h', X_pow_eq_monomial, monomial_mul, one_mul]

def sX (x : ℕ →₀ ℕ) : ℕ := x.sum fun i e => e * (2 ^ (i + 1) - 1)
def sT (t : ℕ →₀ ℕ) : ℕ := t.sum fun i e => e * (2 ^ i - 1)
def nT (t : ℕ →₀ ℕ) : ℕ := t.sum fun _ e => e

lemma sum_lin (w : ℕ → ℕ) (x y : ℕ →₀ ℕ) :
    (x + y).sum (fun i e => e * w i) = x.sum (fun i e => e * w i) + y.sum (fun i e => e * w i) :=
  Finsupp.sum_add_index' (fun i => zero_mul _) (fun i e e' => add_mul _ _ _)

lemma sX_add (x y : ℕ →₀ ℕ) : sX (x + y) = sX x + sX y := sum_lin (fun i => 2 ^ (i + 1) - 1) x y
lemma sT_add (x y : ℕ →₀ ℕ) : sT (x + y) = sT x + sT y := sum_lin (fun i => 2 ^ i - 1) x y
lemma nT_add (x y : ℕ →₀ ℕ) : nT (x + y) = nT x + nT y :=
  Finsupp.sum_add_index' (fun i => rfl) (fun i e e' => rfl)
lemma sX_single (i n : ℕ) : sX (Finsupp.single i n) = n * (2 ^ (i + 1) - 1) := Finsupp.sum_single_index (zero_mul _)
lemma sT_single (i n : ℕ) : sT (Finsupp.single i n) = n * (2 ^ i - 1) := Finsupp.sum_single_index (zero_mul _)
lemma nT_single (i n : ℕ) : nT (Finsupp.single i n) = n := Finsupp.sum_single_index rfl

lemma cast_pow_sub (i : ℕ) : ((2 ^ i - 1 : ℕ) : ℤ) = 2 ^ i - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; simp

/-- The degree of a monomial. -/
def W (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) : ℤ × ℤ :=
  (c 1 + sX x + sT t + nT t, -c 0 - c 1 + sX x + sT t)

lemma weight_one {σ : Type} (w : σ → ℤ × ℤ) (i : σ) (n : ℕ) : Finsupp.weight w (Finsupp.single i n) = n • w i := by
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_single_index (zero_smul ℕ _)

lemma weight_coef (c : Fin 2 →₀ ℕ) : Finsupp.weight degCoef c = ((c 1 : ℤ), -(c 0 : ℤ) - c 1) := by
  induction c using Finsupp.induction_linear with
  | zero => exact Prod.ext (by simp) (by simp)
  | add c d hc hd =>
    rw [map_add, hc, hd]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Finsupp.add_apply, Nat.cast_add] <;> ring
  | single i n =>
    rw [weight_one]
    fin_cases i <;> simp [degCoef]

lemma hom_rename {σ : Type} (g : σ → Gen) (d : σ →₀ ℕ) (w : ℤ × ℤ) (h : Finsupp.weight (degGen ∘ g) d = w) :
    IsWeightedHomogeneous degGen (rename g (monomial d (1 : K))) w := by
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← h, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • degGen i) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)

lemma weight_xi (x : ℕ →₀ ℕ) :
    Finsupp.weight (degGen ∘ fun i : ℕ => Sum.inl (Sum.inr i)) x = ((sX x : ℤ), (sX x : ℤ)) := by
  induction x using Finsupp.induction_linear with
  | zero => exact Prod.ext (by simp [sX]) (by simp [sX])
  | add c d hc hd =>
    rw [map_add, hc, hd, sX_add]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
  | single i n =>
    rw [weight_one, sX_single, Nat.cast_mul, cast_pow_sub]
    refine Prod.ext ?_ ?_ <;> simp [degGen]

lemma weight_tau (t : ℕ →₀ ℕ) :
    Finsupp.weight (degGen ∘ fun i : ℕ => Sum.inr i) t = ((sT t + nT t : ℤ), (sT t : ℤ)) := by
  induction t using Finsupp.induction_linear with
  | zero => exact Prod.ext (by simp [sT, nT]) (by simp [sT])
  | add c d hc hd =>
    rw [map_add, hc, hd, sT_add, nT_add]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> ring
  | single i n =>
    rw [weight_one, sT_single, nT_single, Nat.cast_mul, cast_pow_sub]
    refine Prod.ext ((Prod.smul_fst _ _).trans ?_) ((Prod.smul_snd _ _).trans ?_)
    · change n • ((2 : ℤ) ^ i) = _
      rw [nsmul_eq_mul]; ring
    · change n • ((2 : ℤ) ^ i - 1) = _
      rw [nsmul_eq_mul]

lemma em_hom (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) : IsWeightedHomogeneous degGen (em c x t) (W c x t) := by
  have h1 := hom_rename (fun i : Fin 2 => Sum.inl (Sum.inl i)) c _ (weight_coef c)
  have h2 := hom_rename _ x _ (weight_xi x)
  have h3 := hom_rename _ t _ (weight_tau t)
  have h4 := (h1.mul h2).mul h3
  have h5 : W c x t = ((c 1 : ℤ), -(c 0 : ℤ) - c 1) + ((sX x : ℤ), (sX x : ℤ)) + ((sT t + nT t : ℤ), (sT t : ℤ)) := by
    refine Prod.ext ?_ ?_ <;> simp only [W, Prod.fst_add, Prod.snd_add] <;> ring
  rw [h5]
  exact h4

/-! ### Reduction to exponents at most one -/

/-- The class of a monomial. -/
noncomputable def B (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) : DualSteenrod := Ideal.Quotient.mk relations (em c x t)

lemma tau_sq (i : ℕ) : Ideal.Quotient.mk relations (tau i ^ 2) =
    Ideal.Quotient.mk relations (a * tau (i + 1) + (u + a * tau 0) * xi i) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)

/-- The span of the reduced monomials of degree `w`. -/
noncomputable def Sp (w : ℤ × ℤ) : Submodule K DualSteenrod :=
  Submodule.span K {y | ∃ c x t, (∀ i, t i ≤ 1) ∧ W c x t = w ∧ B c x t = y}

lemma em_two (i : ℕ) : em 0 0 (Finsupp.single i 2) = tau i ^ 2 := by
  rw [pow_two, ← em_tau, em_mul, add_zero, add_zero, ← Finsupp.single_add]

lemma em_step (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) : em c x (s + Finsupp.single i 2) = em c x s * tau i ^ 2 := by
  rw [← em_two, em_mul, add_zero, add_zero]

lemma em_step1 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    em (c + Finsupp.single 0 1) x (s + Finsupp.single (i + 1) 1) = em c x s * (a * tau (i + 1)) := by
  rw [← em_a, ← em_tau, em_mul, em_mul, add_zero, add_zero, add_zero, zero_add]

lemma em_step2 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    em (c + Finsupp.single 1 1) (x + Finsupp.single i 1) s = em c x s * (u * xi i) := by
  rw [← em_u, ← em_xi, em_mul, em_mul, add_zero, add_zero, add_zero, zero_add]

lemma em_step3 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    em (c + Finsupp.single 0 1) (x + Finsupp.single i 1) (s + Finsupp.single 0 1) = em c x s * (a * xi i * tau 0) := by
  rw [← em_a, ← em_xi, ← em_tau, em_mul, em_mul, em_mul]
  simp only [add_zero, zero_add]

lemma B_step (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) : B c x (s + Finsupp.single i 2) =
    B (c + Finsupp.single 0 1) x (s + Finsupp.single (i + 1) 1) +
    B (c + Finsupp.single 1 1) (x + Finsupp.single i 1) s +
    B (c + Finsupp.single 0 1) (x + Finsupp.single i 1) (s + Finsupp.single 0 1) := by
  unfold B
  rw [em_step, map_mul, tau_sq, ← map_mul, em_step1, em_step2, em_step3, ← map_add, ← map_add]
  refine congrArg _ ?_
  ring

lemma two_pow_cast (i : ℕ) : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) = 2 * 2 ^ i - 1 := by
  rw [cast_pow_sub, pow_succ, mul_comm]

lemma W_step1 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    W (c + Finsupp.single 0 1) x (s + Finsupp.single (i + 1) 1) = W c x (s + Finsupp.single i 2) := by
  unfold W
  rw [sT_add, sT_add, nT_add, nT_add, sT_single, sT_single, nT_single, nT_single]
  simp only [Nat.cast_add, Nat.cast_mul, cast_pow_sub, Finsupp.add_apply, Prod.mk.injEq]
  constructor <;> simp <;> ring

lemma W_step2 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    W (c + Finsupp.single 1 1) (x + Finsupp.single i 1) s = W c x (s + Finsupp.single i 2) := by
  unfold W
  rw [sX_add, sT_add, nT_add, sX_single, sT_single, nT_single]
  simp only [Nat.cast_add, Nat.cast_mul, cast_pow_sub, Finsupp.add_apply, Prod.mk.injEq]
  constructor <;> simp <;> ring

lemma W_step3 (c : Fin 2 →₀ ℕ) (x s : ℕ →₀ ℕ) (i : ℕ) :
    W (c + Finsupp.single 0 1) (x + Finsupp.single i 1) (s + Finsupp.single 0 1) = W c x (s + Finsupp.single i 2) := by
  unfold W
  rw [sX_add, sT_add, sT_add, nT_add, nT_add, sX_single, sT_single, sT_single, nT_single, nT_single]
  simp only [Nat.cast_add, Nat.cast_mul, cast_pow_sub, Finsupp.add_apply, Prod.mk.injEq]
  constructor <;> simp <;> ring

lemma reduce (n : ℕ) : ∀ c x t, nT t = n → B c x t ∈ Sp (W c x t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c x t ht
  by_cases h : ∀ i, t i ≤ 1
  · exact Submodule.subset_span ⟨c, x, t, h, rfl, rfl⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨s, rfl⟩ : ∃ s, t = s + Finsupp.single i 2 := by
      refine ⟨t - Finsupp.single i 2, ?_⟩
      ext j
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    rw [nT_add, nT_single] at ht
    rw [B_step]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [← W_step1]
      exact ih (nT s + 1) (by omega) _ _ _ (by rw [nT_add, nT_single])
    · rw [← W_step2]
      exact ih (nT s) (by omega) _ _ _ rfl
    · rw [← W_step3 c x s i]
      exact ih (nT s + 1) (by omega) _ _ _ (by rw [nT_add, nT_single])

lemma hom_mem (p : Poly) (w : ℤ × ℤ) (hp : IsWeightedHomogeneous degGen p w) :
    Ideal.Quotient.mk relations p ∈ Sp w := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨c, x, t, h⟩ := exists_em d
  have hw : W c x t = w := by
    rw [← hp (mem_support_iff.1 hd)]
    have := em_hom c x t
    rw [← h] at this
    exact (this (d := d) (by simp)).symm
  have : monomial d (coeff d p) = coeff d p • em c x t := by
    rw [← h, smul_monomial, smul_eq_mul, mul_one]
  rw [this, ← hw]
  exact Submodule.smul_mem _ _ (reduce _ c x t rfl)

/-! ### Linear independence -/

/-- The ring of the generators without the `τ i`. -/
abbrev P0 : Type := MvPolynomial (Fin 2 ⊕ ℕ) K
/-- Its field of fractions. -/
abbrev S : Type := FractionRing P0

noncomputable def g0 (i : Fin 2 ⊕ ℕ) : S := algebraMap P0 S (X i)

lemma g0_ne (i : Fin 2 ⊕ ℕ) : g0 i ≠ 0 := by
  unfold g0
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact X_ne_zero i

/-- The image of `τ i`. -/
noncomputable def t0 : ℕ → Polynomial S
  | 0 => Polynomial.X
  | i + 1 => Polynomial.C (g0 (Sum.inl 0))⁻¹ * (t0 i ^ 2 -
      (Polynomial.C (g0 (Sum.inl 1)) + Polynomial.C (g0 (Sum.inl 0)) * Polynomial.X) * Polynomial.C (g0 (Sum.inr i)))

lemma t0_degree (i : ℕ) : (t0 i).degree = ((2 ^ i : ℕ) : WithBot ℕ) := by
  induction i with
  | zero => simp [t0]
  | succ i ih =>
    have h1 : ((Polynomial.C (g0 (Sum.inl 1)) + Polynomial.C (g0 (Sum.inl 0)) * Polynomial.X) *
        Polynomial.C (g0 (Sum.inr i)) : Polynomial S).degree = 1 := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (g0_ne _), add_zero, add_comm,
        Polynomial.degree_linear (g0_ne _)]
    have h2 : (t0 i ^ 2).degree = ((2 ^ (i + 1) : ℕ) : WithBot ℕ) := by
      rw [pow_two, Polynomial.degree_mul, ih, ← Nat.cast_add]
      congr 1
      ring
    rw [t0, Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (g0_ne _)), zero_add,
      Polynomial.degree_sub_eq_left_of_degree_lt, h2]
    rw [h1, h2]
    have : 1 < 2 ^ (i + 1) := Nat.one_lt_two_pow (by omega)
    exact_mod_cast this

/-- The products of the `t0 i`, sorted by degree. -/
noncomputable def sq : Polynomial.Sequence S where
  elems' n := ∏ i ∈ n.bitIndices.toFinset, t0 i
  degree_eq' n := by
    rw [Polynomial.degree_prod, Finset.sum_congr rfl fun i _ => t0_degree i, ← Nat.cast_sum]
    congr 1
    exact Finset.sum_toFinset_bitIndices_two_pow n

noncomputable def psi0 : Poly →ₐ[K] Polynomial S := aeval (Sum.elim (fun i => Polynomial.C (g0 i)) t0)

lemma t0_succ (i : ℕ) : Polynomial.C (g0 (Sum.inl 0)) * t0 (i + 1) = t0 i ^ 2 -
    (Polynomial.C (g0 (Sum.inl 1)) + Polynomial.C (g0 (Sum.inl 0)) * Polynomial.X) * Polynomial.C (g0 (Sum.inr i)) := by
  rw [show t0 (i + 1) = Polynomial.C (g0 (Sum.inl 0))⁻¹ * (t0 i ^ 2 -
      (Polynomial.C (g0 (Sum.inl 1)) + Polynomial.C (g0 (Sum.inl 0)) * Polynomial.X) *
        Polynomial.C (g0 (Sum.inr i))) from rfl,
    ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (g0_ne _), Polynomial.C_1, one_mul]

lemma psi0_rel (p : Poly) (hp : p ∈ relations) : psi0 p = 0 := by
  have : relations ≤ RingHom.ker psi0 := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [psi0, tau, a, u, xi, map_sub, map_add, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr]
    rw [t0_succ, show t0 0 = Polynomial.X from rfl]
    ring
  exact this hp

noncomputable def psi : DualSteenrod →ₐ[K] Polynomial S := Ideal.Quotient.liftₐ relations psi0 psi0_rel

/-- Indices of the reduced monomials. -/
abbrev Ix : Type := {i : (Fin 2 →₀ ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ) // ∀ j, i.2.2 j ≤ 1}

noncomputable def fam (i : Ix) : DualSteenrod := B i.1.1 i.1.2.1 i.1.2.2

noncomputable def e0 (c : Fin 2 →₀ ℕ) (x : ℕ →₀ ℕ) : Fin 2 ⊕ ℕ →₀ ℕ :=
  c.mapDomain Sum.inl + x.mapDomain Sum.inr

lemma e0_inl (c : Fin 2 →₀ ℕ) (x : ℕ →₀ ℕ) (i : Fin 2) : e0 c x (Sum.inl i) = c i := by
  rw [e0, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    add_zero]

lemma e0_inr (c : Fin 2 →₀ ℕ) (x : ℕ →₀ ℕ) (i : ℕ) : e0 c x (Sum.inr i) = x i := by
  rw [e0, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    zero_add]

lemma psi_B (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) (ht : ∀ i, t i ≤ 1) :
    psi (B c x t) = algebraMap P0 S (monomial (e0 c x) 1) • sq (∑ i ∈ t.support, 2 ^ i) := by
  have h1 : psi (B c x t) = psi0 (em c x t) := rfl
  have h2 : ∀ p : P0, aeval (fun i => Polynomial.C (g0 i)) p = Polynomial.C (algebraMap P0 S p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => 
      rw [← algebraMap_eq, AlgHom.commutes]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X]; rfl
  have h3 : (sq (∑ i ∈ t.support, 2 ^ i) : Polynomial S) = ∏ i ∈ t.support, t0 i := by
    change ∏ i ∈ (∑ i ∈ t.support, 2 ^ i).bitIndices.toFinset, t0 i = _
    rw [Finset.toFinset_bitIndices_sum_two_pow]
  have h4 : monomial (e0 c x) (1 : K) = rename Sum.inl (monomial c 1) * rename Sum.inr (monomial x 1) := by
    rw [rename_monomial, rename_monomial, monomial_mul, one_mul, e0]
  rw [h1, h3, ← Polynomial.C_mul', ← h2, h4, map_mul, aeval_rename, aeval_rename]
  unfold em psi0
  rw [map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename]
  congr 1
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finsupp.mem_support_iff.1 hi
  have := ht i
  rw [show t i = 1 by omega, pow_one]
  rfl

lemma fam_li : LinearIndependent K fam := by
  refine LinearIndependent.of_comp psi.toLinearMap ?_
  have h1 : LinearIndependent K fun d : (Fin 2 ⊕ ℕ →₀ ℕ) => algebraMap P0 S (monomial d (1 : K)) := by
    have := (basisMonomials (Fin 2 ⊕ ℕ) K).linearIndependent
    rw [coe_basisMonomials] at this
    exact this.map' (Algebra.linearMap P0 S |>.restrictScalars K)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective P0 S))
  have h2 := linearIndependent_smul h1 (sq.linearIndependent)
  let j : Ix → (Fin 2 ⊕ ℕ →₀ ℕ) × ℕ := fun i => (e0 i.1.1 i.1.2.1, ∑ k ∈ i.1.2.2.support, 2 ^ k)
  have hj : Function.Injective j := by
    rintro ⟨⟨c, x, t⟩, ht⟩ ⟨⟨c', x', t'⟩, ht'⟩ h
    simp only [j, Prod.mk.injEq] at h
    obtain ⟨h, h'⟩ := h
    have e1 : c = c' := by
      ext i
      have := DFunLike.congr_fun h (Sum.inl i)
      rwa [e0_inl, e0_inl] at this
    have e2 : x = x' := by
      ext i
      have := DFunLike.congr_fun h (Sum.inr i)
      rwa [e0_inr, e0_inr] at this
    have e3 : t.support = t'.support := by
      rw [← Finset.toFinset_bitIndices_sum_two_pow t.support, h', Finset.toFinset_bitIndices_sum_two_pow]
    have e4 : t = t' := by
      ext i
      have h1 := ht i
      have h2 := ht' i
      have h3 := Finset.ext_iff.1 e3 i
      simp only [Finsupp.mem_support_iff] at h3 h1 h2
      omega
    subst e1 e2 e4
    rfl
  have h3 := h2.comp j hj
  have h4 : psi.toLinearMap ∘ fam = (fun p : (Fin 2 ⊕ ℕ →₀ ℕ) × ℕ =>
      algebraMap P0 S (monomial p.1 (1 : K)) • (sq p.2 : Polynomial S)) ∘ j := by
    funext i
    exact psi_B i.1.1 i.1.2.1 i.1.2.2 i.2
  rw [h4]
  exact h3

lemma fam_span : ⊤ ≤ Submodule.span K (Set.range fam) := by
  rintro y -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  have h := hom_mem (monomial d (coeff d p)) _ (isWeightedHomogeneous_monomial _ _ _ rfl)
  refine Submodule.span_mono ?_ h
  rintro _ ⟨c, x, t, ht, -, rfl⟩
  exact ⟨⟨(c, x, t), ht⟩, rfl⟩

noncomputable def basis : Module.Basis Ix K DualSteenrod := Module.Basis.mk fam_li fam_span

lemma basis_apply (i : Ix) : basis i = B i.1.1 i.1.2.1 i.1.2.2 := by
  unfold basis
  rw [Module.Basis.mk_apply]
  rfl

/-! ### Forgetting the action -/

lemma forget_rel (p : Poly) (hp : p ∈ relations) : forget p = 0 := by
  have : relations ≤ RingHom.ker forget := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [forget, tau, a, u, xi]
  exact this hp

noncomputable def forgetA : DualSteenrod →ₐ[K] Classical := Ideal.Quotient.liftₐ relations forget forget_rel

lemma forgetA_mk (p : Poly) : forgetA (Ideal.Quotient.mk relations p) = forget p := rfl

lemma forgetCoef_monomial (c : Fin 2 →₀ ℕ) : forgetCoef (monomial c 1) = 0 ^ c 0 := by
  rw [forgetCoef, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp

lemma mono_add {σ : Type} (d d' : σ →₀ ℕ) : (monomial (d + d') (1 : K)) = monomial d 1 * monomial d' 1 := by
  rw [monomial_mul, one_mul]

lemma sq_monomial (x : ℕ →₀ ℕ) : aeval (fun i => (X i : Classical) ^ 2) (monomial x (1 : K)) = monomial (2 • x) (1 : K) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, show (monomial (0 : ℕ →₀ ℕ) (1 : K)) = 1 from rfl, map_one]
  | add x y hx hy => rw [mono_add, map_mul, hx, hy, smul_add, mono_add]
  | single i n =>
    have h : (Finsupp.single i n).prod (fun i k => ((X i : Classical) ^ 2) ^ k) = ((X i : Classical) ^ 2) ^ n :=
      Finsupp.prod_single_index (pow_zero _)
    rw [aeval_monomial, map_one, one_mul, h, ← pow_mul, X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul]

lemma forget_em (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) :
    forget (em c x t) = ((0 : K) ^ c 0) • monomial (t + 2 • x) (1 : K) := by
  unfold em forget
  rw [map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename]
  have h1 : aeval ((Sum.elim (Sum.elim ![0, 1] fun i => X i ^ 2) fun i => X i : Gen → Classical) ∘
      fun i => Sum.inl (Sum.inl i)) (monomial c (1 : K)) = C ((0 : K) ^ c 0) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp
  have h2 : aeval ((Sum.elim (Sum.elim ![0, 1] fun i => X i ^ 2) fun i => X i : Gen → Classical) ∘
      fun i => Sum.inl (Sum.inr i)) (monomial x (1 : K)) = monomial (2 • x) (1 : K) := sq_monomial x
  have h3 : aeval ((Sum.elim (Sum.elim ![0, 1] fun i => X i ^ 2) fun i => X i : Gen → Classical) ∘
      fun i => Sum.inr i) (monomial t (1 : K)) = monomial t (1 : K) := aeval_X_left_apply _
  rw [h1, h2, h3, mul_assoc, ← mono_add, C_mul', add_comm]

/-- Halves and parities of exponents. -/
noncomputable def half (α : ℕ →₀ ℕ) : ℕ →₀ ℕ := α.mapRange (· / 2) rfl
noncomputable def par (α : ℕ →₀ ℕ) : ℕ →₀ ℕ := α.mapRange (· % 2) rfl

lemma par_le (α : ℕ →₀ ℕ) (i : ℕ) : par α i ≤ 1 := by
  simp only [par, Finsupp.mapRange_apply]; omega

lemma par_half (α : ℕ →₀ ℕ) : par α + 2 • half α = α := by
  ext i
  simp only [par, half, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  omega

lemma half_eq (x t : ℕ →₀ ℕ) (ht : ∀ i, t i ≤ 1) : half (t + 2 • x) = x := by
  ext i
  have := ht i
  simp only [half, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  omega

lemma par_eq (x t : ℕ →₀ ℕ) (ht : ∀ i, t i ≤ 1) : par (t + 2 • x) = t := by
  ext i
  have := ht i
  simp only [par, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  omega

lemma deg_eq (α : ℕ →₀ ℕ) : deg α = 2 * (sX (half α) + sT (par α)) + nT (par α) := by
  have h1 : deg (par α + 2 • half α) = deg (par α) + deg (2 • half α) := sX_add _ _
  have h2 : deg (2 • half α) = 2 * sX (half α) := by rw [two_nsmul, two_mul]; exact sX_add _ _
  have h3 : ∀ t, deg t = 2 * sT t + nT t := by
    intro t
    unfold deg sT nT
    rw [Finsupp.mul_sum, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i _ => ?_
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le this
    rw [pow_succ, hm, show (1 + m) * 2 - 1 = 2 * m + 1 by omega, show 1 + m - 1 = m by omega]
    ring
  rw [par_half] at h1
  rw [h1, h2, h3]
  ring

lemma slice_eq (α : ℕ →₀ ℕ) : slice α = sX (half α) + sT (par α) := by
  unfold slice sX sT half par
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _), Finsupp.sum_mapRange_index (fun _ => zero_mul _),
    ← Finsupp.sum_add]

lemma B_unit (c c' : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) :
    Ideal.Quotient.mk relations (unit (monomial c 1)) * B c' x t = B (c + c') x t := by
  have : unit (monomial c 1) = em c 0 0 := by simp [em, unit]
  rw [this, B, ← map_mul, em_mul, zero_add, zero_add, B]

lemma B_split (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) :
    B c x t = Ideal.Quotient.mk relations (unit (monomial c 1)) * B 0 x t := by
  rw [B_unit, add_zero]

lemma under_apply {V : ℤ × ℤ} (θ : Operation V) (f : Classical →ₗ[K] K) (h : Underlies f θ) (α : ℕ →₀ ℕ) :
    f (monomial α 1) = forgetCoef (θ.toFun (B 0 (half α) (par α))) := by
  have := h (em 0 (half α) (par α))
  rw [forget_em, par_half, Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_smul] at this
  exact this

lemma exists_under {V : ℤ × ℤ} (θ : Operation V) : ∃ f : Classical →ₗ[K] K, Underlies f θ := by
  let f : Classical →ₗ[K] K := (basisMonomials ℕ K).constr K fun α => forgetCoef (θ.toFun (B 0 (half α) (par α)))
  have hf : ∀ α, f (monomial α 1) = forgetCoef (θ.toFun (B 0 (half α) (par α))) := by
    intro α
    have := (basisMonomials ℕ K).constr_basis K (fun α => forgetCoef (θ.toFun (B 0 (half α) (par α)))) α
    rwa [coe_basisMonomials] at this
  have key : f ∘ₗ forgetA.toLinearMap = forgetCoef.toLinearMap ∘ₗ θ.toFun := by
    refine basis.ext fun i => ?_
    obtain ⟨⟨c, x, t⟩, ht⟩ := i
    rw [basis_apply]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [B_split, θ.linear, map_mul forgetCoef, forgetCoef_monomial, ← B_split, B, forgetA_mk, forget_em, map_smul, hf,
      half_eq x t ht, par_eq x t ht, smul_eq_mul]
  exact ⟨f, fun p => LinearMap.congr_fun key (Ideal.Quotient.mk relations p)⟩

lemma forgetCoef_ne (q : Coef) (h : forgetCoef q ≠ 0) : ∃ e : Fin 2 →₀ ℕ, coeff e q ≠ 0 ∧ e 0 = 0 := by
  rw [q.as_sum, map_sum] at h
  obtain ⟨e, he, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e, mem_support_iff.1 he, ?_⟩
  by_contra h0
  refine he' ?_
  rw [show monomial e (coeff e q) = coeff e q • monomial e (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, forgetCoef_monomial, zero_pow h0, smul_zero]

lemma image_le (n k : ℤ) (θ : Operation (n, k)) (f : Classical →ₗ[K] K) (h : Underlies f θ) (α : ℕ →₀ ℕ)
    (hα : f (monomial α 1) ≠ 0) : (deg α : ℤ) = n + k ∧ (slice α : ℤ) ≤ k := by
  rw [under_apply θ f h] at hα
  obtain ⟨e, he, he0⟩ := forgetCoef_ne _ hα
  have h1 := θ.degree _ _ (em_hom 0 (half α) (par α)) he
  rw [weight_coef, he0] at h1
  simp only [W, Finsupp.coe_zero, Pi.zero_apply, Prod.mk_sub_mk, Prod.mk.injEq] at h1
  rw [deg_eq, slice_eq]
  push_cast at h1 ⊢
  constructor
  · linarith [h1.1, h1.2]
  · have : (0 : ℤ) ≤ e 1 := Int.natCast_nonneg _
    linarith [h1.1, h1.2]

/-! ### Construction of operations -/

/-- The value on a basis element. -/
noncomputable def val (k : ℤ) (f : Classical →ₗ[K] K) (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) : Coef :=
  f (monomial (t + 2 • x) 1) • monomial (c + Finsupp.single 1 (k - (sX x + sT t)).toNat) (1 : K)

noncomputable def th (k : ℤ) (f : Classical →ₗ[K] K) : DualSteenrod →ₗ[K] Coef :=
  basis.constr K fun i => val k f i.1.1 i.1.2.1 i.1.2.2

lemma th_B (k : ℤ) (f : Classical →ₗ[K] K) (c : Fin 2 →₀ ℕ) (x t : ℕ →₀ ℕ) (ht : ∀ i, t i ≤ 1) :
    th k f (B c x t) = val k f c x t := by
  have := basis.constr_basis K (fun i : Ix => val k f i.1.1 i.1.2.1 i.1.2.2) ⟨(c, x, t), ht⟩
  rwa [basis_apply] at this

lemma th_linear (k : ℤ) (f : Classical →ₗ[K] K) (c : Coef) (y : DualSteenrod) :
    th k f (Ideal.Quotient.mk relations (unit c) * y) = c * th k f y := by
  have h1 : ∀ (d : Fin 2 →₀ ℕ) (y : DualSteenrod),
      th k f (Ideal.Quotient.mk relations (unit (monomial d 1)) * y) = monomial d 1 * th k f y := by
    intro d y
    have key : th k f ∘ₗ LinearMap.mulLeft K (Ideal.Quotient.mk relations (unit (monomial d 1))) =
        LinearMap.mulLeft K (monomial d (1 : K)) ∘ₗ th k f := by
      refine basis.ext fun i => ?_
      obtain ⟨⟨c, x, t⟩, ht⟩ := i
      rw [basis_apply]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [B_unit, th_B _ _ _ _ _ ht, th_B _ _ _ _ _ ht, val, val, mul_smul_comm, monomial_mul, one_mul, add_assoc]
    exact LinearMap.congr_fun key y
  rw [c.as_sum, map_sum, map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show monomial d (coeff d c) = coeff d c • monomial d (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, show Ideal.Quotient.mk relations (coeff d c • unit (monomial d 1)) =
      coeff d c • Ideal.Quotient.mk relations (unit (monomial d 1)) from rfl, smul_mul_assoc, map_smul, h1, smul_mul_assoc]

lemma image_ge (n k : ℤ) (f : Classical →ₗ[K] K)
    (h : ∀ α, f (monomial α 1) ≠ 0 → (deg α : ℤ) = n + k ∧ (slice α : ℤ) ≤ k) :
    ∃ θ : Operation (n, k), Underlies f θ := by
  refine ⟨⟨th k f, th_linear k f, ?_⟩, ?_⟩
  · intro p w hp
    have h1 : Sp w ≤ (weightedHomogeneousSubmodule K degCoef (w - (n, k))).comap (th k f) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, x, t, ht, rfl, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, th_B _ _ _ _ _ ht, val]
      by_cases h0 : f (monomial (t + 2 • x) 1) = 0
      · rw [h0, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        rw [mem_weightedHomogeneousSubmodule]
        refine isWeightedHomogeneous_monomial _ _ _ ?_
        obtain ⟨h2, h3⟩ := h _ h0
        rw [deg_eq, half_eq x t ht, par_eq x t ht] at h2
        rw [slice_eq, half_eq x t ht, par_eq x t ht] at h3
        push_cast at h2 h3
        have h4 : ((k - (sX x + sT t)).toNat : ℤ) = k - (sX x + sT t) := Int.toNat_of_nonneg (by linarith)
        rw [weight_coef]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, W, Prod.mk_sub_mk, Prod.mk.injEq, Nat.cast_add, h4]
        have h5 : (Finsupp.single (1 : Fin 2) (k - (sX x + sT t)).toNat) 0 = 0 := by simp
        rw [h5]
        constructor
        · linarith
        · push_cast; ring
    exact h1 (hom_mem p w hp)
  · have key : f ∘ₗ forgetA.toLinearMap = forgetCoef.toLinearMap ∘ₗ th k f := by
      refine basis.ext fun i => ?_
      obtain ⟨⟨c, x, t⟩, ht⟩ := i
      rw [basis_apply]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [th_B _ _ _ _ _ ht, val, map_smul, forgetCoef_monomial, B, forgetA_mk, forget_em, map_smul]
      have h5 : (c + Finsupp.single (1 : Fin 2) (k - (sX x + sT t)).toNat) 0 = c 0 := by simp
      rw [h5, smul_eq_mul, smul_eq_mul, mul_comm]
    exact fun p => LinearMap.congr_fun key (Ideal.Quotient.mk relations p)

lemma caruso (α : ℕ →₀ ℕ) (h : slice α = 0) : α = Finsupp.single 0 (α 0) ∧ α 0 ≤ 1 := by
  have h1 : ∀ i, (α i / 2) * (2 ^ (i + 1) - 1) + (α i % 2) * (2 ^ i - 1) = 0 := by
    intro i
    by_cases hi : i ∈ α.support
    · exact Finset.sum_eq_zero_iff.1 h i hi
    · rw [Finsupp.notMem_support_iff.1 hi]; simp
  have h2 : ∀ i, α i / 2 = 0 := by
    intro i
    have h3 := (Nat.add_eq_zero_iff.1 (h1 i)).1
    have h4 : 1 < 2 ^ (i + 1) := Nat.one_lt_two_pow (by omega)
    exact (Nat.mul_eq_zero.1 h3).resolve_right (by omega)
  constructor
  · ext i
    by_cases hi : i = 0
    · subst hi; simp
    · have h3 := (Nat.add_eq_zero_iff.1 (h1 i)).2
      have h4 : 1 < 2 ^ i := Nat.one_lt_two_pow hi
      have h5 := (Nat.mul_eq_zero.1 h3).resolve_right (by omega)
      have := h2 i
      rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
      omega
  · have := h2 0
    omega

theorem mainT : type_of% @OMA.S_mo_21225.main := by
  refine ⟨fun V θ => ?_, fun n k f => ⟨fun ⟨θ, h⟩ α hα => image_le n k θ f h α hα, image_ge n k f⟩, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_under θ
    refine ⟨f, hf, fun f' hf' => ?_⟩
    refine (basisMonomials ℕ K).ext fun α => ?_
    rw [coe_basisMonomials]
    rw [under_apply θ f hf, under_apply θ f' hf']
  · intro N f hf k hk
    refine image_ge _ _ f fun α hα => ?_
    have h1 := hf α hα
    have h2 := deg_eq α
    have h3 := slice_eq α
    constructor
    · rw [h1]; ring
    · have : 2 * slice α ≤ N := by omega
      have : 2 * (slice α : ℤ) ≤ N := by exact_mod_cast this
      linarith
  · intro n θ f h α hα
    obtain ⟨h1, h2⟩ := image_le n 0 θ f h α hα
    obtain ⟨h3, h4⟩ := caruso α (by omega)
    have h5 : deg α = α 0 := by
      rw [h3]
      unfold deg
      rw [Finsupp.sum_single_index (zero_mul _)]
      simp
    rw [h5] at h1
    have h6 : α 0 = 0 ∨ α 0 = 1 := by omega
    rcases h6 with h6 | h6
    · left
      rw [h6] at h1 h3
      exact ⟨by simpa using h1.symm, by rw [h3]; simp⟩
    · right
      rw [h6] at h1 h3
      exact ⟨by simpa using h1.symm, h3⟩

end OMA.P_mo_21225

theorem OMA.solution : type_of% @OMA.S_mo_21225.main :=
  OMA.P_mo_21225.mainT
