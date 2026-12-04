import OMAStatements.S_mo_414236

open OMA.S_mo_414236

namespace Mo414236

def line (t : ℂ) : Fin 1 → ℂ := fun _ => t

def source : Set (Fin 1 → ℂ) := Set.univ

def boundary : Set (Fin 1 → ℂ) := {x | x 0 * (x 0 - 1) = 0}

def target : Set (Fin 2 → ℂ) := {y | y 0 * y 1 = 1}

lemma algebraic_source : IsAlgebraic source := by
  refine ⟨∅, ?_⟩
  simp [source]

lemma algebraic_boundary : IsAlgebraic boundary := by
  refine ⟨{MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)}, ?_⟩
  intro x
  simp [boundary]

lemma algebraic_target : IsAlgebraic target := by
  refine ⟨{MvPolynomial.X 0 * MvPolynomial.X 1 - 1}, ?_⟩
  intro x
  simp [target, sub_eq_zero]

lemma boundary_subset : boundary ⊆ source := by
  intro x hx
  exact Set.mem_univ x

noncomputable def positiveCoordinate (x : Fin 1 → ℂ) : ℂ :=
  1 + (‖x 0‖ : ℝ)

lemma positiveCoordinate_ne_zero (x : Fin 1 → ℂ) : positiveCoordinate x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [positiveCoordinate] at hr
  linarith [norm_nonneg (x 0)]

noncomputable def extension (x : source) : target :=
  ⟨![positiveCoordinate x.val, (positiveCoordinate x.val)⁻¹], by
    change positiveCoordinate x.val * (positiveCoordinate x.val)⁻¹ = 1
    exact mul_inv_cancel₀ (positiveCoordinate_ne_zero x.val)⟩

lemma continuous_extension : Continuous extension := by
  have hc : Continuous (fun x : source => positiveCoordinate x.val) := by
    have hcoord : Continuous (fun x : source => x.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact continuous_const.add (Complex.continuous_ofReal.comp hcoord.norm)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact hc
  · exact hc.inv₀ (fun x => positiveCoordinate_ne_zero x.val)

noncomputable def boundaryMap (x : boundary) : target :=
  extension ⟨x.val, boundary_subset x.property⟩

lemma algebraic_boundaryMap : IsAlgebraicMap boundaryMap := by
  refine ⟨![1 + MvPolynomial.X 0, 1 - MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0], ?_⟩
  intro x i
  have hx : x.val 0 = 0 ∨ x.val 0 = 1 := by
    have h : x.val 0 * (x.val 0 - 1) = 0 := x.property
    simpa [sub_eq_zero] using mul_eq_zero.mp h
  fin_cases i
  · change positiveCoordinate x.val = MvPolynomial.eval x.val (1 + MvPolynomial.X 0)
    rcases hx with h | h <;> simp [positiveCoordinate, h]
  · change (positiveCoordinate x.val)⁻¹ =
      MvPolynomial.eval x.val (1 - MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0)
    rcases hx with h | h
    · simp [positiveCoordinate, h]
    · simp [positiveCoordinate, h]
      norm_num

noncomputable def univariate : MvPolynomial (Fin 1) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

lemma eval_univariate (p : MvPolynomial (Fin 1) ℂ) (t : ℂ) :
    (univariate p).eval t = MvPolynomial.eval (line t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [univariate]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [univariate, line] at hp ⊢
                    simp [hp]

set_option maxHeartbeats 2000000 in
lemma constant_first (F : source → target) (hF : IsAlgebraicMap F) (s t : ℂ) :
    (F ⟨line s, Set.mem_univ _⟩).val 0 = (F ⟨line t, Set.mem_univ _⟩).val 0 := by
  obtain ⟨p, hp⟩ := hF
  let a := univariate (p 0)
  let b := univariate (p 1)
  have he (z : ℂ) :
      a.eval z = (F ⟨line z, Set.mem_univ _⟩).val 0 ∧
      b.eval z = (F ⟨line z, Set.mem_univ _⟩).val 1 := by
    constructor
    · exact (eval_univariate (p 0) z).trans (hp (⟨line z, Set.mem_univ _⟩ : source) 0).symm
    · exact (eval_univariate (p 1) z).trans (hp (⟨line z, Set.mem_univ _⟩ : source) 1).symm
  have hab : a * b = 1 := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_one, (he z).1, (he z).2]
    exact (F ⟨line z, Set.mem_univ _⟩).property
  have hd : a.natDegree = 0 := by
    have hu : IsUnit a := IsUnit.of_mul_eq_one _ hab
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [← (he s).1, ← (he t).1]
  have hc : Polynomial.C (a.coeff 0) = a := by
    exact (Polynomial.eq_C_of_natDegree_eq_zero hd).symm
  conv_lhs => rw [← hc]
  conv_rhs => rw [← hc]
  simp

end Mo414236

open Mo414236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414236.main) := by
  intro h
  obtain ⟨F, hF, hrestrict⟩ :=
    h 1 2 source boundary target algebraic_source algebraic_boundary algebraic_target
      boundary_subset boundaryMap algebraic_boundaryMap
      ⟨extension, continuous_extension, fun _ => rfl⟩
  let z₀ : boundary := ⟨line 0, by
    change (0 : ℂ) * (0 - 1) = 0
    simp⟩
  let z₁ : boundary := ⟨line 1, by
    change (1 : ℂ) * (1 - 1) = 0
    simp⟩
  have hzero := congrArg (fun y : target => y.val 0) (hrestrict z₀)
  have hone := congrArg (fun y : target => y.val 0) (hrestrict z₁)
  change (F ⟨line 0, Set.mem_univ _⟩).val 0 = positiveCoordinate (line 0) at hzero
  change (F ⟨line 1, Set.mem_univ _⟩).val 0 = positiveCoordinate (line 1) at hone
  have hc := constant_first F hF 0 1
  rw [hzero, hone] at hc
  norm_num [positiveCoordinate, line] at hc
