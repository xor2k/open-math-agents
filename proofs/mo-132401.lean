import OMAStatements.S_mo_132401

open OMA.S_mo_132401
open scoped BigOperators

lemma OMA.mo132401_span_zero
    {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) {S : Set M}
    (h : ∀ y ∈ S, f y = 0) {x : M} (hx : x ∈ Submodule.span R S) :
    f x = 0 := by
  have hle : Submodule.span R S ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (h y hy))
  exact LinearMap.mem_ker.mp (hle hx)

lemma OMA.mo132401_period_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (x a b : V) :
    periodPair B x a b = 0 ↔ B x a = 0 ∧ B x b = 0 := by
  constructor
  · intro h
    constructor
    · simpa [periodPair, Complex.mul_re] using congrArg Complex.re h
    · simpa [periodPair, Complex.mul_im] using congrArg Complex.im h
  · rintro ⟨ha, hb⟩
    simp [periodPair, ha, hb]

lemma OMA.mo132401_real_phase (z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).im = 0 := by
  classical
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨((‖z‖ : ℝ) : ℂ) / z, ?_, ?_⟩
    · have hn : ‖z‖ ≠ 0 := fun h => hz (Complex.norm_eq_zero_iff.mp h)
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self hn]
    · simp only [div_mul_cancel₀ _ hz, Complex.ofReal_im]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_132401.main := by
  classical
  intro L _ _ V _ _ ι q B r b u v ω hι hB hsym hdet hspan hreg hperiod hgeom
  have hb (i : Fin r) : b i ∈ polarization b := by
    change b i ∈ Submodule.span ℤ (Set.range b)
    exact Submodule.subset_span (Set.mem_range_self i)
  have hq_all (x : L) (h : ∀ i : Fin r, q x (b i) = 0)
      (m : L) (hm : m ∈ polarization b) : q x m = 0 := by
    change (q x).toIntLinearMap m = 0
    refine OMA.mo132401_span_zero (q x).toIntLinearMap (S := Set.range b) ?_ hm
    rintro y ⟨i, rfl⟩
    exact h i
  have hω_of_basis (x : L) (h : ∀ i : Fin r, q x (b i) = 0) :
      B (ι x) ω = 0 := by
    refine OMA.mo132401_span_zero (B (ι x)) ?_ hspan
    rintro y ⟨i, rfl⟩
    simp only [hB, h i, Int.cast_zero]
  have horth (x : L) :
      B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0 := by
    constructor
    · intro hx
      let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => q (b i) (b j))
      have hA : A.det ≠ 0 := hdet
      let t : Fin r → ℤ := fun i => q x (b i)
      let c : Fin r → ℤ := Matrix.vecMul t A.adjugate
      let m : L := ∑ j, c j • b j
      have hc : Matrix.vecMul c A = A.det • t := by
        change Matrix.vecMul (Matrix.vecMul t A.adjugate) A = _
        rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
      have hm : m ∈ polarization b := by
        exact (polarization b).sum_mem (fun j _ => (polarization b).smul_mem (c j) (hb j))
      have hqm (i : Fin r) : q m (b i) = A.det * q x (b i) := by
        calc
          q m (b i) = ∑ j : Fin r, c j * q (b j) (b i) := by
            change (q.flip (b i)) (∑ j : Fin r, c j • b j) =
              ∑ j : Fin r, c j * (q.flip (b i)) (b j)
            simp only [map_sum, map_zsmul, smul_eq_mul]
          _ = A.det * q x (b i) := by
            have hi := congrFun hc i
            change (∑ j : Fin r, c j * q (b j) (b i)) = A.det • q x (b i) at hi
            simpa only [smul_eq_mul] using hi
      have hy (i : Fin r) : q (A.det • x - m) (b i) = 0 := by
        change (q.flip (b i)) (A.det • x - m) = 0
        rw [map_sub, map_zsmul, smul_eq_mul]
        change A.det * q x (b i) - q m (b i) = 0
        rw [hqm i, sub_self]
      let f : L →+ ℝ := (B.flip ω).toAddMonoidHom.comp ι
      have hfy : f (A.det • x - m) = 0 := hω_of_basis _ hy
      have hfx : f x = 0 := hx
      have hfm : f m = 0 := by
        simpa only [map_sub, map_zsmul, hfx, smul_zero, zero_sub, neg_eq_zero] using hfy
      have hmzero : m = 0 := hreg m hm hfm
      refine hq_all x ?_
      intro i
      have hprod : A.det * q x (b i) = 0 := by
        rw [← hqm i, hmzero]
        simp
      exact (mul_eq_zero.mp hprod).resolve_left hA
    · intro hx
      exact hω_of_basis x (fun i => hx (b i) (hb i))
  obtain ⟨_, huu, hvv, huv, huω, hvω⟩ := hgeom
  have hvu : B v u = 0 := (hsym v u).trans huv
  have hpos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity
  have hsqrt (s : ℝ) : Real.sqrt (1 + s ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hpos s))
  have hphase (a : V) (s : ℝ) :
      B a (phaseImag u v s) =
        (Real.sqrt (1 + s ^ 2))⁻¹ * (B a v + s * B a u) := by
    simp only [phaseImag, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.add_right]
  refine ⟨?_, horth, ?_, ?_, ?_⟩
  · intro x
    exact OMA.mo132401_real_phase (periodPair B (ι x) u v)
  · intro η hη x hx
    have h := (OMA.mo132401_period_zero B (ι x) η ω).mp hx
    by_contra hn
    exact hη x hn ((horth x).mp h.2) h.1
  · intro s
    constructor
    · calc
        B (phaseImag u v s) (phaseImag u v s) =
            (Real.sqrt (1 + s ^ 2))⁻¹ ^ 2 * ((1 + s ^ 2) * B ω ω) := by
          simp only [phaseImag, LinearMap.BilinForm.smul_left,
            LinearMap.BilinForm.smul_right, LinearMap.BilinForm.add_left,
            LinearMap.BilinForm.add_right, huu, hvv, huv, hvu] <;> ring
        _ = B ω ω := by
          rw [inv_pow, Real.sq_sqrt (hpos s).le]
          exact inv_mul_cancel_left₀ (ne_of_gt (hpos s)) _
    · simp only [phaseImag, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.add_left, huω, hvω, mul_zero, add_zero]
  · let slope : L → ℝ := fun x => -(B (ι x) v) / B (ι x) u
    refine (Set.countable_range slope).mono ?_
    intro s hs
    change (∃ x : L, x ≠ 0 ∧ periodPair B (ι x) (phaseImag u v s) ω = 0) at hs
    obtain ⟨x, hx, hp⟩ := hs
    have h := (OMA.mo132401_period_zero B (ι x) (phaseImag u v s) ω).mp hp
    have hslope : B (ι x) v + s * B (ι x) u = 0 := by
      have hzero := h.1
      rw [hphase] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (hsqrt s))
    have hu : B (ι x) u ≠ 0 := by
      intro ha
      have hv : B (ι x) v = 0 := by
        simpa only [ha, mul_zero, add_zero] using hslope
      have hxM : x ∈ polarization b :=
        (hperiod x).mpr ((OMA.mo132401_period_zero B (ι x) u v).mpr ⟨ha, hv⟩)
      exact hx (hreg x hxM h.2)
    refine ⟨x, ?_⟩
    change -(B (ι x) v) / B (ι x) u = s
    apply (div_eq_iff hu).mpr
    linarith only [hslope]
