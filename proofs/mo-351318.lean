import OMAStatements.S_mo_351318
open OMA.S_mo_351318
open scoped BigOperators Topology

namespace OMA.Mo351318

lemma exists_minimum {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin m → ℝ) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hne : ∃ x, Feasible E f x) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  obtain ⟨x₀, hx₀⟩ := hne
  let c : Fin n → ℝ := fun i => b i / a i
  let q : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * (x i - c i) ^ 2
  have hc (i : Fin n) : a i * c i = b i := by
    dsimp [c]
    field_simp [ne_of_gt (ha i)]
  have hobj (x : Fin n → ℝ) :
      objective a b x = q x - ∑ i, a i * c i ^ 2 := by
    unfold objective q
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hc i]
    ring
  let K : Set (Fin n → ℝ) := {x | Feasible E f x ∧ objective a b x ≤ objective a b x₀}
  have hx₀K : x₀ ∈ K := ⟨hx₀, le_rfl⟩
  have hE : Continuous (fun x : Fin n → ℝ => E.mulVec x) := by
    apply continuous_pi
    intro j
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hcontinuous : Continuous (objective a b) := by
    unfold objective
    fun_prop
  have hclosed : IsClosed K := by
    have hK : K = (({x | E.mulVec x = f} ∩ ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
        {x | objective a b x ≤ objective a b x₀}) := by
      ext x
      simp [K, Feasible]
    rw [hK]
    refine ((isClosed_eq hE continuous_const).inter ?_).inter
      (isClosed_le hcontinuous continuous_const)
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (continuous_apply i)
  let r : Fin n → ℝ := fun i => q x₀ / a i + 1
  have hbox : K ⊆ Set.Icc (fun i => c i - r i) (fun i => c i + r i) := by
    intro x hx
    have hqx : q x ≤ q x₀ := by
      have hh := hx.2
      rw [hobj, hobj] at hh
      linarith only [hh]
    have hterm (i : Fin n) : (x i - c i) ^ 2 ≤ q x₀ / a i := by
      apply (le_div_iff₀ (ha i)).2
      rw [mul_comm]
      refine le_trans ?_ hqx
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (ha j).le (sq_nonneg (x j - c j))) (Finset.mem_univ i)
    change (∀ i, c i - r i ≤ x i) ∧ (∀ i, x i ≤ c i + r i)
    constructor
    · intro i
      dsimp [r]
      nlinarith [hterm i, sq_nonneg (x i - c i + 1)]
    · intro i
      dsimp [r]
      nlinarith [hterm i, sq_nonneg (x i - c i - 1)]
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hbox
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn ⟨x₀, hx₀K⟩ hcontinuous.continuousOn
  refine ⟨x, hx.1, ?_⟩
  intro y hy
  by_cases h : objective a b y ≤ objective a b x₀
  · exact hmin (show y ∈ K from ⟨hy, h⟩)
  · exact hx.2.trans (le_of_not_ge h)

lemma objective_along {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
  unfold objective linearChange
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma minimum_candidate {m n : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin m → ℝ} {a b x : Fin n → ℝ} (hx : Feasible E f x)
    (hmin : ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hx, ?_⟩
  intro v hv hsupport
  have hcoord (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ x i + t * v i := by
    by_cases h : x i = 0
    · have hvi := hsupport i h
      simp [h, hvi]
    · have hp : 0 < x i := lt_of_le_of_ne (hx.2 i) (Ne.symm h)
      have hopen : IsOpen ((fun t : ℝ => x i + t * v i) ⁻¹' Set.Ioi 0) :=
        isOpen_Ioi.preimage (by fun_prop)
      have hzero : (0 : ℝ) ∈ (fun t : ℝ => x i + t * v i) ⁻¹' Set.Ioi 0 := by
        simpa using hp
      filter_upwards [hopen.mem_nhds hzero] with t ht
      exact le_of_lt ht
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t * v i :=
    Filter.eventually_all.2 hcoord
  have hlocal : IsLocalMin (fun t : ℝ => objective a b (x + t • v)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, objective a b (x + (0 : ℝ) • v) ≤ objective a b (x + t • v)
    filter_upwards [hnear] with t ht
    rw [zero_smul, add_zero]
    apply hmin
    refine ⟨?_, ht⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero]
    exact hx.1
  have hd : HasDerivAt (fun t : ℝ => objective a b (x + t • v)) (linearChange a b x v) 0 := by
    simp_rw [objective_along]
    simpa [id, Pi.add_def] using ((hasDerivAt_const (0 : ℝ) (objective a b x)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (linearChange a b x v))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∑ i, a i * (v i) ^ 2))
  exact hlocal.hasDerivAt_eq_zero hd

lemma same_support {m n : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin m → ℝ} {a b x y : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hx : Candidate E f a b x) (hy : Candidate E f a b y)
    (hs : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  let v := y - x
  have hv : E.mulVec v = 0 := by
    change E.mulVec (y - x) = 0
    rw [Matrix.mulVec_sub, hy.1.1, hx.1.1, sub_self]
  have hlx : linearChange a b x v = 0 := hx.2 v hv (fun i hi => by
    change y i - x i = 0
    rw [(hs i).1 hi, hi, sub_self])
  have hly : linearChange a b y v = 0 := hy.2 v hv (fun i hi => by
    change y i - x i = 0
    rw [(hs i).2 hi, hi, sub_self])
  have hsum : ∑ i, 2 * a i * (v i) ^ 2 = 0 := by
    calc
      ∑ i, 2 * a i * (v i) ^ 2 =
          linearChange a b y v - linearChange a b x v := by
        unfold linearChange
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change 2 * a i * (y i - x i) ^ 2 =
          2 * (a i * y i - b i) * (y i - x i) -
          2 * (a i * x i - b i) * (y i - x i)
        ring
      _ = 0 := by rw [hly, hlx, sub_self]
  have hnn (i : Fin n) : 0 ≤ 2 * a i * (v i) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (ha i).le) (sq_nonneg (v i))
  funext i
  by_contra hne
  have hp : 0 < 2 * a i * (v i) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (ha i)) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
  have hh : 2 * a i * (v i) ^ 2 ≤ ∑ j, 2 * a j * (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rw [hsum] at hh
  exact (not_lt_of_ge hh) hp

end OMA.Mo351318

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  classical
  intro m n E f a b ha hne
  obtain ⟨z, hz, hzmin⟩ := OMA.Mo351318.exists_minimum E f a b ha hne
  have hzc := OMA.Mo351318.minimum_candidate hz hzmin
  refine ⟨⟨z, hzc⟩, ?_, ?_⟩
  · let support (x : {x // x ∈ {x | Candidate E f a b x}}) : Finset (Fin n) :=
      Finset.univ.filter (fun i => x.1 i ≠ 0)
    have hinj : Function.Injective support := by
      intro x y h
      apply Subtype.ext
      apply OMA.Mo351318.same_support ha x.2 y.2
      intro i
      have hi := Finset.ext_iff.mp h i
      simp [support] at hi
      exact not_iff_not.mp hi
    exact Set.finite_coe_iff.mp (Finite.of_injective support hinj)
  · intro x
    constructor
    · rintro ⟨hx, hxmin⟩
      exact ⟨OMA.Mo351318.minimum_candidate hx hxmin, fun y hy => hxmin y hy.1⟩
    · rintro ⟨hx, hxmin⟩
      exact ⟨hx.1, fun y hy => (hxmin z hzc).trans (hzmin y hy)⟩
