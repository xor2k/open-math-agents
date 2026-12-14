import OMAStatements.S_mo_23984

open OMA.S_mo_23984
open scoped ENNReal
noncomputable section
namespace Kernel
variable {G : Type}

lemma delta_apply (y x : G) [DecidableEq G] :
    delta y x = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [delta, lp.single_apply, h]

lemma single_eq [DecidableEq G] (y : G) (c : ℂ) :
    lp.single (E := fun _ : G => ℂ) 2 y c = c • delta y := by
  classical
  ext x
  by_cases h : x = y <;> simp [delta, lp.single_apply, h]

def coord (x : G) : H G →L[ℂ] ℂ :=
  (lp.evalₗ (𝕜 := ℂ) (fun _ : G => ℂ) 2 x).mkContinuous 1
    (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) f x)

lemma coord_apply (x : G) (f : H G) : coord x f = f x := rfl

lemma expansion (T : Operator G) (f : H G) (x : G) :
    HasSum (fun y => f y * T (delta y) x) (T f x) := by
  classical
  have h := (lp.hasSum_single ENNReal.ofNat_ne_top f).map T T.continuous
  have k := h.map (coord x) (coord x).continuous
  simpa only [Function.comp_def, single_eq, map_smul, smul_eq_mul, coord_apply] using k

lemma op_ext {T U : Operator G} (h : ∀ x y, T (delta y) x = U (delta y) x) :
    T = U := by
  ext f x
  exact (expansion T f x).unique (by simp_rw [h]; exact expansion U f x)

variable [Group G]

lemma vn (T : Operator G) :
    T ∈ groupVN G ↔ ∀ x y : G, T (delta y) x = T (delta 1) (x * y⁻¹) := by
  classical
  constructor
  · intro ht x y
    let R : Operator G := reindex (Equiv.mulRight y⁻¹)
    have hr : R ∈ Set.centralizer (Set.range (leftRegular (G := G))) := by
      rintro _ ⟨g, rfl⟩
      ext f z
      change f ((g⁻¹ * z) * y⁻¹) = f (g⁻¹ * (z * y⁻¹))
      rw [mul_assoc]
    have hd : R (delta 1) = delta y := by
      ext z
      change delta 1 (z * y⁻¹) = delta y z
      simp [delta_apply, mul_inv_eq_one]
    rw [← hd]
    exact congrArg (fun A : Operator G => A (delta 1) x) (ht R hr).symm
  · intro ht U hu
    have hu' (x y : G) : U (delta y) x = U (delta 1) (y⁻¹ * x) := by
      have hd : leftRegular y (delta 1) = delta y := by
        ext z
        change delta 1 (y⁻¹ * z) = delta y z
        simp [delta_apply, inv_mul_eq_one, eq_comm]
      rw [← hd]
      exact congrArg (fun A : Operator G => A (delta 1) x)
        (hu (leftRegular y) ⟨y, rfl⟩).symm
    apply op_ext
    intro x y
    let e : Equiv.Perm G := (Equiv.inv G).trans
      ((Equiv.mulLeft y).trans (Equiv.mulRight x))
    apply (expansion U (T (delta y)) x).unique
    have h := e.hasSum_iff.mpr (expansion T (U (delta y)) x)
    refine HasSum.congr_fun h ?_
    intro z
    symm
    change U (delta y) (y * z⁻¹ * x) * T (delta (y * z⁻¹ * x)) x =
      T (delta y) z * U (delta z) x
    rw [hu', ht, ht z y, hu' x z, mul_comm]
    congr 2 <;> group

variable {a : G → ℂ} {C : ℝ}

omit [Group G] in
lemma sq_sum (f : H G) (s : Finset G) :
    ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num) f s

omit [Group G] in
lemma mem_sq (f : G → ℂ) {B : ℝ} (h : ∀ s : Finset G, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ B) :
    Memℓp f 2 := by
  apply memℓp_gen' (C := B)
  intro s
  simpa using h s

lemma row_sum (h : finiteBound a C) (f : H G) (x : G) :
    Summable fun y => f y * a (x * y⁻¹) := by
  have ha : Memℓp a 2 := by
    apply mem_sq a (B := C ^ 2)
    intro s
    simpa using h s {1} (fun _ => 1)
  let g := reindex ((Equiv.inv G).trans (Equiv.mulLeft x)) ⟨a, ha⟩
  apply Summable.of_norm
  simp only [norm_mul]
  exact lp.summable_mul (by simpa using Real.HolderConjugate.two_two) f g

def conv (a : G → ℂ) (f : H G) (x : G) := ∑' y, f y * a (x * y⁻¹)

lemma bound (h : finiteBound a C) (f : H G) (s : Finset G) :
    ∑ x ∈ s, ‖conv a f x‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
  have ht (x : G) : Filter.Tendsto
      (fun t : Finset G => ∑ y ∈ t, f y * a (x * y⁻¹))
      Filter.atTop (nhds (conv a f x)) := (row_sum h f x).hasSum
  apply le_of_tendsto (tendsto_finsetSum s (fun x _ => (ht x).norm.pow 2))
  apply Filter.Eventually.of_forall
  intro t
  rw [mul_pow]
  exact (h s t f).trans (mul_le_mul_of_nonneg_left (sq_sum f t) (sq_nonneg _))

def lin (h : finiteBound a C) : H G →ₗ[ℂ] H G where
  toFun f := ⟨conv a f, mem_sq _ (bound h f)⟩
  map_add' f g := by
    ext x
    change conv a (f + g) x = conv a f x + conv a g x
    simp only [conv, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (row_sum h f x).tsum_add (row_sum h g x)
  map_smul' c f := by
    ext x
    change conv a (c • f) x = c * conv a f x
    simp only [conv, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

lemma lin_bound (h : finiteBound a C) (hc : 0 ≤ C) (f : H G) :
    ‖lin h f‖ ≤ C * ‖f‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro s
  simp
  exact bound h f s

lemma entries (h : finiteBound a C) (x y : G) :
    lin h (delta y) x = a (x * y⁻¹) := by
  classical
  change (∑' z, delta y z * a (x * z⁻¹)) = _
  rw [tsum_eq_single y]
  · simp [delta_apply]
  · intro z hz
    simp [delta_apply, hz]

lemma finite_test (T : Operator G) (ht : ‖T‖ ≤ C)
    (he : ∀ x y, T (delta y) x = a (x * y⁻¹)) : finiteBound a C := by
  classical
  intro R S c
  let f : H G := ∑ y ∈ S, c y • delta y
  have hf : ‖f‖ ^ 2 = ∑ y ∈ S, ‖c y‖ ^ 2 := by
    simpa [single_eq, f] using
      (lp.norm_sum_single (E := fun _ : G => ℂ) (p := 2) (by norm_num) c S)
  have he' (x : G) : T f x = ∑ y ∈ S, c y * a (x * y⁻¹) := by
    simp only [f, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, he]
  simp_rw [← he']
  rw [← hf, ← mul_pow]
  exact (sq_sum (T f) R).trans (pow_le_pow_left₀ (norm_nonneg _)
    ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) 2)

end Kernel

open Kernel

theorem OMA.solution : type_of% @OMA.S_mo_23984.main := by
  intro G inst
  refine ⟨vn, ?_⟩
  intro a C hc
  constructor
  · intro h
    let T := (lin h).mkContinuous C (lin_bound h hc)
    have he : ∀ x y : G, T (delta y) x = a (x * y⁻¹) := entries h
    refine ⟨T, ⟨(vn T).mpr ?_, LinearMap.mkContinuous_norm_le _ hc _, he⟩, ?_⟩
    · intro x y
      simp only [he, inv_one, mul_one]
    · rintro U ⟨_, _, hu⟩
      exact op_ext fun x y => (hu x y).trans (he x y).symm
  · rintro ⟨T, ⟨_, ht, he⟩, _⟩
    exact finite_test T ht he
