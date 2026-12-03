import OMAStatements.S_mo_17712

open OMA.S_mo_17712
open Filter
open scoped BigOperators

namespace Mo17712Proof

variable {N : ℕ}

noncomputable def normSq (x : Fin N → ℝ) : ℝ :=
  ∑ i, x i ^ 2

noncomputable def contraction (A : Coeff N) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l

noncomputable def fourForm (A : Coeff N) (u v w z : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * u i * v j * w k * z l

noncomputable def coordinate (i j : Fin N) : ℝ :=
  if j = i then 1 else 0

lemma sum_coordinate_mul (i : Fin N) (a : Fin N → ℝ) :
    (∑ j, coordinate i j * a j) = a i := by
  calc
    _ = coordinate i i * a i := by
      refine Finset.sum_eq_single i ?_ (by simp)
      intro j _ hj
      simp [coordinate, hj]
    _ = a i := by simp [coordinate]

lemma fourForm_contract (A : Coeff N) (u x : Fin N → ℝ) :
    fourForm A u x x x = ∑ i, u i * contraction A x i := by
  simp only [fourForm, contraction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma fourForm_swap_first (A : Coeff N) (hA : TotallySymmetric A)
    (u v w z : Fin N → ℝ) :
    fourForm A u v w z = fourForm A v u w z := by
  unfold fourForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [(hA j i k l).1]
  ring

lemma fourForm_swap_middle (A : Coeff N) (hA : TotallySymmetric A)
    (u v w z : Fin N → ℝ) :
    fourForm A u v w z = fourForm A u w v z := by
  unfold fourForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [(hA i k j l).2.1]
  ring

lemma fourForm_swap_last (A : Coeff N) (hA : TotallySymmetric A)
    (u v w z : Fin N → ℝ) :
    fourForm A u v w z = fourForm A u v z w := by
  unfold fourForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [(hA i j l k).2.2]
  ring

lemma normSq_nonneg (x : Fin N → ℝ) : 0 ≤ normSq x := by
  unfold normSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

lemma coordinate_sq_le (x : Fin N → ℝ) (i : Fin N) : x i ^ 2 ≤ normSq x := by
  unfold normSq
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma normSq_scale (s : ℝ) (x : Fin N → ℝ) :
    normSq (fun i => s * x i) = s ^ 2 * normSq x := by
  simp only [normSq, mul_pow, Finset.mul_sum]

lemma quartic_scale (A : Coeff N) (s : ℝ) (x : Fin N → ℝ) :
    quartic A (fun i => s * x i) = s ^ 4 * quartic A x := by
  simp only [quartic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma extend_unit_bound (A : Coeff N) (r : ℝ)
    (h : ∀ u : Fin N → ℝ, normSq u = 1 → r ≤ quartic A u) (z : Fin N → ℝ) :
    r * normSq z ^ 2 ≤ quartic A z := by
  by_cases hz : 0 < normSq z
  · let s := Real.sqrt (normSq z)
    let u : Fin N → ℝ := fun i => s⁻¹ * z i
    have hs : s ^ 2 = normSq z := Real.sq_sqrt (le_of_lt hz)
    have hspos : 0 < s := Real.sqrt_pos.2 hz
    have hdecomp : (fun i => s * u i) = z := by
      funext i
      change s * (s⁻¹ * z i) = z i
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hn := normSq_scale s u
    rw [hdecomp, hs] at hn
    have hu : normSq u = 1 := by
      apply mul_left_cancel₀ (ne_of_gt hz)
      rw [← hn, mul_one]
    calc
      r * normSq z ^ 2 = s ^ 4 * r := by
        rw [← hs]
        ring
      _ ≤ s ^ 4 * quartic A u := mul_le_mul_of_nonneg_left (h u hu) (by positivity)
      _ = quartic A z := by rw [← quartic_scale A s u, hdecomp]
  · have hn : normSq z = 0 := le_antisymm (le_of_not_gt hz) (normSq_nonneg z)
    have hzero : z = fun _ => 0 := by
      funext i
      have hi := coordinate_sq_le z i
      rw [hn] at hi
      have hs : z i ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
      have hm : z i * z i = 0 := by simpa only [pow_two] using hs
      exact (mul_eq_zero.mp hm).elim id id
    rw [hzero]
    simp [normSq, quartic]

lemma nonneg_of_bounded (A : Coeff N) (b : ℝ)
    (hb : ∀ x : Fin N → ℝ, b ≤ quartic A x) (x : Fin N → ℝ) :
    0 ≤ quartic A x := by
  by_contra h
  have hneg : 0 < -(quartic A x) := neg_pos.mpr (lt_of_not_ge h)
  let c : ℝ := (b ^ 2 + 1) / (-(quartic A x))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (by positivity) (le_of_lt hneg)
  let s := Real.sqrt (Real.sqrt c)
  have hs2 : s ^ 2 = Real.sqrt c := Real.sq_sqrt (Real.sqrt_nonneg c)
  have hs4 : s ^ 4 = c := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = c := by rw [hs2, Real.sq_sqrt hc]
  have hcancel : c * (-(quartic A x)) = b ^ 2 + 1 :=
    div_mul_cancel₀ _ (ne_of_gt hneg)
  have hvalue : c * quartic A x = -(b ^ 2 + 1) := by
    calc
      _ = -(c * (-(quartic A x))) := by ring
      _ = _ := by rw [hcancel]
  have hscaled := hb (fun i => s * x i)
  rw [quartic_scale, hs4, hvalue] at hscaled
  nlinarith only [hscaled, sq_nonneg (b + (1 / 2 : ℝ))]

lemma quartic_eq_eigenvalue (A : Coeff N) (r : ℝ) (x : Fin N → ℝ)
    (hx : normSq x = 1) (he : ∀ i, contraction A x i = r * x i) :
    quartic A x = r := by
  calc
    quartic A x = ∑ i, x i * contraction A x i := fourForm_contract A x x
    _ = ∑ i, r * x i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i]
      ring
    _ = r := by
      rw [← Finset.mul_sum]
      change r * normSq x = r
      rw [hx, mul_one]

lemma continuous_sum {f : Fin N → (Fin N → ℝ) → ℝ}
    (h : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i, f i x) := by
  exact continuous_finsetSum Finset.univ (fun i _ => h i)

lemma continuous_normSq : Continuous (normSq (N := N)) := by
  unfold normSq
  apply continuous_sum
  intro i
  exact (continuous_apply i).pow 2

lemma continuous_quartic (A : Coeff N) : Continuous (quartic A) := by
  unfold quartic
  apply continuous_sum
  intro i
  apply continuous_sum
  intro j
  apply continuous_sum
  intro k
  apply continuous_sum
  intro l
  fun_prop

lemma compact_unit (N : ℕ) : IsCompact {x : Fin N → ℝ | normSq x = 1} := by
  have hbox : IsCompact ((Set.univ : Set (Fin N)).pi (fun _ => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset
  · change IsClosed (Set.preimage (normSq (N := N)) ({1} : Set ℝ))
    exact isClosed_singleton.preimage continuous_normSq
  · intro x hx
    apply Set.mem_pi.mpr
    intro i _
    change normSq x = 1 at hx
    have hi := coordinate_sq_le x i
    rw [hx] at hi
    change (-1 : ℝ) ≤ x i ∧ x i ≤ 1
    constructor <;> nlinarith only [hi, sq_nonneg (x i - 1), sq_nonneg (x i + 1)]

lemma derivative_congr {f : ℝ → ℝ} {a b : ℝ}
    (hd : HasDerivAt f a 0) (hab : a = b) : HasDerivAt f b 0 := by
  subst b
  exact hd

lemma derivative_affine (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const b)
  simp only [id_eq, one_mul, zero_add] at h
  exact h

lemma derivative_sum {f : Fin N → ℝ → ℝ} {a : Fin N → ℝ}
    (h : ∀ i, HasDerivAt (f i) (a i) 0) :
    HasDerivAt (fun t => ∑ i, f i t) (∑ i, a i) 0 := by
  exact HasDerivAt.fun_sum (fun i _ => h i)

lemma derivative_fourTerm (a u v w z du dv dw dz : ℝ) :
    HasDerivAt
      (fun t : ℝ => a * (u + t * du) * (v + t * dv) * (w + t * dw) * (z + t * dz))
      (a * du * v * w * z + a * u * dv * w * z +
        a * u * v * dw * z + a * u * v * w * dz) 0 := by
  have h₁ := (derivative_affine u du).const_mul a
  have h₂ := h₁.fun_mul (derivative_affine v dv)
  have h₃ := h₂.fun_mul (derivative_affine w dw)
  have h₄ := h₃.fun_mul (derivative_affine z dz)
  simp only [zero_mul, add_zero] at h₄
  refine derivative_congr h₄ ?_
  ring

set_option maxHeartbeats 1000000 in
lemma derivative_quartic (A : Coeff N) (hA : TotallySymmetric A) (x v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => quartic A (fun i => x i + t * v i))
      (4 * fourForm A v x x x) 0 := by
  have hd :
      HasDerivAt (fun t : ℝ => quartic A (fun i => x i + t * v i))
        (∑ i, ∑ j, ∑ k, ∑ l,
          (A i j k l * v i * x j * x k * x l +
            A i j k l * x i * v j * x k * x l +
            A i j k l * x i * x j * v k * x l +
            A i j k l * x i * x j * x k * v l)) 0 := by
    unfold quartic
    apply derivative_sum
    intro i
    apply derivative_sum
    intro j
    apply derivative_sum
    intro k
    apply derivative_sum
    intro l
    exact derivative_fourTerm (A i j k l) (x i) (x j) (x k) (x l) (v i) (v j) (v k) (v l)
  have hslots :
      fourForm A v x x x + fourForm A x v x x + fourForm A x x v x + fourForm A x x x v =
        4 * fourForm A v x x x := by
    rw [fourForm_swap_last A hA x x x v, fourForm_swap_middle A hA x x v x,
      fourForm_swap_first A hA x v x x]
    ring
  rw [← hslots]
  simp only [Finset.sum_add_distrib] at hd
  exact hd

lemma derivative_penalty (r : ℝ) (x : Fin N → ℝ) (hx : normSq x = 1) (i : Fin N) :
    HasDerivAt (fun t : ℝ => r * normSq (fun j => x j + t * coordinate i j) ^ 2)
      (r * (4 * x i)) 0 := by
  have hd :
      HasDerivAt (fun t : ℝ => normSq (fun j => x j + t * coordinate i j))
        (∑ j, coordinate i j * (2 * x j)) 0 := by
    unfold normSq
    apply derivative_sum
    intro j
    simp only [pow_two]
    have h := derivative_affine (x j) (coordinate i j)
    have hprod := h.fun_mul h
    simp only [zero_mul, add_zero] at hprod
    refine derivative_congr hprod ?_
    ring
  rw [sum_coordinate_mul] at hd
  have hzero : normSq (fun j => x j + (0 : ℝ) * coordinate i j) = 1 := by
    simpa only [zero_mul, add_zero] using hx
  have hprod := (hd.fun_mul hd).const_mul r
  simp only [hzero, mul_one, one_mul] at hprod
  simp only [pow_two]
  refine derivative_congr hprod ?_
  ring

lemma eigenvalue_of_unit_min (A : Coeff N) (hA : TotallySymmetric A)
    (x : Fin N → ℝ) (hx : normSq x = 1)
    (hmin : ∀ z : Fin N → ℝ, normSq z = 1 → quartic A x ≤ quartic A z) :
    IsRealUnitEigenvalue A (quartic A x) := by
  refine ⟨x, hx, ?_⟩
  intro i
  change contraction A x i = quartic A x * x i
  let f : ℝ → ℝ := fun t =>
    quartic A (fun j => x j + t * coordinate i j) -
      quartic A x * normSq (fun j => x j + t * coordinate i j) ^ 2
  have hzero : f 0 = 0 := by simp [f, hx]
  have hlocal : IsLocalMin f 0 := by
    change ∀ᶠ t in nhds (0 : ℝ), f 0 ≤ f t
    apply Filter.Eventually.of_forall
    intro t
    rw [hzero]
    exact sub_nonneg.mpr (extend_unit_bound A (quartic A x) hmin
      (fun j => x j + t * coordinate i j))
  have hq := derivative_quartic A hA x (coordinate i)
  rw [fourForm_contract, sum_coordinate_mul] at hq
  have hd : HasDerivAt f (4 * contraction A x i - quartic A x * (4 * x i)) 0 :=
    hq.fun_sub (derivative_penalty (quartic A x) x hx i)
  have he := hlocal.hasDerivAt_eq_zero hd
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  calc
    4 * contraction A x i = quartic A x * (4 * x i) := sub_eq_zero.mp he
    _ = 4 * (quartic A x * x i) := by ring

end Mo17712Proof

open Mo17712Proof

theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx, he⟩
    rw [← quartic_eq_eigenvalue A r x hx he]
    exact nonneg_of_bounded A b hb x
  · intro h
    have hu : ∀ x : Fin N → ℝ, normSq x = 1 → 0 ≤ quartic A x := by
      intro x hx
      have hs : Set.Nonempty {z : Fin N → ℝ | normSq z = 1} := ⟨x, hx⟩
      obtain ⟨y, hy, hmin⟩ :=
        (compact_unit N).exists_isMinOn hs (continuous_quartic A).continuousOn
      have hle : ∀ z : Fin N → ℝ, normSq z = 1 → quartic A y ≤ quartic A z :=
        fun z hz => (isMinOn_iff.mp hmin) z hz
      exact (h (quartic A y) (eigenvalue_of_unit_min A hA y hy hle)).trans (hle x hx)
    refine ⟨0, fun x => ?_⟩
    simpa only [zero_mul] using extend_unit_bound A 0 hu x
