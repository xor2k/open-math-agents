import OMAStatements.S_mo_126796
open OMA.S_mo_126796
open Finset GridWalk
open scoped Matrix BigOperators

namespace OMAProof126796

lemma point_le {s t : Point} : s ≤ t ↔
    s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2 := Iff.rfl

lemma interior_le {s t : Point} (h : s ≤ t) (hs : interior s) : interior t := by
  obtain ⟨h₁,h₂,h₃⟩ := point_le.mp h
  exact ⟨lt_of_lt_of_le hs.1 h₁, lt_of_lt_of_le hs.2.1 h₂, lt_of_lt_of_le hs.2.2 h₃⟩

lemma height_le {s t : Point} (h : s ≤ t) : height s ≤ height t := by
  obtain ⟨h₁,h₂,h₃⟩ := point_le.mp h
  unfold height
  omega

lemma retreat_le (s : Point) (m : Move) : retreat s m ≤ s :=
  point_le.mpr ⟨Nat.sub_le .., Nat.sub_le .., Nat.sub_le ..⟩

lemma retreat_height (s : Point) (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  obtain ⟨i,j,k⟩ := s
  change 0 < i ∧ 0 < j ∧ 0 < k at hs
  obtain ⟨hi,hj,hk⟩ := hs
  cases m <;> simp [height, retreat, step] <;> omega

lemma interior_height (s : Point) (hs : interior s) : 0 < height s := by
  have := hs.1
  unfold height
  omega

lemma value_boundary (p : Point → Move → ℝ) (b : Point → ℝ) (n : ℕ) (s : Point)
    (hs : ¬interior s) : value p b n s = b s := by
  cases n <;> simp [value, hs]

lemma value_stable (p : Point → Move → ℝ) (b : Point → ℝ) (n : ℕ) :
    ∀ s, height s ≤ n → value p b (n+1) s = value p b n s := by
  induction n with
  | zero =>
    intro s hn
    have hs : ¬interior s := fun hs => by have := interior_height s hs; omega
    rw [value_boundary p b _ s hs, value_boundary p b _ s hs]
  | succ n ih =>
    intro s hn
    by_cases hs : interior s
    · simp only [value, if_pos hs]
      apply sum_congr rfl
      intro m _
      exact congrArg (p s m * ·) (ih (retreat s m) (by have := retreat_height s hs m; omega))
    · rw [value_boundary p b _ s hs, value_boundary p b _ s hs]

lemma value_saturated (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) (n : ℕ)
    (hn : height s ≤ n) : value p b n s = solution p b s := by
  induction n with
  | zero =>
    have he : height s = 0 := by omega
    simp [solution, he]
  | succ n ih =>
    by_cases h : height s ≤ n
    · rw [value_stable p b n s h, ih h]
    · have he : height s = n+1 := by omega
      simp [solution, he]

lemma solution_spec (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  refine ⟨fun s hs => value_boundary p b _ s hs, ?_⟩
  intro s hs
  change value p b (height s) s = _
  rw [← value_stable p b (height s) s le_rfl]
  simp only [value, if_pos hs]
  apply sum_congr rfl
  intro m _
  rw [value_saturated p b _ _ (le_of_lt (retreat_height s hs m))]

lemma endpoint_boundary (n : ℕ) :
    ∀ s (w : Fin n → Move), ¬interior s → endpoint n s w = s := by
  induction n with
  | zero => intro s w h; rfl
  | succ n ih =>
    intro s w h
    simpa [endpoint, next, h] using ih s (Fin.tail w) h

lemma endpoint_exits (n : ℕ) :
    ∀ s (w : Fin n → Move), height s ≤ n → ¬interior (endpoint n s w) := by
  induction n with
  | zero =>
    intro s w hn hs
    have := interior_height s hs
    omega
  | succ n ih =>
    intro s w hn
    by_cases hs : interior s
    · simpa [endpoint, next, hs] using
        ih (retreat s (w 0)) (Fin.tail w) (by have := retreat_height s hs (w 0); omega)
    · rwa [endpoint_boundary _ _ _ hs]

lemma boundary_mass (p : Point → Move → ℝ) (s : Point) (hs : ¬interior s) (n : ℕ) :
    (∑ w : Fin n → Move, weight p n s w) = 1 := by
  classical
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Move))
      (fun q => coefficient p s q.1 * weight p n s q.2)
      (fun w => weight p (n+1) s w) (by
        intro q
        simp [Fin.consEquiv, weight, next, hs])
    rw [← he, Fintype.sum_prod_type]
    simp_rw [← mul_sum, ih, mul_one]
    simp [coefficient, hs]

lemma walk_expand (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f)
    (n : ℕ) : ∀ s, height s ≤ n →
      f s = ∑ w : Fin n → Move, weight p n s w * b (endpoint n s w) := by
  classical
  induction n with
  | zero =>
    intro s hn
    have hs : ¬interior s := fun hs => by have := interior_height s hs; omega
    simpa [weight, endpoint] using hf.1 s hs
  | succ n ih =>
    intro s hn
    have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Move))
      (fun q => coefficient p s q.1 * (weight p n (next s q.1) q.2 *
        b (endpoint n (next s q.1) q.2)))
      (fun w => weight p (n+1) s w * b (endpoint (n+1) s w)) (by
        intro q
        simp [Fin.consEquiv, weight, endpoint, mul_assoc])
    rw [← he, Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    by_cases hs : interior s
    · simp only [coefficient, next, if_pos hs]
      rw [hf.2 s hs]
      apply sum_congr rfl
      intro m _
      rw [← ih _ (by have := retreat_height s hs m; omega)]
    · simp only [coefficient, next, if_neg hs, endpoint_boundary _ _ _ hs, ← sum_mul]
      simp [hf.1 s hs, boundary_mass p s hs n]

lemma normalized_weights (p : Point → Move → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) (n : ℕ) :
    ∀ s (w : Fin n → Move), 0 ≤ weight p n s w := by
  induction n with
  | zero => intro s w; simp [weight]
  | succ n ih =>
    intro s w
    rw [weight]
    apply mul_nonneg _ (ih _ _)
    by_cases hs : interior s
    · simpa [coefficient, hs] using hp s hs (w 0)
    · simp only [coefficient, if_neg hs]
      split <;> norm_num

lemma sum_hits (p : Point → Move → ℝ) (s : Point) (b : Point → ℝ) :
    (∑ z ∈ exits s, hit p s z * b z) =
      ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) := by
  classical
  simp only [hit, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single (endpoint (height s) s w)]
  · simp
  · intro z hz hne
    simp [Ne.symm hne]
  · intro h
    exact (h (mem_image_of_mem _ (mem_univ w))).elim

lemma exits_boundary (s z : Point) (hz : z ∈ exits s) : ¬interior z := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  exact endpoint_exits _ s w le_rfl

open GridMatrix

lemma cell_bounds {top : Point} (s : Cell top) : interior s.val ∧ s.val ≤ top := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp s.property
  obtain ⟨h₁,h₂,h₃⟩ := point_le.mp hl
  exact ⟨⟨h₁,h₂,h₃⟩,hu⟩

lemma retreat_cell {top : Point} (s : Cell top) (m : Move)
    (h : interior (retreat s.val m)) : retreat s.val m ∈ Icc (1,1,1) top :=
  mem_Icc.mpr ⟨point_le.mpr h, (retreat_le _ _).trans (cell_bounds s).2⟩

lemma transition_zero {top : Point} (p : Point → Move → ℝ) (s t : Cell top)
    (h : height s.val ≤ height t.val) : transition top p s t = 0 := by
  simp only [transition, Matrix.of_apply]
  apply sum_eq_zero
  intro m _
  have hm := retreat_height s.val (cell_bounds s).1 m
  have hn : retreat s.val m ≠ t.val := fun he => by rw [he] at hm; omega
  simp [hn]

lemma transition_pow_zero {top : Point} (p : Point → Move → ℝ) (n : ℕ) :
    ∀ s t : Cell top, height s.val < height t.val + n → (transition top p ^ n) s t = 0 := by
  classical
  induction n with
  | zero =>
    intro s t h
    have hn : s ≠ t := fun he => by subst t; omega
    simp [hn]
  | succ n ih =>
    intro s t h
    rw [pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro u _
    by_cases hu : height s.val ≤ height u.val
    · rw [transition_zero p s u hu, zero_mul]
    · rw [ih u t (by omega), mul_zero]

lemma matrix_formula (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f)
    (top : Point) :
    (fun u : Cell top => f u.val) = (1-transition top p)⁻¹ *ᵥ boundaryTerm top p b := by
  classical
  let T := transition top p
  let F : Cell top → ℝ := fun u => f u.val
  have hn : IsNilpotent T := by
    refine ⟨height top + 1, ?_⟩
    ext s t
    change (T ^ (height top + 1)) s t = 0
    exact transition_pow_zero p _ s t (by have := height_le (cell_bounds s).2; omega)
  have he (s : Cell top) : F s = (T *ᵥ F) s + boundaryTerm top p b s := by
    change f s.val = _ + _
    rw [hf.2 s.val (cell_bounds s).1]
    simp only [T, Matrix.mulVec, dotProduct, transition, Matrix.of_apply, boundaryTerm, sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases h : interior (retreat s.val m)
    · let u : Cell top := ⟨retreat s.val m, retreat_cell s m h⟩
      rw [sum_eq_single u]
      · simp [h, u, F]
      · intro t _ hne
        have hne' : retreat s.val m ≠ t.val :=
          fun e => hne (Subtype.ext e.symm)
        simp [hne']
      · simp
    · have hne (t : Cell top) : retreat s.val m ≠ t.val :=
        fun e => h (e ▸ (cell_bounds t).1)
      simp [h, hne, hf.1 _ h]
  have he' : (1-T) *ᵥ F = boundaryTerm top p b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext s
    exact sub_eq_of_eq_add (by simpa [add_comm] using he s)
  change F = (1-T)⁻¹ *ᵥ _
  rw [← he', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hn.isUnit_one_sub), Matrix.one_mulVec]

open GridGreen in
lemma coefficient_multinomial (p : Move → ℝ) (j : ℕ) (d : Point) :
    (stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if displacement k = d then GridGreen.weight p k else 0 := by
  classical
  unfold stepPolynomial
  rw [sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro k _
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single,
    zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    displacement, GridGreen.weight]
  split <;> rename_i hh
  · exact (if_pos hh).symm
  · exact (if_neg hh).symm

lemma height_add (s t : Point) : height (s+t) = height s + height t := by
  simp only [height, Prod.fst_add, Prod.snd_add]
  omega

lemma height_nsmul (n : ℕ) (s : Point) : height (n • s) = n * height s := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [succ_nsmul, height_add, ih, Nat.succ_mul]

lemma height_displacement (k : Move → ℕ) :
    (∑ m, k m) ≤ height (GridGreen.displacement k) := by
  let H : Point →+ ℕ := { toFun := height, map_zero' := rfl, map_add' := height_add }
  change _ ≤ H (∑ m, k m • step m)
  rw [map_sum]
  apply sum_le_sum
  intro m _
  change k m ≤ height (k m • step m)
  rw [height_nsmul]
  exact Nat.le_mul_of_pos_right _ (by cases m <;> decide)

lemma coeff_above (p : Move → ℝ) (n : ℕ) (d : Point) (h : height d < n) :
    (GridGreen.stepPolynomial p ^ n).coeff d = 0 := by
  rw [coefficient_multinomial]
  apply sum_eq_zero
  intro k hk
  have hk' := (mem_piAntidiag.mp hk).1
  have hd := height_displacement k
  rw [hk'] at hd
  have hn : GridGreen.displacement k ≠ d := fun he => by rw [he] at hd; omega
  simp [hn]

open GridGreen

lemma point_sub_sub (s d e : Point) : s-d-e = s-(d+e) := by
  obtain ⟨i,j,k⟩ := s
  obtain ⟨a,b,c⟩ := d
  obtain ⟨x,y,z⟩ := e
  exact congrArg₂ Prod.mk (Nat.sub_sub i a x)
    (congrArg₂ Prod.mk (Nat.sub_sub j b y) (Nat.sub_sub k c z))

lemma point_sub_le (s d : Point) : s-d ≤ s :=
  point_le.mpr ⟨Nat.sub_le .., Nat.sub_le .., Nat.sub_le ..⟩

lemma le_of_interior_sub {s d : Point} (h : interior (s-d)) : d ≤ s := by
  have h₁ : 0 < s.1 - d.1 := h.1
  have h₂ : 0 < s.2.1 - d.2.1 := h.2.1
  have h₃ : 0 < s.2.2 - d.2.2 := h.2.2
  exact point_le.mpr ⟨by omega, by omega, by omega⟩

noncomputable def polyEval (g : Point → ℝ) (s : Point) : (Point →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun d => LinearMap.lsmul ℝ ℝ (g (s-d)))

lemma polyEval_single (g : Point → ℝ) (s d : Point) (r : ℝ) :
    polyEval g s (AddMonoidAlgebra.single d r).coeff = r * g (s-d) := by
  rw [polyEval, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  change g (s-d) * r = _
  exact mul_comm _ _

lemma polyEval_sum (g : Point → ℝ) (hg : ∀ s, ¬interior s → g s = 0)
    (s : Point) (A : Polynomial) :
    polyEval g s A.coeff = ∑ d ∈ Iic s, A.coeff d * g (s-d) := by
  classical
  rw [polyEval, Finsupp.lsum_apply]
  change A.coeff.sum (fun d r => g (s-d) * r) = _
  have h : (fun (d : Point) (r : ℝ) => g (s-d) * r) = fun d r => r * g (s-d) := by
    funext d r
    exact mul_comm _ _
  rw [h]
  let S := A.coeff.support ∪ Iic s
  rw [A.coeff.sum_of_support_subset (s := S) Finset.subset_union_left _ (by simp)]
  symm
  apply sum_subset Finset.subset_union_right
  intro d hd hn
  rw [hg _ (fun h => hn (mem_Iic.mpr (le_of_interior_sub h))), mul_zero]

lemma eval_shift (g : Point → ℝ) (s d : Point) (r : ℝ) (A : Polynomial) :
    polyEval g s (AddMonoidAlgebra.single d r * A).coeff =
      r * polyEval g (s-d) A.coeff := by
  classical
  induction A using AddMonoidAlgebra.induction_on with
  | of e =>
    change polyEval g s (AddMonoidAlgebra.single d r * AddMonoidAlgebra.single e 1).coeff =
      r * polyEval g (s-d) (AddMonoidAlgebra.single e 1).coeff
    rw [AddMonoidAlgebra.single_mul_single, polyEval_single, polyEval_single, point_sub_sub, mul_one, one_mul]
  | add A B hA hB =>
    simp [mul_add, AddMonoidAlgebra.coeff_add, hA, hB]
  | smul a A ih =>
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, map_smul, ih,
      AddMonoidAlgebra.coeff_smul, map_smul]
    simp [smul_eq_mul, mul_left_comm]

lemma eval_step (p : Move → ℝ) (g : Point → ℝ) (s : Point) (n : ℕ) :
    polyEval g s (stepPolynomial p ^ (n+1)).coeff =
      ∑ m, p m * polyEval g (retreat s m) (stepPolynomial p ^ n).coeff := by
  rw [pow_succ', stepPolynomial, sum_mul, AddMonoidAlgebra.coeff_sum, map_sum]
  apply sum_congr rfl
  intro m _
  exact eval_shift g s (step m) (p m) _

lemma last_boundary (p : Move → ℝ) (b : Point → ℝ) (s : Point) (hs : ¬interior s) :
    lastStep p b s = 0 := by simp [lastStep, hs]

lemma green_partial (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f)
    (N : ℕ) : ∀ s, height s ≤ N →
      (if interior s then f s else 0) =
        ∑ j ∈ range (N+1), polyEval (lastStep p b) s (stepPolynomial p ^ j).coeff := by
  have hbase (s : Point) :
      polyEval (lastStep p b) s (stepPolynomial p ^ 0).coeff = lastStep p b s := by
    rw [pow_zero, AddMonoidAlgebra.one_def, polyEval_single, one_mul]
    rfl
  have hb (s : Point) (hs : ¬interior s) (n : ℕ) :
      polyEval (lastStep p b) s (stepPolynomial p ^ n).coeff = 0 := by
    rw [polyEval_sum _ (last_boundary p b)]
    apply sum_eq_zero
    intro d _
    rw [last_boundary p b _ (fun h => hs (interior_le (point_sub_le s d) h)), mul_zero]
  induction N with
  | zero =>
    intro s hn
    have hs : ¬interior s := fun hs => by have := interior_height s hs; omega
    simp [hs, hb s hs]
  | succ N ih =>
    intro s hn
    by_cases hs : interior s
    · rw [if_pos hs, sum_range_succ', hbase]
      simp_rw [eval_step]
      rw [sum_comm]
      simp_rw [← mul_sum]
      have hret (m : Move) := ih (retreat s m) (by have := retreat_height s hs m; omega)
      simp_rw [← hret]
      rw [hf.2 s hs]
      simp only [lastStep, if_pos hs]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      by_cases hm : interior (retreat s m)
      · simp [hm]
      · simp [hm, hf.1 _ hm]
    · simp [hs, hb s hs]

lemma green_formula (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f)
    (s : Point) (hs : interior s) :
    f s = ∑ d ∈ Iic s, green p d * lastStep p b (s-d) := by
  have h := green_partial p b f hf (height s) s le_rfl
  rw [if_pos hs] at h
  rw [h]
  simp_rw [polyEval_sum _ (last_boundary p b)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [green, ← sum_mul]
  congr 1
  symm
  apply sum_subset
  · intro j hj
    have hh := height_le (mem_Iic.mp hd)
    simp only [mem_range] at hj ⊢
    omega
  · intro j _ hj
    exact coeff_above p j d (by simp only [mem_range] at hj; omega)

lemma probability_bounds (p : Point → Move → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (hsum : ∀ s, interior s → ∑ m, p s m = 1) (s : Point) :
    (∀ z, 0 ≤ hit p s z) ∧ (∑ z ∈ exits s, hit p s z) = 1 ∧
    (∀ z ∈ exits s, ¬interior z) ∧
    ∀ b : Point → ℝ, (∀ z, ¬interior z → 0 ≤ b z ∧ b z ≤ 1) →
      0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  classical
  have hn (z : Point) : 0 ≤ hit p s z := by
    unfold hit
    apply sum_nonneg
    intro w _
    split
    · exact normalized_weights p hp _ _ _
    · exact le_rfl
  have hc : IsSolution p (fun _ => 1) (fun _ => 1) :=
    ⟨fun _ _ => rfl, fun t ht => by simpa using (hsum t ht).symm⟩
  have hm : (∑ z ∈ exits s, hit p s z) = 1 := by
    have h := (sum_hits p s (fun _ => 1)).trans
      (walk_expand p _ _ hc (height s) s le_rfl).symm
    simpa using h
  refine ⟨hn, hm, exits_boundary s, ?_⟩
  intro b hb
  rw [walk_expand p b _ (solution_spec p b) (height s) s le_rfl, ← sum_hits]
  refine ⟨sum_nonneg (fun z hz => mul_nonneg (hn z) (hb z (exits_boundary s z hz)).1), ?_⟩
  calc
    _ ≤ ∑ z ∈ exits s, hit p s z := by
      apply sum_le_sum
      intro z hz
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hb z (exits_boundary s z hz)).2 (hn z)
    _ = 1 := hm

open GridAffine

lemma affine_slope_zero (d a : ℝ)
    (h : ∀ n : ℕ, 0 ≤ d + a * ((n+1 : ℕ) : ℝ) ∧ d + a * ((n+1 : ℕ) : ℝ) ≤ 1) :
    a = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · obtain ⟨n, hn⟩ := exists_nat_gt (d / (-a))
    have hlt : d < (n : ℝ) * (-a) := (div_lt_iff₀ (neg_pos.mpr ha)).mp hn
    have hh := (h n).1
    push_cast at hh
    nlinarith
  · exact ha
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1-d) / a)
    have hlt : 1-d < (n : ℝ) * a := (div_lt_iff₀ ha).mp hn
    have hh := (h n).2
    push_cast at hh
    nlinarith

lemma affine_constant (c : ℝ) (a : ℝ × ℝ × ℝ)
    (h : ∀ s, interior s → 0 ≤ affine c a s ∧ affine c a s ≤ 1) :
    a = (0,0,0) := by
  obtain ⟨x,y,z⟩ := a
  have hx : x = 0 := by
    apply affine_slope_zero (c+y+z)
    intro n
    have hn := h (n+1,1,1) ⟨Nat.succ_pos _, Nat.one_pos, Nat.one_pos⟩
    simpa only [affine, Nat.cast_one, mul_one, add_assoc, add_left_comm, add_comm] using hn
  have hy : y = 0 := by
    apply affine_slope_zero (c+x+z)
    intro n
    have hn := h (1,n+1,1) ⟨Nat.one_pos, Nat.succ_pos _, Nat.one_pos⟩
    simpa only [affine, Nat.cast_one, mul_one, add_assoc, add_left_comm, add_comm] using hn
  have hz : z = 0 := by
    apply affine_slope_zero (c+x+y)
    intro n
    have hn := h (1,1,n+1) ⟨Nat.one_pos, Nat.one_pos, Nat.succ_pos _⟩
    simpa only [affine, Nat.cast_one, mul_one, add_assoc, add_left_comm, add_comm] using hn
  simp [hx,hy,hz]

lemma coordinate_extrema (a : ℝ) {n t : ℕ} (hn : 1 ≤ n) (ht : n ≤ t) :
    ∃ u v : ℕ, (u = 1 ∨ u = t) ∧ (v = 1 ∨ v = t) ∧
      a*u ≤ a*n ∧ a*n ≤ a*v := by
  have h₁ : (↑(1 : ℕ) : ℝ) ≤ ↑n := Nat.cast_le.mpr hn
  have h₂ : (↑n : ℝ) ≤ ↑t := Nat.cast_le.mpr ht
  by_cases ha : 0 ≤ a
  · exact ⟨1,t,Or.inl rfl,Or.inr rfl,
      mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ ha⟩
  · exact ⟨t,1,Or.inr rfl,Or.inl rfl,
      mul_le_mul_of_nonpos_left h₂ (le_of_not_ge ha),
      mul_le_mul_of_nonpos_left h₁ (le_of_not_ge ha)⟩

lemma corner_bounds (top : Point) (ht : interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, inBox top s → l ≤ affine c a s ∧ affine c a s ≤ h) ↔
    (∀ s, corner top s → l ≤ affine c a s ∧ affine c a s ≤ h) := by
  constructor
  · intro hb s hs
    apply hb
    obtain ⟨h₁,h₂,h₃⟩ := hs
    obtain ⟨ht₁,ht₂,ht₃⟩ := ht
    exact ⟨⟨by rcases h₁ with e|e <;> omega, by rcases h₂ with e|e <;> omega,
      by rcases h₃ with e|e <;> omega⟩,
      by rcases h₁ with e|e <;> omega, by rcases h₂ with e|e <;> omega,
      by rcases h₃ with e|e <;> omega⟩
  · intro hc s hs
    obtain ⟨⟨hs₁,hs₂,hs₃⟩,ht₁,ht₂,ht₃⟩ := hs
    obtain ⟨u₁,v₁,hu₁,hv₁,hl₁,hh₁⟩ := coordinate_extrema a.1 hs₁ ht₁
    obtain ⟨u₂,v₂,hu₂,hv₂,hl₂,hh₂⟩ := coordinate_extrema a.2.1 hs₂ ht₂
    obtain ⟨u₃,v₃,hu₃,hv₃,hl₃,hh₃⟩ := coordinate_extrema a.2.2 hs₃ ht₃
    have hl := (hc (u₁,u₂,u₃) ⟨hu₁,hu₂,hu₃⟩).1
    have hh := (hc (v₁,v₂,v₃) ⟨hv₁,hv₂,hv₃⟩).2
    simp only [affine] at hl hh ⊢
    constructor <;> linarith

end OMAProof126796

open OMAProof126796

theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  classical
  refine ⟨?_, ?_, probability_bounds, green_formula, coefficient_multinomial,
    affine_constant, corner_bounds⟩
  · intro p b
    refine ⟨GridWalk.solution p b, solution_spec p b, ?_⟩
    intro f hf
    funext s
    exact (walk_expand p b f hf (height s) s le_rfl).trans
      (walk_expand p b _ (solution_spec p b) (height s) s le_rfl).symm
  · intro p b f hf s
    have h := walk_expand p b f hf (height s) s le_rfl
    exact ⟨h, h.trans (sum_hits p s b).symm, matrix_formula p b f hf s⟩
