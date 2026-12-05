import OMAStatements.S_mo_297084
open OMA.S_mo_297084
open Finset
open scoped Matrix

namespace OMA297084

def row {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (r : ι) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (A r i : ℝ) * x i

lemma row_add_mul {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (r : ι)
    (x v : Fin n → ℝ) (t : ℝ) :
    row A r (fun i => x i + t * v i) = row A r x + t * row A r v := by
  unfold row
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma row_mul {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (r : ι)
    (v : Fin n → ℝ) (t : ℝ) :
    row A r (fun i => t * v i) = t * row A r v := by
  simpa [row] using row_add_mul A r (fun _ => 0) v t

lemma poly_closed {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (b : ι → ℤ) :
    IsClosed (realPoints A b) := by
  have h : realPoints A b = ⋂ r, {x : Fin n → ℝ | row A r x ≤ (b r : ℝ)} := by
    ext x; simp [realPoints, row]
  rw [h]
  exact isClosed_iInter fun r => isClosed_le (by unfold row; fun_prop) continuous_const

lemma poly_compact {n : ℕ} {ι : Type*} (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (R : ℝ) (hR : ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) :
    IsCompact (realPoints A b) := by
  refine (isCompact_Icc (a := fun _ : Fin n => -R) (b := fun _ => R)).of_isClosed_subset (poly_closed A b) ?_
  intro x hx
  exact ⟨fun j => (abs_le.mp (hR x hx j)).1, fun j => (abs_le.mp (hR x hx j)).2⟩

lemma small_step {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t ≤ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht, hts⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    refine ⟨min t (a i), lt_min ht (ha i (mem_insert_self _ _)), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hts j hj)

lemma vertex {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (hC : IsCompact (realPoints A b)) (x : Fin n → ℝ) (hx : x ∈ realPoints A b)
    (j : Fin n) (c : ℝ) :
    ∃ y ∈ realPoints A b, c * x j ≤ c * y j ∧
      ∀ v : Fin n → ℝ, (∀ r, row A r y = (b r : ℝ) → row A r v = 0) → v = 0 := by
  classical
  let f : (Fin n → ℝ) → ℝ := fun z => c * z j
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn ⟨x, hx⟩ hf.continuousOn
  let S := realPoints A b ∩ {z | f z = f p}
  have hS : IsCompact S := hC.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y, hy⟩ := hS.extremePoints_nonempty (show S.Nonempty from ⟨p, hp, rfl⟩)
  have hyS := (mem_extremePoints.mp hy).1
  refine ⟨y, hyS.1, ?_, ?_⟩
  · change f x ≤ f y
    rw [hyS.2]
    exact hmax hx
  intro v hv
  have hyP : ∀ r, row A r y ≤ (b r : ℝ) := fun r => hyS.1 r
  let s := univ.filter (fun r => row A r y < (b r : ℝ))
  obtain ⟨t, ht, hts⟩ := small_step s
    (fun r => ((b r : ℝ) - row A r y) / (|row A r v| + 1)) (by
      intro r hr
      have hh := (mem_filter.mp hr).2
      exact div_pos (sub_pos.mpr hh) (by positivity))
  let p₁ : Fin n → ℝ := fun i => y i + t * v i
  let p₂ : Fin n → ℝ := fun i => y i + (-t) * v i
  have feasible (u : ℝ) (hu : |u| ≤ t) : (fun i => y i + u * v i) ∈ realPoints A b := by
    intro r
    change row A r (fun i => y i + u * v i) ≤ _
    rw [row_add_mul]
    by_cases hr : row A r y = (b r : ℝ)
    · rw [hv r hr, mul_zero, add_zero, hr]
    · have hlt := lt_of_le_of_ne (hyP r) hr
      have hh := (le_div_iff₀ (show 0 < |row A r v| + 1 by positivity)).mp
        (hts r (mem_filter.mpr ⟨mem_univ _, hlt⟩))
      have hh' := mul_le_mul_of_nonneg_right hu (abs_nonneg (row A r v))
      have hh'' := le_abs_self (u * row A r v)
      rw [abs_mul] at hh''
      linarith
  have h₁ : p₁ ∈ realPoints A b := feasible t (by rw [abs_of_pos ht])
  have h₂ : p₂ ∈ realPoints A b := feasible (-t) (by rw [abs_neg, abs_of_pos ht])
  have mid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = y := by
    funext i
    change 1 / 2 * p₁ i + 1 / 2 * p₂ i = y i
    dsimp [p₁, p₂]
    ring
  have hfmid : (f p₁ + f p₂) / 2 = f y := by
    dsimp [f, p₁, p₂]
    ring
  have hym : f y = f p := hyS.2
  have hp₁ : p₁ ∈ S := ⟨h₁, by
    change f _ = f p
    have h₁' : f p₁ ≤ f p := hmax h₁
    have h₂' : f p₂ ≤ f p := hmax h₂
    linarith⟩
  have hp₂ : p₂ ∈ S := ⟨h₂, by
    change f _ = f p
    have h₁' : f p₁ ≤ f p := hmax h₁
    have h₂' : f p₂ ≤ f p := hmax h₂
    linarith⟩
  have hseg : y ∈ openSegment ℝ p₁ p₂ :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, mid⟩
  have he := (mem_extremePoints.mp hy).2 p₁ hp₁ p₂ hp₂ hseg
  funext i
  have hi := congrFun he.1 i
  change y i + t * v i = y i at hi
  exact (mul_eq_zero.mp (by linarith : t * v i = 0)).resolve_left ht.ne'

lemma det_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (K : ℕ)
    (hK : ∀ i j, |M i j| ≤ (K : ℤ)) : |M.det| ≤ ((n*K : ℕ) : ℤ)^n := by
  classical
  rw [Matrix.det_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (K : ℤ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        exact Equiv.Perm.sign_abs σ
      change |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i| ≤ _
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      simpa using (Finset.prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
        abs_nonneg (M (σ i) i)) (fun i _ => hK (σ i) i))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.cast_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity)

lemma integral_vertex {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Fin n → ℤ)
    (b : ι → ℤ) (K : ℕ) (hA : ∀ r i, |A r i| ≤ (K : ℤ)) (hb : ∀ r, |b r| ≤ (K : ℤ))
    (y : Fin n → ℝ)
    (hy : ∀ v : Fin n → ℝ, (∀ r, row A r y = (b r : ℝ) → row A r v = 0) → v = 0) :
    ∃ (d : ℤ) (z : Fin n → ℤ), d ≠ 0 ∧ (∀ i, (z i : ℝ) = (d : ℝ) * y i) ∧
      ∀ i, |z i| ≤ ((n*K : ℕ) : ℤ)^n := by
  classical
  let T := {r : ι // row A r y = (b r : ℝ)}
  let M : Matrix T (Fin n) ℝ := fun r i => A r.1 i
  have hzero (v : Fin n → ℝ) (hv : M.mulVec v = 0) : v = 0 := by
    apply hy
    intro r hr
    exact congrFun hv (⟨r, hr⟩ : T)
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have hh : M.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    exact sub_eq_zero.mp (hzero _ hh)
  have hrank : M.rank = n := by
    have hli := Matrix.mulVec_injective_iff.mp hinj
    have h := LinearIndependent.rank_matrix (M := Mᵀ) hli
    simpa [Matrix.rank_transpose] using h
  obtain ⟨S, hsub, hspan, hind⟩ := exists_linearIndependent ℝ (Set.range M.row)
  letI : Fintype S := ((Set.finite_range M.row).subset hsub).fintype
  have hcard : Fintype.card S = n := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.span hind), Subtype.range_val, hspan,
      ← Matrix.rank_eq_finrank_span_row, hrank]
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hcard])
  let r : Fin n → T := fun i => Classical.choose (hsub (e i).2)
  have hr (i : Fin n) : M.row (r i) = (e i).1 := Classical.choose_spec (hsub (e i).2)
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A (r i).1 j
  let w : Fin n → ℤ := fun i => b (r i).1
  let B' : Matrix (Fin n) (Fin n) ℝ := B.map (Int.castRingHom ℝ)
  have hli : LinearIndependent ℝ B'.row := by
    have heq : B'.row = Subtype.val ∘ e := funext hr
    rw [heq]
    exact hind.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp hli
  have hdet : (B.det : ℝ) = B'.det := (Int.castRingHom ℝ).map_det B
  have hd : B.det ≠ 0 := by
    intro hh
    apply (hunit.map Matrix.detMonoidHom).ne_zero
    change B'.det = 0
    rw [← hdet, hh, Int.cast_zero]
  let z := B.cramer w
  refine ⟨B.det, z, hd, ?_, ?_⟩
  · have hB : B'.mulVec y = fun i => (w i : ℝ) := by
      funext i
      exact (r i).2
    have hz : B'.mulVec (fun i => (z i : ℝ)) = fun i => (B.det : ℝ) * (w i : ℝ) := by
      funext i
      have hh := congrFun (Matrix.mulVec_cramer B w) i
      change (∑ j, B i j * z j) = B.det * w i at hh
      change (∑ j, (B i j : ℝ) * (z j : ℝ)) = _
      exact_mod_cast hh
    have hBij : Function.Injective B'.mulVec := by
      apply Matrix.mulVec_injective_iff.mpr
      exact Matrix.linearIndependent_cols_iff_isUnit.mpr hunit
    have he : (fun i => (z i : ℝ)) = fun i => (B.det : ℝ) * y i := by
      apply hBij
      rw [hz]
      funext i
      change _ = row (fun j k => B j k) i (fun j => (B.det : ℝ) * y j)
      rw [row_mul]
      exact congrArg ((B.det : ℝ) * ·) (congrFun hB i).symm
    exact congrFun he
  · intro i
    change |B.cramer w i| ≤ _
    rw [Matrix.cramer_apply]
    apply det_bound
    intro j k
    by_cases h : k = i
    · subst k
      simpa [w] using hb (r j).1
    · have hcol : B.updateCol i w j k = B j k := by
        first
        | exact Matrix.updateCol_ne h
        | exact Matrix.updateCol_ne (Ne.symm h)
        | simp [Matrix.updateCol, h, Ne.symm h, Function.update_of_ne]
      rw [hcol]
      exact hA (r j).1 k

lemma interval_mem (R : ℕ) (z : ℤ) : z ∈ interval R ↔ |z| ≤ (R : ℤ) := by
  classical
  simp only [interval, Finset.mem_image, Finset.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨(z + R).toNat, ?_, ?_⟩ <;> omega

lemma cube_mem {n R : ℕ} {x : Fin n → ℤ} :
    x ∈ cube n R ↔ ∀ i, |x i| ≤ (R : ℤ) := by
  simp [cube, Fintype.mem_piFinset, interval_mem]

lemma bounded_of_no_real {m n H : ℕ} (A : Fin m → Fin n → ℤ)
    (h : ∀ v : Fin n → ℝ, (∀ r, row A r v ≤ 0) → v = 0) :
    ∃ R : ℝ, ∀ x ∈ realPoints A (fun _ => (H : ℤ)), ∀ j, |x j| ≤ R := by
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  by_cases hs : S.Nonempty
  · let f : (Fin n → ℝ) → ℝ := fun x => ∑ r : Fin m, max (row A r x) 0
    have hc : Continuous f := by unfold f row; fun_prop
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere _ _ : IsCompact S).exists_isMinOn hs hc.continuousOn
    have hp : 0 < f y := by
      by_contra! hh
      have hy0 := h y fun r => by
        have hle : max (row A r y) 0 ≤ f y :=
          Finset.single_le_sum (f := fun r => max (row A r y) 0)
            (fun i _ => le_max_right _ _) (mem_univ r)
        exact (le_max_left _ _).trans (hle.trans hh)
      simpa [S, hy0] using hy
    refine ⟨(m : ℝ) * H / f y, ?_⟩
    intro x hx j
    by_cases h0 : x = 0
    · simp [h0]
      positivity
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr h0
    let u : Fin n → ℝ := ‖x‖⁻¹ • x
    have hu : u ∈ S := by
      change dist u 0 = 1
      rw [dist_zero_right, show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    have hfu : f u ≤ (m : ℝ) * (H / ‖x‖) := by
      unfold f
      calc
        _ ≤ ∑ _r : Fin m, ((H : ℝ) / ‖x‖) := by
          apply Finset.sum_le_sum
          intro r _
          apply max_le
          · change row A r (fun i => ‖x‖⁻¹ * x i) ≤ _
            rw [row_mul, inv_mul_eq_div]
            apply div_le_div_of_nonneg_right _ hnorm.le
            exact_mod_cast (hx r)
          · positivity
        _ = _ := by simp
    have hineq : f y * ‖x‖ ≤ (m : ℝ) * H := by
      have hh : f y ≤ ((m : ℝ) * H) / ‖x‖ := (hmin hu).trans (by simpa [mul_div_assoc] using hfu)
      exact (le_div_iff₀ hnorm).mp hh
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j : |x j| ≤ ‖x‖).trans
      ((le_div_iff₀ hp).mpr (by simpa [mul_comm] using hineq))
  · refine ⟨0, ?_⟩
    intro x hx j
    have hz : x = 0 := by
      by_contra h0
      have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr h0
      apply hs
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      change dist (‖x‖⁻¹ • x) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    simp [hz]

lemma step_bound {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Fin n → ℤ)
    (b : ι → ℤ) (H : ℕ) (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (hb : ∀ r, |b r| ≤ (H : ℤ))
    (hC : IsCompact (realPoints A b)) (x : Fin n → ℝ) (hx : x ∈ realPoints A b) (j : Fin n) :
    |x j| ≤ (((n*H : ℕ) : ℤ) : ℝ)^n := by
  let c : ℝ := if 0 ≤ x j then 1 else -1
  have hc : c * x j = |x j| := by
    by_cases h : 0 ≤ x j <;> simp [c, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  obtain ⟨y, hy, hxy, hv⟩ := vertex A b hC x hx j c
  obtain ⟨d, z, hd, hz, hzb⟩ := integral_vertex A b H hA hb y hv
  have hd' : (1 : ℝ) ≤ |(d : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |d| by have := abs_pos.mpr hd; omega)
  have hyb : |y j| ≤ (((n*H : ℕ) : ℤ) : ℝ)^n := by
    have hh : |(z j : ℝ)| ≤ (((n*H : ℕ) : ℤ) : ℝ)^n := by exact_mod_cast hzb j
    rw [hz, abs_mul] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) hd').trans hh
  rw [hc] at hxy
  exact hxy.trans ((show c * y j ≤ |y j| by
    by_cases h : 0 ≤ x j
    · simpa [c, h] using le_abs_self (y j)
    · simpa [c, h] using neg_le_abs (y j)).trans hyb)

lemma int_in_cube {m n H : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)
    (ha : ∀ r i, |A r i| ≤ (H : ℤ)) (hb : ∀ r, |b r| ≤ (H : ℤ))
    (hC : IsCompact (realPoints A b)) {x : Fin n → ℤ} (hx : x ∈ points A b) :
    x ∈ cube n ((H+1)*(n*H+2)^n) := by
  apply cube_mem.mpr
  intro j
  have hr : (fun i => (x i : ℝ)) ∈ realPoints A b := by
    intro r
    change (∑ i, (A r i : ℝ) * (x i : ℝ)) ≤ _
    exact_mod_cast hx r
  have hh : |x j| ≤ ((n*H : ℕ) : ℤ)^n := by
    exact_mod_cast step_bound A b H ha hb hC _ hr j
  exact hh.trans (by
    exact_mod_cast (calc
      (n*H)^n ≤ (n*H+2)^n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (H+1)*(n*H+2)^n := by
        simpa using Nat.mul_le_mul_right ((n*H+2)^n) (show 1 ≤ H+1 by omega)))

def unitRow {n : ℕ} (j i : Fin n) : ℤ := if i = j then 1 else 0

def boxA {m n : ℕ} (A : Fin m → Fin n → ℤ) :
    Fin m ⊕ (Bool × Fin n) → Fin n → ℤ
  | Sum.inl r => A r
  | Sum.inr (s,j) => fun i => if s then unitRow j i else -unitRow j i

def boxB {m n : ℕ} : Fin m ⊕ (Bool × Fin n) → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

lemma row_unit {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    (∑ i, (unitRow j i : ℝ) * x i) = x j := by
  simp [unitRow, apply_ite]

lemma box_mem {m n : ℕ} {A : Fin m → Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ realPoints (boxA A) boxB ↔ (∀ r, row A r x ≤ 0) ∧ (∀ j, |x j| ≤ 1) := by
  constructor
  · intro hx
    refine ⟨fun r => by simpa [boxA, boxB, row] using hx (Sum.inl r), fun j => abs_le.mpr ⟨?_, ?_⟩⟩
    · have h := hx (Sum.inr (false,j))
      simp only [boxA, boxB, Bool.false_eq_true, if_false, Int.cast_one] at h
      simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, row_unit] at h
      linarith
    · simpa [boxA, boxB, row_unit] using hx (Sum.inr (true,j))
  · rintro ⟨hx, hbox⟩ (r | ⟨s,j⟩)
    · simpa [boxA, boxB, row] using hx r
    · cases s
      · simp only [boxA, boxB, Bool.false_eq_true, if_false, Int.cast_one]
        simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, row_unit]
        linarith [(abs_le.mp (hbox j)).1]
      · simpa [boxA, boxB, row_unit] using (abs_le.mp (hbox j)).2

lemma no_real_of_empty {m n H : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ))
    (he : directions A ((4*(n*H+1))^n) = ∅) :
    ∀ v : Fin n → ℝ, (∀ r, row A r v ≤ 0) → v = 0 := by
  classical
  intro v hv
  by_contra hn
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let R := (4*(n*H+1))^n
  have no (z : Fin n → ℤ) (hz : z ≠ 0) (hbox : ∀ i, |z i| ≤ (R : ℤ))
      (hr : ∀ r, ∑ i, A r i * z i ≤ 0) : False := by
    have hh : z ∈ directions A R := Finset.mem_filter.mpr ⟨cube_mem.mpr hbox, hz, hr⟩
    exact Finset.notMem_empty z (he ▸ hh)
  by_cases hH : H = 0
  · apply no (unitRow j)
    · intro h
      have hh := congrFun h j
      simp [unitRow] at hh
    · intro i
      have hR : 1 ≤ R := by exact Nat.one_le_pow _ _ (by omega)
      have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
      by_cases hi : i = j <;> simp [unitRow, hi, hR']
    · intro r
      have hzero (i) : A r i = 0 := by have hh := hA r i; simp [hH] at hh; exact hh
      simp [hzero]
  have hH' : (1 : ℤ) ≤ H := by omega
  let t : ℝ := (1 + ‖v‖)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let x : Fin n → ℝ := fun i => t * v i
  have hx : x ∈ realPoints (boxA A) boxB := by
    apply box_mem.mpr
    refine ⟨fun r => ?_, fun i => ?_⟩
    · change row A r (fun i => t * v i) ≤ 0
      rw [row_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (hv r)
    · have hh : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
      change |t * v i| ≤ 1
      rw [abs_mul, abs_of_pos ht]
      change (1 + ‖v‖)⁻¹ * |v i| ≤ 1
      rw [inv_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
  have hc : IsCompact (realPoints (boxA A) (boxB (m := m) (n := n))) :=
    poly_compact _ _ 1 (fun _ hx => (box_mem.mp hx).2)
  let c : ℝ := if 0 < x j then 1 else -1
  have hxj : x j ≠ 0 := mul_ne_zero ht.ne' hj
  have hcx : 0 < c * x j := by
    by_cases h : 0 < x j
    · simpa [c, h] using h
    · have hh : x j < 0 := lt_of_le_of_ne (le_of_not_gt h) hxj
      simpa [c, h] using neg_pos.mpr hh
  obtain ⟨y, hy, hxy, hvy⟩ := vertex _ _ hc x hx j c
  have hA' (r) (i) : |boxA A r i| ≤ (H : ℤ) := by
    rcases r with r | ⟨s,j⟩
    · exact hA r i
    · cases s <;> by_cases hi : i = j <;> simp [boxA, unitRow, hi, hH']
  have hb' (r : Fin m ⊕ (Bool × Fin n)) : |boxB r| ≤ (H : ℤ) := by
    cases r <;> simp [boxB, hH']
  obtain ⟨d, z, hd, hz, hzb⟩ := integral_vertex _ _ H hA' hb' y hvy
  let a : ℤ := if 0 < d then 1 else -1
  have ha : |a| = 1 := by by_cases h : 0 < d <;> simp [a, h]
  have had : 0 < (a : ℝ) * (d : ℝ) := by
    have hh : 0 < a * d := by
      by_cases h : 0 < d <;> simp [a, h] <;> omega
    exact_mod_cast hh
  apply no (fun i => a * z i)
  · intro h
    have hh := congrFun h j
    change a * z j = 0 at hh
    have hh' : (a : ℝ) * (z j : ℝ) = 0 := by exact_mod_cast hh
    rw [hz] at hh'
    have hny : y j ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hxy
      linarith
    exact (mul_ne_zero (mul_pos_iff.mp had |>.elim (fun h => h.1.ne') (fun h => h.1.ne))
      (mul_ne_zero (by exact_mod_cast hd) hny)) hh'
  · intro i
    rw [abs_mul, ha, one_mul]
    exact (hzb i).trans (by
      exact_mod_cast (show (n*H)^n ≤ R from Nat.pow_le_pow_left (by omega) _))
  · intro r
    have hh := (box_mem.mp hy).1 r
    have hmul := mul_nonpos_of_nonneg_of_nonpos had.le hh
    have hs : (∑ i, (A r i : ℝ) * ((a : ℝ) * (z i : ℝ))) = (a : ℝ) * (d : ℝ) * row A r y := by
      unfold row
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz]
      ring
    rw [← hs] at hmul
    exact_mod_cast hmul

def predIdx {n : ℕ} (j : Fin (n+1)) : Fin (n+1) :=
  ⟨j.val - 1, by omega⟩

def lowA (n H : ℕ) (r : Bool × Fin (n+1)) (i : Fin (n+1)) : ℤ :=
  if r.1 then unitRow r.2 i - (if r.2.val = 0 then 0 else 2 * H) * unitRow (predIdx r.2) i
  else -unitRow r.2 i + (if r.2.val = 0 then 0 else (H : ℤ)) * unitRow (predIdx r.2) i

def lowB (n H : ℕ) (r : Bool × Fin (n+1)) : ℤ :=
  if r.2.val = 0 then (if r.1 then 2 * H else -(H : ℤ)) else 0

lemma low_row {n H : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    row (lowA n H) (true,j) x = x j - (if j.val = 0 then 0 else 2 * (H : ℝ)) * x (predIdx j) ∧
    row (lowA n H) (false,j) x = -x j + (if j.val = 0 then 0 else (H : ℝ)) * x (predIdx j) := by
  by_cases hj : j.val = 0 <;>
    simp [row, lowA, hj, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, row_unit]

def digits {n H : ℕ} (a : (i : Fin (n+1)) → Fin (H^(i.val+1))) (k : ℕ) : ℤ :=
  if h : k < n+1 then ((a ⟨k,h⟩).val : ℤ) else 0

def encoded {n H : ℕ} (a : (i : Fin (n+1)) → Fin (H^(i.val+1))) : ℕ → ℤ
  | 0 => H + digits a 0
  | k+1 => H * encoded a k + digits a (k+1)

lemma lower_part (n H : ℕ) (hH : 0 < H) :
      ∃ (A : Bool × Fin (n+1) → Fin (n+1) → ℤ) (b : Bool × Fin (n+1) → ℤ),
        (∀ r i, |A r i| ≤ 2*(H:ℤ)) ∧ (∀ r, |b r| ≤ 2*(H:ℤ)) ∧
        (∃ R : ℝ, ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) ∧
        ∏ i : Fin (n+1), H^(i.val+1) ≤ (points A b).ncard := by
  classical
  have hHi : (1 : ℤ) ≤ H := by omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hHi
  have hpos : (0 : ℤ) ≤ H := by omega
  have hbound : ∃ R : ℝ, ∀ x ∈ realPoints (lowA n H) (lowB n H), ∀ j, |x j| ≤ R := by
    refine ⟨(2*(H:ℝ))^(n+1), ?_⟩
    intro x hx j
    have hh (k : ℕ) (hk : k < n+1) :
        0 ≤ x ⟨k,hk⟩ ∧ x ⟨k,hk⟩ ≤ (2*(H:ℝ))^(k+1) := by
      induction k with
      | zero =>
        have hu := hx (true, (⟨0,hk⟩ : Fin (n+1)))
        have hl := hx (false, (⟨0,hk⟩ : Fin (n+1)))
        change row _ _ _ ≤ _ at hu hl
        rw [(low_row x _).1] at hu
        rw [(low_row x _).2] at hl
        simp [lowB] at hu hl
        change 0 ≤ x 0 ∧ x 0 ≤ (2*(H:ℝ))^1
        rw [pow_one]
        exact ⟨by linarith, hu⟩
      | succ k ih =>
        have hp := ih (by omega)
        have hu := hx (true, (⟨k+1,hk⟩ : Fin (n+1)))
        have hl := hx (false, (⟨k+1,hk⟩ : Fin (n+1)))
        change row _ _ _ ≤ _ at hu hl
        rw [(low_row x _).1] at hu
        rw [(low_row x _).2] at hl
        simp [lowB, predIdx] at hu hl
        constructor
        · exact (mul_nonneg (by positivity) hp.1).trans (by linarith)
        · rw [pow_succ]
          calc
            _ ≤ 2 * (H : ℝ) * x ⟨k, by omega⟩ := by linarith
            _ ≤ _ := by
              rw [mul_comm ((2:ℝ)*H)]
              exact mul_le_mul_of_nonneg_right hp.2 (by positivity)
    rw [abs_of_nonneg (hh j.val j.isLt).1]
    exact (hh j.val j.isLt).2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨lowA n H, lowB n H, ?_, ?_, hbound, ?_⟩
  · rintro ⟨s,j⟩ i
    by_cases hj : j.val = 0
    · cases s <;> by_cases hi : i = j <;> simp [lowA, hj, unitRow, hi] <;> omega
    · have hne : predIdx j ≠ j := by
        intro h
        have hh := congrArg Fin.val h
        change j.val - 1 = j.val at hh
        omega
      by_cases hi : i = j
      · have hk : i ≠ predIdx j := by subst i; exact Ne.symm hne
        cases s <;> simp [lowA, hj, unitRow, hi, hk, hne, Ne.symm hne] <;> omega
      · by_cases hk : i = predIdx j <;> cases s <;>
          simp [lowA, hj, unitRow, hi, hk, hne, Ne.symm hne, abs_of_nonneg hpos, abs_of_nonneg (by omega : (0:ℤ) ≤ 2*H)] <;> omega
  · rintro ⟨s,j⟩
    by_cases hj : j.val = 0 <;> cases s <;> simp [lowB, hj, abs_of_nonneg hpos,
      abs_of_nonneg (by omega : (0:ℤ) ≤ 2*H)] <;> omega
  · let D := (i : Fin (n+1)) → Fin (H^(i.val+1))
    let g : D → Fin (n+1) → ℤ := fun a i => encoded a i.val
    have hd (a : D) (k : ℕ) (hk : k < n+1) :
        0 ≤ digits a k ∧ digits a k < (H : ℤ)^(k+1) := by
      simp only [digits, dif_pos hk]
      exact ⟨by positivity, by exact_mod_cast (a ⟨k,hk⟩).isLt⟩
    have henc (a : D) (k : ℕ) (hk : k < n+1) :
        (H : ℤ)^(k+1) ≤ encoded a k := by
      induction k with
      | zero => simpa [encoded] using (hd a 0 hk).1
      | succ k ih =>
        rw [encoded, pow_succ, mul_comm ((H:ℤ)^(k+1))]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) hpos).trans (by
          have := (hd a (k+1) hk).1
          omega)
    have hmap (a : D) : g a ∈ points (lowA n H) (lowB n H) := by
      rintro ⟨s,j⟩
      let x : Fin (n+1) → ℝ := fun i => (g a i : ℝ)
      have hr : row (lowA n H) (s,j) x ≤ (lowB n H (s,j) : ℝ) := by
        obtain ⟨k,hk⟩ := j
        cases k with
        | zero =>
          have hl := henc a 0 hk
          have hu := (hd a 0 hk).2
          have hh : (H : ℤ) ≤ encoded a 0 ∧ encoded a 0 ≤ 2*(H:ℤ) := by
            simp only [Nat.zero_add, pow_one] at hl hu
            exact ⟨hl, by rw [encoded]; linarith⟩
          cases s
          · rw [(low_row x _).2]
            simp [lowB, x, g]
            exact_mod_cast hh.1
          · rw [(low_row x _).1]
            simp [lowB, x, g]
            exact_mod_cast hh.2
        | succ k =>
          have hprev := henc a k (by omega)
          have hdigits := hd a (k+1) hk
          have hlow : (H : ℤ) * encoded a k ≤ encoded a (k+1) := by rw [encoded]; omega
          have hup : encoded a (k+1) ≤ 2*(H:ℤ)*encoded a k := by
            rw [pow_succ] at hdigits
            have hh := mul_le_mul_of_nonneg_right hprev hpos
            rw [encoded]
            linarith
          cases s
          · rw [(low_row x _).2]
            simp [lowB, x, g, predIdx]
            exact_mod_cast hlow
          · rw [(low_row x _).1]
            simp [lowB, x, g, predIdx]
            exact_mod_cast hup
      change ∑ i, lowA n H (s,j) i * g a i ≤ lowB n H (s,j)
      unfold row x at hr
      exact_mod_cast hr
    have hg : Function.Injective g := by
      intro a b hab
      funext i
      apply Fin.ext
      obtain ⟨k,hk⟩ := i
      have hh := congrFun hab (⟨k,hk⟩ : Fin (n+1))
      change encoded a k = encoded b k at hh
      have he : digits a k = digits b k := by
        cases k with
        | zero => rw [encoded, encoded] at hh; omega
        | succ k =>
          have hp := congrFun hab (⟨k, by omega⟩ : Fin (n+1))
          change encoded a k = encoded b k at hp
          rw [encoded, encoded, hp] at hh
          omega
      simp [digits, hk] at he
      exact he
    have hfin : (points (lowA n H) (lowB n H)).Finite := by
      obtain ⟨R, hR⟩ := hbound
      obtain ⟨N, hN⟩ := exists_nat_ge R
      refine (cube (n+1) N).finite_toSet.subset ?_
      intro x hx
      apply cube_mem.mpr
      intro j
      have hh : (fun i => (x i : ℝ)) ∈ realPoints (lowA n H) (lowB n H) := by
        intro r
        change (∑ i, (lowA n H r i : ℝ) * (x i : ℝ)) ≤ _
        exact_mod_cast hx r
      exact_mod_cast (hR _ hh j).trans hN
    have hin : Set.range g ⊆ points (lowA n H) (lowB n H) := by
      rintro _ ⟨a,rfl⟩
      exact hmap a
    have hc := Set.ncard_le_ncard hin hfin
    have hr : (Set.range g).ncard = Fintype.card D := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_range_of_injective hg
    rw [hr] at hc
    simpa [D, Fintype.card_pi] using hc

lemma no_dir_of_bound {m n : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℝ) (hx : x ∈ realPoints A b)
    (R : ℝ) (hR : ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) (Q : ℕ) :
    directions A Q = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_, hn, hr⟩ := Finset.mem_filter.mp hv
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let w : Fin n → ℝ := fun i => v i
  have hw (r) : row A r w ≤ 0 := by unfold row w; exact_mod_cast hr r
  have hwj : w j ≠ 0 := by unfold w; exact_mod_cast hj
  let t := (|R| + |x j| + 1) / |w j|
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let y : Fin n → ℝ := fun i => x i + t * w i
  have hy : y ∈ realPoints A b := by
    intro r
    change row A r y ≤ (b r : ℝ)
    dsimp [y]
    rw [row_add_mul]
    have h₁ : row A r x ≤ (b r : ℝ) := hx r
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hw r)]
  have he : |t * w j| = |R| + |x j| + 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hwj)
  have hh : |t * w j| ≤ |y j| + |x j| := by
    have heq : y j - x j = t * w j := by dsimp [y]; ring
    rw [← heq]
    simpa using abs_sub_le (y j) 0 (x j)
  linarith [hR y hy j, le_abs_self R]

lemma score_eq_card {m n H : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ))
    (he : directions A ((4*(n*H+1))^n) = ∅) :
    (points A (fun _ => (H : ℤ))).ncard = score H A := by
  obtain ⟨R, hR⟩ := bounded_of_no_real A (no_real_of_empty A hA he)
  let b : Fin m → ℤ := fun _ => H
  have hC := poly_compact A b R hR
  let F := (cube n ((H+1)*(n*H+2)^n)).filter fun x => ∀ r, ∑ i, A r i*x i ≤ (H:ℤ)
  have heq : points A b = (F : Set (Fin n → ℤ)) := by
    ext x
    change x ∈ points A b ↔ x ∈ F
    rw [Finset.mem_filter]
    refine ⟨fun hx => ⟨int_in_cube A b hA (by simp [b]) hC hx, hx⟩, fun h => h.2⟩
  change (points A b).ncard = _
  rw [heq, Set.ncard_coe_finset, score, if_pos he]

lemma sup_attain {α : Type*} (s : Finset α) (f : α → ℕ) (h : 0 < s.sup f) :
    ∃ a ∈ s, f a = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s _ ih =>
    rw [Finset.sup_insert] at h ⊢
    by_cases ha : s.sup f ≤ f a
    · exact ⟨a, mem_insert_self _ _, (max_eq_left ha).symm⟩
    · have hlt : f a < s.sup f := lt_of_not_ge ha
      obtain ⟨b, hb, hbf⟩ := ih (lt_of_le_of_lt (Nat.zero_le _) hlt)
      exact ⟨b, mem_insert_of_mem hb, hbf.trans (max_eq_right hlt.le).symm⟩

lemma size_bound (n H : ℕ) (hH : 1 ≤ H) :
    (cube n ((H+1)*(n*H+2)^n)).card ≤ (5*(n+2)^n)^n * H^((n+1)*n) := by
  have hc (R : ℕ) : (interval R).card ≤ 2*R+1 := by
    unfold interval
    exact Finset.card_image_le.trans (by simp)
  have hcube (R : ℕ) : (cube n R).card ≤ (2*R+1)^n := by
    simp only [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (hc R) _
  let p := (n*H+2)^n
  have hp : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  have hHp : 1 ≤ H * p := Nat.mul_pos hH hp
  have hpp : p ≤ (n+2)^n * H^n := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  have hh : 2*((H+1)*p)+1 ≤ (5*(n+2)^n)*H^(n+1) := by
    calc
      _ ≤ 5 * H * p := by
        have hmul := Nat.mul_le_mul_right p (show H+1 ≤ 2*H by omega)
        nlinarith
      _ ≤ (5*H) * ((n+2)^n * H^n) := Nat.mul_le_mul_left _ hpp
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ (2*((H+1)*p)+1)^n := hcube _
    _ ≤ ((5*(n+2)^n)*H^(n+1))^n := Nat.pow_le_pow_left hh _
    _ = _ := by rw [mul_pow, pow_mul]

end OMA297084

open OMA297084

theorem OMA.solution : type_of% @OMA.S_mo_297084.main := by
  classical
  refine ⟨?_, ?_, ?_, lower_part⟩
  · intro m n H A b ha hb hR
    by_cases hx : (points A b).Nonempty
    · obtain ⟨z, hz⟩ := hx
      let x : Fin n → ℝ := fun i => z i
      have hx : x ∈ realPoints A b := by
        intro r
        change (∑ i, (A r i : ℝ) * (z i : ℝ)) ≤ _
        exact_mod_cast hz r
      obtain ⟨R, hR⟩ := hR
      have he := no_dir_of_bound A b x hx R hR ((4*(n*H+1))^n)
      obtain ⟨S, hS⟩ := bounded_of_no_real (H := H) A (no_real_of_empty A ha he)
      have hfinite : (points A (fun _ => (H : ℤ))).Finite := by
        refine (cube n ((H+1)*(n*H+2)^n)).finite_toSet.subset ?_
        intro z hz
        exact int_in_cube A _ ha (by simp) (poly_compact A _ S hS) hz
      have hsub : points A b ⊆ points A (fun _ => (H:ℤ)) :=
        fun z hz r => (hz r).trans ((le_abs_self (b r)).trans (hb r))
      calc
        _ ≤ (points A (fun _ => (H:ℤ))).ncard := Set.ncard_le_ncard hsub hfinite
        _ = score H A := score_eq_card A ha he
        _ ≤ exactMax m n H := Finset.le_sup (f := score H)
          (Fintype.mem_piFinset.mpr fun r => cube_mem.mpr (ha r))
    · rw [Set.not_nonempty_iff_eq_empty.mp hx, Set.ncard_empty]
      exact Nat.zero_le _
  · intro m n H h
    obtain ⟨A, hmem, hA⟩ := sup_attain _ (score H) h
    change score H A = exactMax m n H at hA
    have hh : ∀ r i, |A r i| ≤ (H : ℤ) := fun r => cube_mem.mp (Fintype.mem_piFinset.mp hmem r)
    have he : directions A ((4*(n*H+1))^n) = ∅ := by
      by_contra hne
      have hz : score H A = 0 := by simp [score, hne]
      omega
    exact ⟨A, hh, bounded_of_no_real A (no_real_of_empty A hh he), (score_eq_card A hh he).trans hA⟩
  · intro m n d
    unfold exactMax
    apply Finset.sup_le
    intro A _
    unfold score
    split
    · exact (Finset.card_filter_le _ _).trans (by
        simpa [← pow_mul, Nat.mul_assoc] using size_bound n (2^d) (Nat.one_le_pow _ _ (by decide)))
    · exact Nat.zero_le _
