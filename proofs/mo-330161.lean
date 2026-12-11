import OMAStatements.S_mo_330161

namespace OMA.S_mo_330161.Helper

private lemma exists_rot2d (a b : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * a + c * b = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    simp [h.1, h.2]
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp h with ha | hb <;> positivity
    set r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨a / r, b / r, ?_, ?_⟩
    · field_simp [hr]
      linarith
    · ring

private lemma squaredDistance_rot01 {n : ℕ} (p : Vertex n → Fin 3 → ℝ) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let q : Vertex n → Fin 3 → ℝ := fun w =>
      ![c * p w 0 + s * p w 1, -s * p w 0 + c * p w 1, p w 2]
    ∀ w₁ w₂ : Vertex n, squaredDistance (q w₁) (q w₂) = squaredDistance (p w₁) (p w₂) := by
  intro q w₁ w₂
  simp [squaredDistance, Fin.sum_univ_three, q]
  linear_combination ((p w₁ 0 - p w₂ 0) ^ 2 + (p w₁ 1 - p w₂ 1) ^ 2) * hcs

private lemma squaredDistance_rot12 {n : ℕ} (p : Vertex n → Fin 3 → ℝ) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let q : Vertex n → Fin 3 → ℝ := fun w =>
      ![p w 0, c * p w 1 + s * p w 2, -s * p w 1 + c * p w 2]
    ∀ w₁ w₂ : Vertex n, squaredDistance (q w₁) (q w₂) = squaredDistance (p w₁) (p w₂) := by
  intro q w₁ w₂
  simp [squaredDistance, Fin.sum_univ_three, q]
  linear_combination ((p w₁ 1 - p w₂ 1) ^ 2 + (p w₁ 2 - p w₂ 2) ^ 2) * hcs

private lemma exists_placement {n : ℕ} (p : Vertex n → Fin 3 → ℝ) :
    ∃ x : Parameter n → ℝ, ∀ w₁ w₂ : Vertex n,
      squaredDistance (placement x w₁) (placement x w₂) = squaredDistance (p w₁) (p w₂) := by
  let p₁ : Vertex n → Fin 3 → ℝ := fun w i => p w i - p (.inl 0) i
  have h₁ : ∀ w₁ w₂, squaredDistance (p₁ w₁) (p₁ w₂) = squaredDistance (p w₁) (p w₂) := by
    intro w₁ w₂
    simp only [squaredDistance, p₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hp₁0 : ∀ i, p₁ (.inl 0) i = 0 := fun i => sub_self _
  obtain ⟨c₁, s₁, hcs₁, hz₁⟩ := exists_rot2d (p₁ (.inl 1) 1) (p₁ (.inl 1) 2)
  let p₂ : Vertex n → Fin 3 → ℝ := fun w =>
    ![p₁ w 0, c₁ * p₁ w 1 + s₁ * p₁ w 2, -s₁ * p₁ w 1 + c₁ * p₁ w 2]
  have h₂ : ∀ w₁ w₂, squaredDistance (p₂ w₁) (p₂ w₂) = squaredDistance (p₁ w₁) (p₁ w₂) :=
    squaredDistance_rot12 p₁ c₁ s₁ hcs₁
  have hp₂0 : ∀ i, p₂ (.inl 0) i = 0 := fun i => by fin_cases i <;> simp [p₂, hp₁0]
  have hp₂12 : p₂ (.inl 1) 2 = 0 := by simpa [p₂, neg_mul] using hz₁
  obtain ⟨c₂, s₂, hcs₂, hz₂⟩ := exists_rot2d (p₂ (.inl 1) 0) (p₂ (.inl 1) 1)
  let p₃ : Vertex n → Fin 3 → ℝ := fun w =>
    ![c₂ * p₂ w 0 + s₂ * p₂ w 1, -s₂ * p₂ w 0 + c₂ * p₂ w 1, p₂ w 2]
  have h₃ : ∀ w₁ w₂, squaredDistance (p₃ w₁) (p₃ w₂) = squaredDistance (p₂ w₁) (p₂ w₂) :=
    squaredDistance_rot01 p₂ c₂ s₂ hcs₂
  have hp₃0 : ∀ i, p₃ (.inl 0) i = 0 := fun i => by fin_cases i <;> simp [p₃, hp₂0]
  have hp₃11 : p₃ (.inl 1) 1 = 0 := by simpa [p₃, neg_mul] using hz₂
  have hp₃12 : p₃ (.inl 1) 2 = 0 := by simp [p₃, hp₂12]
  obtain ⟨c₃, s₃, hcs₃, hz₃⟩ := exists_rot2d (p₃ (.inl 2) 1) (p₃ (.inl 2) 2)
  let p₄ : Vertex n → Fin 3 → ℝ := fun w =>
    ![p₃ w 0, c₃ * p₃ w 1 + s₃ * p₃ w 2, -s₃ * p₃ w 1 + c₃ * p₃ w 2]
  have h₄ : ∀ w₁ w₂, squaredDistance (p₄ w₁) (p₄ w₂) = squaredDistance (p₃ w₁) (p₃ w₂) :=
    squaredDistance_rot12 p₃ c₃ s₃ hcs₃
  let x : Parameter n → ℝ := fun param => match param with
    | .inl () => p₄ (.inl 1) 0
    | .inr (.inl 0) => p₄ (.inl 2) 0
    | .inr (.inl 1) => p₄ (.inl 2) 1
    | .inr (.inr (i, j)) => p₄ (.inr i) j
  refine ⟨x, fun w₁ w₂ => ?_⟩
  have hpx : ∀ w, placement x w = p₄ w := by
    intro w
    funext j
    rcases w with i | i
    · simp only [neg_mul] at hz₃
      fin_cases i <;> fin_cases j <;> simp [placement, x, p₄, hp₃0, hp₃11, hp₃12, hz₃]
    · simp [placement, x]
  rw [hpx w₁, hpx w₂, h₄, h₃, h₂, h₁]

private lemma aeval_placement {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (x : Parameter n → S) (w : Vertex n) (i : Fin 3) :
    MvPolynomial.aeval x (placement (R := MvPolynomial (Parameter n) R) MvPolynomial.X w i) = placement x w i := by
  rcases w with k | k
  · fin_cases k <;> fin_cases i <;> simp [placement]
  · simp [placement]

private lemma aeval_edgePolynomial {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    {E : Type*} (a b : E → Vertex n) (x : Parameter n → S) (e : E) :
    MvPolynomial.aeval x (edgePolynomial (R := R) a b e) =
      squaredDistance (placement x (a e)) (placement x (b e)) := by
  simp [edgePolynomial, squaredDistance, map_sum, map_pow, map_sub, aeval_placement]

private lemma aeval_comp_edgePolynomial {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} {E : Type*} (a b : E → Vertex n) (x : Parameter n → S) (P : MvPolynomial E R) :
    MvPolynomial.aeval x (MvPolynomial.aeval (edgePolynomial (R := R) a b) P) =
      MvPolynomial.aeval (fun e => squaredDistance (placement x (a e)) (placement x (b e))) P := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (edgePolynomial (R := R) a b)) =
      MvPolynomial.aeval (fun e => squaredDistance (placement x (a e)) (placement x (b e))) := by
    apply MvPolynomial.algHom_ext
    intro e
    simp [aeval_edgePolynomial]
  exact congrArg (fun f => f P) h

lemma part1 {n m : ℕ} (u v : Fin m → Vertex n) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.aeval (edgePolynomial (R := ℝ) u v) P = 0 ↔
      ∀ p : Vertex n → Fin 3 → ℝ,
        MvPolynomial.eval (fun e => squaredDistance (p (u e)) (p (v e))) P = 0 := by
  constructor
  · intro h p
    obtain ⟨x, hx⟩ := exists_placement p
    have h1 : (fun e => squaredDistance (p (u e)) (p (v e))) =
        (fun e => squaredDistance (placement x (u e)) (placement x (v e))) := by
      funext e
      exact (hx (u e) (v e)).symm
    rw [h1]
    change MvPolynomial.aeval (fun e => squaredDistance (placement x (u e)) (placement x (v e))) P = 0
    rw [← aeval_comp_edgePolynomial, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.aeval x (MvPolynomial.aeval (edgePolynomial (R := ℝ) u v) P) = 0
    rw [aeval_comp_edgePolynomial]
    exact h (placement x)

lemma mulVec_eq_zero_iff {n : ℕ} {E : Type*} [Fintype E]
    (a b : E → Vertex n) (D : ℕ) (c : Columns E D → ℚ) :
    let F := edgePolynomial (R := ℚ) a b
    Matrix.mulVec (coefficientMatrix F D) c = 0 ↔
      MvPolynomial.aeval F (squaredEquation c) = 0 := by
  intro F
  let g : Columns E D → MvPolynomial (Parameter n) ℚ := fun col =>
    MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent col) (1 : ℚ))
  have hS : MvPolynomial.aeval F (squaredEquation c) = ∑ col : Columns E D, c col • g col := by
    simp only [squaredEquation, polynomialFromColumns, map_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    have hmon : MvPolynomial.monomial (columnExponent col) (c col) =
        c col • MvPolynomial.monomial (columnExponent col) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
  have hcoeff : ∀ r : Parameter n →₀ ℕ,
      MvPolynomial.coeff r (MvPolynomial.aeval F (squaredEquation c)) =
        ∑ col : Columns E D, MvPolynomial.coeff r (g col) * c col := by
    intro r
    rw [hS, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    simp [smul_eq_mul, mul_comm]
  constructor
  · intro h
    ext r
    simp only [MvPolynomial.coeff_zero]
    rw [hcoeff r]
    by_cases hr : r ∈ coefficientRows F D
    · have hrow := congrFun h ⟨r, hr⟩
      simpa [Matrix.mulVec, dotProduct, coefficientMatrix, g] using hrow
    · refine Finset.sum_eq_zero fun col _ => ?_
      have hnot : r ∉ (g col).support := by
        intro hmem
        apply hr
        simp only [coefficientRows, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨col, hmem⟩
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  · intro h
    ext ⟨r, hr⟩
    have h0 := congrArg (MvPolynomial.coeff r) h
    rw [MvPolynomial.coeff_zero, hcoeff r] at h0
    simpa [Matrix.mulVec, dotProduct, coefficientMatrix, g] using h0

private lemma double_columnExponent_injective {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (fun col : Columns E D => columnExponent col + columnExponent col) := by
  intro col₁ col₂ h
  funext i
  have hi := congrArg (fun f : E →₀ ℕ => f i) h
  simp only [Finsupp.coe_add, Pi.add_apply, columnExponent,
    Finsupp.coe_equivFunOnFinite_symm] at hi
  exact Fin.ext (by omega)

private lemma columnExponent_injective {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (columnExponent (E := E) (D := D)) := by
  intro col₁ col₂ h
  funext i
  have hi := congrArg (fun f : E →₀ ℕ => f i) h
  simp only [columnExponent, Finsupp.coe_equivFunOnFinite_symm] at hi
  exact Fin.ext hi

private lemma coeff_polynomialFromColumns {E I : Type*} [Fintype I]
    (exponent : I → E →₀ ℕ) (hinj : Function.Injective exponent) (c : I → ℚ) (col₀ : I) :
    MvPolynomial.coeff (exponent col₀) (polynomialFromColumns exponent c) = c col₀ := by
  classical
  simp only [polynomialFromColumns, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single col₀]
  · simp
  · intro col _ hne
    rw [if_neg (fun h => hne (hinj h))]
  · intro hnot
    exact absurd (Finset.mem_univ col₀) hnot

lemma coeff_lengthEquation {E : Type*} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) (col₀ : Columns E D) :
    MvPolynomial.coeff (columnExponent col₀ + columnExponent col₀) (lengthEquation c) = c col₀ :=
  coeff_polynomialFromColumns _ double_columnExponent_injective c col₀

private lemma coeff_squaredEquation {E : Type*} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) (col₀ : Columns E D) :
    MvPolynomial.coeff (columnExponent col₀) (squaredEquation c) = c col₀ :=
  coeff_polynomialFromColumns _ columnExponent_injective c col₀

private lemma aeval_lengthEquation_eq_aeval_squaredEquation {n : ℕ} {E : Type*} [Fintype E]
    (a b : E → Vertex n) {D : ℕ} (c : Columns E D → ℚ) (p : Vertex n → Fin 3 → ℝ) :
    MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) =
      MvPolynomial.aeval (fun e => squaredDistance (p (a e)) (p (b e))) (squaredEquation c) := by
  simp only [lengthEquation, squaredEquation, polynomialFromColumns, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply]
  have hnonneg : 0 ≤ squaredDistance (p (a e)) (p (b e)) := by
    apply Finset.sum_nonneg
    intro i _
    exact sq_nonneg _
  rw [← two_mul, pow_mul, edgeLength, Real.sq_sqrt hnonneg]

lemma part2_eval_zero {n : ℕ} {E : Type*} [Fintype E]
    (a b : E → Vertex n) {D : ℕ} (c : Columns E D → ℚ)
    (hc : MvPolynomial.aeval (edgePolynomial (R := ℚ) a b) (squaredEquation c) = 0)
    (p : Vertex n → Fin 3 → ℝ) :
    MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) = 0 := by
  rw [aeval_lengthEquation_eq_aeval_squaredEquation]
  obtain ⟨x, hx⟩ := exists_placement p
  have h1 : (fun e => squaredDistance (p (a e)) (p (b e))) =
      (fun e => squaredDistance (placement x (a e)) (placement x (b e))) := by
    funext e
    exact (hx (a e) (b e)).symm
  rw [h1, ← aeval_comp_edgePolynomial, hc, map_zero]

lemma withEdge_edgePolynomial {R : Type*} [CommRing R] {n : ℕ} {E : Type*}
    {s : Finset E} (u v : E → Vertex n) (e : E) :
    withEdge (edgePolynomial (R := R) u v) e =
      edgePolynomial (R := R) (withEdge (s := s) u e) (withEdge v e) := by
  funext x
  cases x <;> rfl

lemma withEdge_edgeLength {n : ℕ} {E : Type*}
    {s : Finset E} (u v : E → Vertex n) (p : Vertex n → Fin 3 → ℝ) (e : E) :
    withEdge (edgeLength u v p) e = edgeLength (withEdge (s := s) u e) (withEdge v e) p := by
  funext x
  cases x <;> rfl

lemma card_parameter (n : ℕ) : Fintype.card (Parameter n) = 3 * n + 3 := by
  simp [Parameter]
  ring

lemma exists_relation_of_not_algIndep {n m : ℕ} (u v : Fin m → Vertex n)
    (s : Finset (Fin m))
    (hs : AlgebraicIndependent ℚ (fun i : ↥s => edgePolynomial (R := ℚ) u v i.val))
    (e : Fin m) (he : e ∉ s)
    (hnot : ¬ AlgebraicIndependent ℚ (fun i : ↥(insert e s) => edgePolynomial (R := ℚ) u v i.val)) :
    ∃ P : MvPolynomial (Option ↥s) ℚ,
      MvPolynomial.aeval (withEdge (edgePolynomial (R := ℚ) u v) e) P = 0 ∧
      ∃ a : Option ↥s →₀ ℕ, a none ≠ 0 ∧ MvPolynomial.coeff a P ≠ 0 := by
  classical
  let f := edgePolynomial (R := ℚ) u v
  let toInsert : Option ↥s → ↥(insert e s)
    | none => ⟨e, Finset.mem_insert_self e s⟩
    | some i => ⟨i.val, Finset.mem_insert_of_mem i.prop⟩
  let fromInsert : ↥(insert e s) → Option ↥s := fun j =>
    if h : j.val = e then none else
      some ⟨j.val, (Finset.mem_insert.mp j.prop).resolve_left h⟩
  let equiv : Option ↥s ≃ ↥(insert e s) :=
    { toFun := toInsert
      invFun := fromInsert
      left_inv := by
        intro x
        rcases x with _ | i
        · simp [toInsert, fromInsert]
        · have hne : i.val ≠ e := fun h => he (h ▸ i.prop)
          simp [toInsert, fromInsert, hne]
      right_inv := by
        intro j
        apply Subtype.ext
        by_cases h : j.val = e <;> simp [toInsert, fromInsert, h] }
  have hcomp : withEdge f e = (fun i : ↥(insert e s) => f i.val) ∘ equiv := by
    funext x
    rcases x with _ | i <;> rfl
  have hnot' : ¬ AlgebraicIndependent ℚ (withEdge (s := s) f e) := by
    intro h
    rw [hcomp] at h
    exact hnot ((algebraicIndependent_equiv equiv).mp h)
  rw [algebraicIndependent_iff] at hnot'
  push Not at hnot'
  obtain ⟨P, hP0, hPne⟩ := hnot'
  refine ⟨P, hP0, ?_⟩
  by_contra hnone
  push Not at hnone
  have hvars : (P.vars : Set (Option ↥s)) ⊆ Set.range (some : ↥s → Option ↥s) := by
    intro x hx
    rcases x with _ | i
    · change none ∈ P.vars at hx
      rw [MvPolynomial.mem_vars_iff_mem_support] at hx
      obtain ⟨a, ha_supp, ha_x⟩ := hx
      have ha0 : a none ≠ 0 := Finsupp.mem_support_iff.mp ha_x
      exact (MvPolynomial.mem_support_iff.mp ha_supp (hnone a ha0)).elim
    · exact ⟨i, rfl⟩
  obtain ⟨Q, hQ⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P some (Option.some_injective _) hvars
  have hQne : Q ≠ 0 := by
    intro h0
    apply hPne
    rw [← hQ, h0, map_zero]
  have hQ0 : MvPolynomial.aeval (fun i : ↥s => f i.val) Q = 0 := by
    have hcomp2 : (MvPolynomial.aeval (R := ℚ) (withEdge (s := s) f e)).comp
        (MvPolynomial.rename (some : ↥s → Option ↥s)) =
        MvPolynomial.aeval (fun i : ↥s => f i.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [withEdge]
    rw [← hcomp2]
    change MvPolynomial.aeval (withEdge f e) (MvPolynomial.rename some Q) = 0
    rw [hQ, hP0]
  exact hQne (algebraicIndependent_iff.mp hs Q hQ0)

lemma poly_eq_squaredEquation {E : Type*} [Fintype E] {D : ℕ}
    (P : MvPolynomial E ℚ) (hdeg : ∀ a ∈ P.support, ∀ x : E, a x ≤ D) :
    P = squaredEquation (fun col : Columns E D => MvPolynomial.coeff (columnExponent col) P) := by
  classical
  ext b
  by_cases hb : ∀ x : E, b x ≤ D
  · let col₀ : Columns E D := fun x => ⟨b x, Nat.lt_succ_of_le (hb x)⟩
    have hcol : columnExponent col₀ = b := by
      ext x
      simp [columnExponent, col₀]
    rw [← hcol, coeff_squaredEquation]
  · have hb_supp : b ∉ P.support := fun hmem => hb (hdeg b hmem)
    rw [MvPolynomial.notMem_support_iff.mp hb_supp]
    simp only [squaredEquation, polynomialFromColumns, MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun col _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hb
    intro x
    rw [← heq]
    simp only [columnExponent, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.lt_succ_iff.mp (col x).isLt

end OMA.S_mo_330161.Helper

open OMA.S_mo_330161 OMA.S_mo_330161.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_330161.main := by
  intro n g m t u v htm heuler
  refine ⟨part1 u v, ?_, ?_⟩
  · intro E _ a b D c
    dsimp only
    refine ⟨mulVec_eq_zero_iff a b D c, ?_⟩
    intro hmul hc
    have haeval := (mulVec_eq_zero_iff a b D c).mp hmul
    refine ⟨?_, part2_eval_zero a b c haeval⟩
    obtain ⟨col₀, hcol₀⟩ := Function.ne_iff.mp hc
    intro hlen
    have hcoeff := coeff_lengthEquation c col₀
    rw [hlen, MvPolynomial.coeff_zero] at hcoeff
    exact hcol₀ hcoeff.symm
  · classical
    let f := edgePolynomial (R := ℚ) u v
    let good : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun s => AlgebraicIndependent ℚ (fun i : ↥s => f i.val)
    have hempty : (∅ : Finset (Fin m)) ∈ good := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image good Finset.card ⟨∅, hempty⟩
    have hs : AlgebraicIndependent ℚ (fun i : ↥s => f i.val) :=
      (Finset.mem_filter.mp hs_mem).2
    have hs_card : s.card ≤ 3 * n + 3 := by
      have h1 := hs.cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
        Cardinal.mk_fintype, Fintype.card_coe, card_parameter] at h1
      exact_mod_cast h1
    have hm : m = 3 * n + 3 + 6 * g := by omega
    have hdiff : 6 * g ≤ (Finset.univ \ s).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
      omega
    refine ⟨s, hdiff, hs, ?_⟩
    let degBound : MvPolynomial (Option ↥s) ℚ → ℕ := fun P =>
      P.support.sup fun a => Finset.univ.sup fun x => a x
    have hdeg_le : ∀ P a, a ∈ P.support → ∀ x, a x ≤ degBound P := by
      intro P a ha x
      exact le_trans (Finset.le_sup (Finset.mem_univ x))
        (Finset.le_sup (f := fun b => Finset.univ.sup fun y => b y) ha)
    have hex_rel : ∀ e : {e : Fin m // e ∉ s}, ∃ P : MvPolynomial (Option ↥s) ℚ,
        MvPolynomial.aeval (withEdge f e.val) P = 0 ∧
        ∃ a : Option ↥s →₀ ℕ, a none ≠ 0 ∧ MvPolynomial.coeff a P ≠ 0 := by
      intro ⟨e, he⟩
      have hnot : ¬ AlgebraicIndependent ℚ (fun i : ↥(insert e s) => f i.val) := by
        intro h_alg
        have hmem : insert e s ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_alg⟩
        have hle := hs_max (insert e s) hmem
        rw [Finset.card_insert_of_notMem he] at hle
        omega
      exact exists_relation_of_not_algIndep u v s hs e he hnot
    choose P hP_aeval hP_none using hex_rel
    let D : ℕ := Finset.univ.sup fun e : {e : Fin m // e ∉ s} => degBound (P e)
    refine ⟨D, fun e he => ?_⟩
    let e' : {e : Fin m // e ∉ s} := ⟨e, he⟩
    let c : Columns (Option ↥s) D → ℚ := fun col =>
      MvPolynomial.coeff (columnExponent col) (P e')
    have hdeg_e : ∀ a ∈ (P e').support, ∀ x, a x ≤ D := by
      intro a ha x
      exact le_trans (hdeg_le (P e') a ha x)
        (Finset.le_sup (f := fun z => degBound (P z)) (Finset.mem_univ e'))
    have hsq : squaredEquation c = P e' :=
      (poly_eq_squaredEquation (P e') hdeg_e).symm
    have haeval0 : MvPolynomial.aeval
        (edgePolynomial (R := ℚ) (withEdge (s := s) u e) (withEdge v e))
        (squaredEquation c) = 0 := by
      rw [← withEdge_edgePolynomial, hsq]
      exact hP_aeval e'
    have hmul : Matrix.mulVec (coefficientMatrix (withEdge f e) D) c = 0 := by
      change Matrix.mulVec (coefficientMatrix (withEdge (edgePolynomial u v) e) D) c = 0
      rw [withEdge_edgePolynomial]
      exact (mulVec_eq_zero_iff (withEdge u e) (withEdge v e) D c).mpr haeval0
    obtain ⟨a₀, ha₀_none, ha₀_coeff⟩ := hP_none e'
    have ha₀_supp : a₀ ∈ (P e').support := MvPolynomial.mem_support_iff.mpr ha₀_coeff
    have ha₀_le : ∀ x, a₀ x ≤ D := hdeg_e a₀ ha₀_supp
    let col₀ : Columns (Option ↥s) D := fun x => ⟨a₀ x, Nat.lt_succ_of_le (ha₀_le x)⟩
    have hcol₀ : columnExponent col₀ = a₀ := by
      ext x
      simp [columnExponent, col₀]
    have hc_col₀ : c col₀ ≠ 0 := by
      simpa [c, hcol₀] using ha₀_coeff
    refine ⟨c, hmul, ?_, ?_, ?_⟩
    · intro hlen
      have hcoeff := coeff_lengthEquation c col₀
      rw [hlen, MvPolynomial.coeff_zero] at hcoeff
      exact hc_col₀ hcoeff.symm
    · refine ⟨columnExponent col₀ + columnExponent col₀, ?_, ?_⟩
      · simp [hcol₀, ha₀_none]
      · rw [coeff_lengthEquation]
        exact hc_col₀
    · intro p
      rw [withEdge_edgeLength]
      exact part2_eval_zero (withEdge u e) (withEdge v e) c haeval0 p
