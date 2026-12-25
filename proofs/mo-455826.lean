import OMAStatements.S_mo_455826

/-!
Source: https://mathoverflow.net/questions/455826
Credit: @Kay0k1

The quadrics force the tensor z to be a pure tensor; each cubic then restricts to one factor.
-/

namespace OMA.P_mo_455826

open MvPolynomial OMA.S_mo_455826

variable {K : Type} [Field K] {n : ℕ}

lemma prod_update (u : Fin n → Fin 3 → K) (i : Fin n) (a : Fin n → Fin 3) (x : Fin 3) :
    ∏ j, u j (Function.update a i x j) = u i x * ∏ j ∈ Finset.univ.erase i, u j (a j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma eval_quad (z : (Fin n → Fin 3) → K) (i : Fin n) (a b : Fin n → Fin 3) :
    eval z (quad i a b) =
      z a * z b - z (Function.update a i (b i)) * z (Function.update b i (a i)) := by
  simp [quad]

lemma eval_cub (W : Fin n → WeierstrassCurve K) (z : (Fin n → Fin 3) → K) (i : Fin n)
    (a : Fin n → Fin 3) :
    eval z (cub W i a) = 0 ↔
      (W i).toProjective.Equation (fun c => z (Function.update a i c)) := by
  rw [WeierstrassCurve.Projective.equation_iff, cub, eval_rename]
  simp [Function.comp_def]

lemma cube_smul (W : WeierstrassCurve K) (P : Fin 3 → K) (r : K)
    (h : W.toProjective.Equation P) : W.toProjective.Equation (fun c => P c * r) := by
  rw [WeierstrassCurve.Projective.equation_iff] at h ⊢
  linear_combination r ^ 3 * h

lemma pure (z : (Fin n → Fin 3) → K) (h : ∀ i a b, eval z (quad i a b) = 0)
    (o : Fin n → Fin 3) (ho : z o ≠ 0) (a : Fin n → Fin 3) :
    z a = z o * ∏ i, (z (Function.update o i (a i)) / z o) := by
  classical
  have key (S : Finset (Fin n)) : z (fun j => if j ∈ S then a j else o j) =
      z o * ∏ i ∈ S, (z (Function.update o i (a i)) / z o) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have q := h i (fun j => if j ∈ insert i S then a j else o j) o
      rw [eval_quad] at q
      have e1 : Function.update (fun j => if j ∈ insert i S then a j else o j) i (o i) =
          fun j => if j ∈ S then a j else o j := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [Function.update_of_ne hj, hj]
      rw [e1, ih] at q
      simp only [Finset.mem_insert_self, if_true] at q
      rw [Finset.prod_insert hi]
      have r : z (fun j => if j ∈ insert i S then a j else o j) =
          (z o * ∏ i ∈ S, (z (Function.update o i (a i)) / z o)) *
            z (Function.update o i (a i)) / z o := by
        rw [eq_div_iff ho]
        linear_combination q
      rw [r]
      ring
  simpa using key Finset.univ

end OMA.P_mo_455826

open MvPolynomial OMA.S_mo_455826 OMA.P_mo_455826 in
theorem OMA.solution : type_of% @OMA.S_mo_455826.main := by
  intro K _ n hn W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b
    exact ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  · intro i a
    refine IsHomogeneous.rename_isHomogeneous ?_
    have x (j : Fin 3) : (X j : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X _ _
    have c (r : K) : (C r : MvPolynomial (Fin 3) K).IsHomogeneous 0 := isHomogeneous_C _ _
    exact ((((x 1).pow 2).mul (x 2)).add ((((c _).mul (x 0)).mul (x 1)).mul (x 2)) |>.add
      (((c _).mul (x 1)).mul ((x 2).pow 2))).sub
      (((((x 0).pow 3).add (((c _).mul ((x 0).pow 2)).mul (x 2))).add
        (((c _).mul (x 0)).mul ((x 2).pow 2))).add ((c _).mul ((x 2).pow 3)))
  · intro z hz
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hz
      change z o ≠ 0 at ho
      let i₀ : Fin n := ⟨0, hn⟩
      refine ⟨fun i c => z (Function.update o i c) * (if i = i₀ then 1 else (z o)⁻¹), ?_, ?_⟩
      · intro i
        constructor
        · intro h0
          have := congrFun h0 (o i)
          simp only [Function.update_eq_self, Pi.zero_apply, mul_eq_zero, ho, false_or] at this
          split_ifs at this <;> simp_all
        · exact cube_smul _ _ _ ((eval_cub W z i o).1 (h2 i o))
      · intro a
        rw [pure z h1 o ho a, Finset.prod_mul_distrib, Finset.prod_div_distrib,
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = i₀ then (1 : K) else (z o)⁻¹)
            (Finset.mem_univ i₀)]
        have : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then (1 : K) else (z o)⁻¹) =
            ((z o)⁻¹) ^ (n - 1) := by
          rw [Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
          simp
        rw [this]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, if_true,
          Nat.add_sub_cancel, inv_pow, pow_succ]
        field_simp
    · rintro ⟨u, hu, hz'⟩
      constructor
      · intro i a b
        rw [eval_quad]
        simp only [hz', prod_update]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => u j (a j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => u j (b j)) (Finset.mem_univ i)]
        ring
      · intro i a
        rw [eval_cub]
        simp only [hz', prod_update]
        exact cube_smul _ _ _ (hu i).2
  · intro u v hu hv c hc h i
    have ex (j : Fin n) : ∃ x, u j x ≠ 0 := Function.ne_iff.1 (hu j)
    choose a ha using ex
    have hU : ∏ j ∈ Finset.univ.erase i, u j (a j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
    have hx (x : Fin 3) : u i x * ∏ j ∈ Finset.univ.erase i, u j (a j) =
        c * (v i x * ∏ j ∈ Finset.univ.erase i, v j (a j)) := by
      rw [← prod_update, ← prod_update]; exact h _
    have hV : ∏ j ∈ Finset.univ.erase i, v j (a j) ≠ 0 := by
      intro h0
      have := hx (a i)
      rw [h0, mul_zero, mul_zero] at this
      exact mul_ne_zero (ha i) hU this
    refine ⟨c * (∏ j ∈ Finset.univ.erase i, v j (a j)) / ∏ j ∈ Finset.univ.erase i, u j (a j),
      div_ne_zero (mul_ne_zero hc hV) hU, ?_⟩
    funext x
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hU, hx]
    ring
