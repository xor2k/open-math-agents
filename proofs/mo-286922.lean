import OMAStatements.S_mo_286922
open OMA.S_mo_286922
open MvPolynomial

lemma oma286922_isUnit_of_totalDegree_zero {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (hp : p ≠ 0) (hd : p.totalDegree = 0) : IsUnit p := by
  have he : p = C (coeff 0 p) := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : coeff 0 p ≠ 0 := by
    intro hz
    exact hp (by rw [he, hz, map_zero])
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map C

lemma oma286922_irreducible_X {n : ℕ} (a : Fin n) :
    Irreducible (X a : MvPolynomial (Fin n) ℂ) := by
  constructor
  · intro hu
    have hz := hu.map (eval (fun _ : Fin n => (0 : ℂ)))
    simp at hz
  · intro p q hpq
    have hne : (X a : MvPolynomial (Fin n) ℂ) ≠ 0 := X_ne_zero a
    have hp : p ≠ 0 := by
      intro hz
      apply hne
      rw [hpq, hz, zero_mul]
    have hq : q ≠ 0 := by
      intro hz
      apply hne
      rw [hpq, hz, mul_zero]
    have hd := totalDegree_mul_of_isDomain hp hq
    rw [← hpq, totalDegree_X] at hd
    by_cases h : p.totalDegree = 0
    · exact Or.inl (oma286922_isUnit_of_totalDegree_zero p hp h)
    · exact Or.inr (oma286922_isUnit_of_totalDegree_zero q hq (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  classical
  intro n
  let c (i : Fin 3) : ℂ := ((i.val + 1 : ℕ) : ℂ)
  have hc (i : Fin 3) : c i ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
  let p (i : Fin 3) (a : Fin n) : MvPolynomial (Fin n) ℂ := C (c i) * X a
  let F (i : Fin 3) := Finset.univ.image (p i)
  have hm (i : Fin 3) (a : Fin n) : p i a ∈ F i :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have he (i : Fin 3) (a : Fin n) (x : Fin n → ℂ) : eval x (p i a) = c i * x a := by
    simp [p]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i P hP
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    constructor
    · have hu : IsUnit (C (σ := Fin n) (c i)) := (isUnit_iff_ne_zero.mpr (hc i)).map C
      exact (associated_unit_mul_left (X a) _ hu).symm.irreducible (oma286922_irreducible_X a)
    · exact (totalDegree_mul _ _).trans (by simp)
  · intro P hP
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hP.1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hP.2.2
    have h := congrArg (eval (fun _ : Fin n => (1 : ℂ))) (ha.trans hb.symm)
    rw [he, he, mul_one, mul_one] at h
    norm_num [c] at h
  · intro i j k _ _ _ P hP _ _
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨p k a, hm k a, ?_⟩
    intro x h _
    rw [he] at h ⊢
    rw [(mul_eq_zero.mp h).resolve_left (hc i), mul_zero]
  · refine ⟨X, algebraicIndependent_X _ _, ?_⟩
    intro a
    refine ⟨0, ?_⟩
    have h : p 0 a = X a := by norm_num [p, c]
    exact h ▸ hm 0 a
