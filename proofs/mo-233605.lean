import OMAStatements.S_mo_233605

open OMA.S_mo_233605

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private lemma derivation_mem_pow (I : Ideal A) (X : Derivation ℂ A A) (n : ℕ)
    {f : A} (hf : f ∈ I ^ (n + 1)) : X f ∈ I ^ n := by
  induction n generalizing f with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [X.leibniz, smul_eq_mul, smul_eq_mul]
        refine (I ^ (n + 1)).add_mem (Ideal.mul_mem_right (X b) _ ha) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hb (ih ha)
      · rw [X.map_add]
        exact (I ^ (n + 1)).add_mem ha hb

private lemma iter_mem_ideal (I : Ideal A) (xs : List (Derivation ℂ A A))
    {f : A} (hf : f ∈ I ^ (xs.length + 1)) : iter xs f ∈ I := by
  induction xs generalizing f with
  | nil => simpa [iter] using hf
  | cons X xs ih =>
      change iter xs (X f) ∈ I
      exact ih (derivation_mem_pow I X (xs.length + 1) hf)

theorem OMA.solution : type_of% @OMA.S_mo_233605.main := by
  intro A _ _ P e xs
  have h (p : P) : van (e p) xs.length ≤ LinearMap.ker ((e p).toLinearMap.comp (iter xs)) := by
    intro f hf
    exact iter_mem_ideal (RingHom.ker (e p).toRingHom) xs hf
  exact ⟨fun p => (van (e p) xs.length).liftQ ((e p).toLinearMap.comp (iter xs)) (h p),
    fun _ _ => rfl⟩
