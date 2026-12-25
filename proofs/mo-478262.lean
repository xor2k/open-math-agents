import OMAStatements.S_mo_478262

/-!
# Proof for mo-478262
-/

open OMA.S_mo_478262

private lemma cons_update_succ {n : ℕ} {V : Fin (n + 1) → Type}
    (w0 : V 0) (u : ∀ i : Fin n, V i.succ) (i : Fin n) (z : V i.succ) :
    Fin.cons w0 (Function.update u i z) = Function.update (Fin.cons w0 u) i.succ z := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
  · intro k
    by_cases h : k = i
    · subst h; simp
    · simp [h]

private lemma multilinear_factor {K : Type} [Field K] :
    ∀ (n : ℕ) (G : Fin n → Type) (V : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (ρ : ∀ i, G i → V i →ₗ[K] V i)
      (φ : ∀ i, V i →ₗ[K] K),
      (∀ i, φ i ≠ 0) →
      (∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i) →
      ∀ Φ : MultilinearMap K V K,
        (∀ i (g : G i) (v : ∀ j, V j), Φ (Function.update v i (ρ i g (v i))) = Φ v) →
        ∃! c : K, ∀ v : ∀ i, V i, Φ v = c * ∏ i : Fin n, φ i (v i)
  | 0, G, V, _, _, ρ, φ, _, _, Φ, _ => by
    refine ⟨Φ (fun i => Fin.elim0 i), ?_, ?_⟩
    · intro v
      have hv : v = fun i => Fin.elim0 i := by ext i; exact Fin.elim0 i
      rw [hv]
      simp
    · intro c hc
      have := hc (fun i => Fin.elim0 i)
      simpa using this.symm
  | n + 1, G, V, _, _, ρ, φ, hφ_ne, hmult, Φ, hinv => by
    -- Split off coordinate 0 using curryLeft
    have h0_ne : φ 0 ≠ 0 := hφ_ne 0
    have hex0 : ∃ w0 : V 0, φ 0 w0 ≠ 0 := by
      by_contra h
      push_neg at h
      apply h0_ne
      ext x
      exact h x
    obtain ⟨w0, hw0⟩ := hex0
    -- For each tail vector u : ∀ i : Fin n, V i.succ, the map x ↦ Φ (Fin.cons x u) is G 0-invariant
    let Φ_tail : MultilinearMap K (fun i : Fin n => V i.succ) K :=
      { toFun := fun u => (φ 0 w0)⁻¹ * Φ (Fin.cons w0 u)
        map_update_add' := fun u i x y => by
          have hcons : ∀ z, Fin.cons w0 (Function.update u i z) =
              Function.update (Fin.cons w0 u) i.succ z := fun z => by
            convert cons_update_succ w0 u i z
          rw [hcons, hcons, hcons, Φ.map_update_add, mul_add]
        map_update_smul' := fun u i c x => by
          have hcons : ∀ z, Fin.cons w0 (Function.update u i z) =
              Function.update (Fin.cons w0 u) i.succ z := fun z => by
            convert cons_update_succ w0 u i z
          rw [hcons, hcons, Φ.map_update_smul]
          change (φ 0 w0)⁻¹ * (c * Φ (Function.update (Fin.cons w0 u) i.succ x)) =
            c * ((φ 0 w0)⁻¹ * Φ (Function.update (Fin.cons w0 u) i.succ x))
          ring }
    have htail_inv : ∀ (i : Fin n) (g : G i.succ) (u : ∀ j : Fin n, V j.succ),
        Φ_tail (Function.update u i (ρ i.succ g (u i))) = Φ_tail u := by
      intro i g u
      change (φ 0 w0)⁻¹ * Φ (Fin.cons w0 (Function.update u i (ρ i.succ g (u i)))) =
        (φ 0 w0)⁻¹ * Φ (Fin.cons w0 u)
      have hcons : Fin.cons w0 (Function.update u i (ρ i.succ g (u i))) =
          Function.update (Fin.cons w0 u) i.succ (ρ i.succ g ((Fin.cons w0 u) i.succ)) := by
        simpa using cons_update_succ w0 u i (ρ i.succ g (u i))
      rw [hcons, hinv i.succ g]
    obtain ⟨c, hc, hc_uniq⟩ :=
      multilinear_factor n (fun i => G i.succ) (fun i => V i.succ)
        (fun i => ρ i.succ) (fun i => φ i.succ)
        (fun i => hφ_ne i.succ) (fun i => hmult i.succ) Φ_tail htail_inv
    refine ⟨c, ?_, ?_⟩
    · intro v
      let u : ∀ i : Fin n, V i.succ := fun i => v i.succ
      let ψ : V 0 →ₗ[K] K :=
        { toFun := fun x => Φ (Fin.cons x u)
          map_add' := fun x y => by
            have hcons : ∀ z, Fin.cons z u = Function.update (Fin.cons 0 u) 0 z := by
              intro z; ext j
              refine Fin.cases ?_ ?_ j <;> simp
            rw [hcons x, hcons y, hcons (x + y), Φ.map_update_add]
          map_smul' := fun a x => by
            have hcons : ∀ z, Fin.cons z u = Function.update (Fin.cons 0 u) 0 z := by
              intro z; ext j
              refine Fin.cases ?_ ?_ j <;> simp
            rw [hcons x, hcons (a • x), Φ.map_update_smul]
            rfl }
      have hψ_inv : ∀ g x, ψ (ρ 0 g x) = ψ x := by
        intro g x
        change Φ (Fin.cons (ρ 0 g x) u) = Φ (Fin.cons x u)
        have hcons : Fin.cons (ρ 0 g x) u = Function.update (Fin.cons x u) 0 (ρ 0 g ((Fin.cons x u) 0)) := by
          ext j
          refine Fin.cases ?_ ?_ j <;> simp
        rw [hcons, hinv 0 g]
      obtain ⟨d, hd⟩ := hmult 0 ψ hψ_inv
      have hdw : d * φ 0 w0 = Φ (Fin.cons w0 u) := by
        have := congrArg (fun f : V 0 →ₗ[K] K => f w0) hd
        simpa [ψ, smul_eq_mul] using this.symm
      have hd_eq : d = Φ_tail u := by
        change d = (φ 0 w0)⁻¹ * Φ (Fin.cons w0 u)
        rw [← hdw]
        field_simp [hw0]
      have hv_eq : v = Fin.cons (v 0) u := by
        ext j
        refine Fin.cases ?_ ?_ j <;> simp [u]
      calc Φ v
          = Φ (Fin.cons (v 0) u) := by rw [← hv_eq]
        _ = ψ (v 0) := rfl
        _ = d * φ 0 (v 0) := by
            have := congrArg (fun f : V 0 →ₗ[K] K => f (v 0)) hd
            simpa [smul_eq_mul] using this
        _ = Φ_tail u * φ 0 (v 0) := by rw [hd_eq]
        _ = (c * ∏ i : Fin n, φ i.succ (u i)) * φ 0 (v 0) := by rw [hc u]
        _ = c * (φ 0 (v 0) * ∏ i : Fin n, φ i.succ (v i.succ)) := by ring
        _ = c * ∏ i : Fin (n + 1), φ i (v i) := by rw [Fin.prod_univ_succ]
    · intro c' hc'
      apply hc_uniq
      intro u
      change (φ 0 w0)⁻¹ * Φ (Fin.cons w0 u) = c' * ∏ i : Fin n, φ i.succ (u i)
      rw [hc' (Fin.cons w0 u), Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      field_simp [hw0]

theorem OMA.solution : type_of% @OMA.S_mo_478262.main := by
  refine ⟨?_, ?_⟩
  · intro K _ n G V _ _ ρ φ hφ_ne hmult Φ hinv
    exact multilinear_factor n G V ρ φ hφ_ne hmult Φ hinv
  · intro K _ n G V _ _ ρ φ hφ_ne hmult I P hI hP hP_ne
    obtain ⟨cI, hcI, _⟩ := multilinear_factor n G V ρ φ hφ_ne hmult I hI
    obtain ⟨cP, hcP, _⟩ := multilinear_factor n G V ρ φ hφ_ne hmult P hP
    have hcP_ne : cP ≠ 0 := by
      intro h0
      apply hP_ne
      ext v
      rw [hcP v, h0, zero_mul]
      rfl
    refine ⟨cI * cP⁻¹, ?_, ?_⟩
    · intro v
      rw [hcI v, hcP v]
      field_simp [hcP_ne]
    · intro lam hlam
      have hex_prod : ∃ v : ∀ i : Fin n, V i, ∏ i : Fin n, φ i (v i) ≠ 0 := by
        have hchoose : ∀ i : Fin n, ∃ x : V i, φ i x ≠ 0 := by
          intro i
          by_contra h
          push_neg at h
          apply hφ_ne i
          ext x
          exact h x
        choose v hv using hchoose
        exact ⟨v, Finset.prod_ne_zero_iff.mpr fun i _ => hv i⟩
      obtain ⟨v, hv⟩ := hex_prod
      have h1 := hlam v
      rw [hcI v, hcP v] at h1
      have h2 : cI = lam * cP := mul_right_cancel₀ hv (by rw [h1, mul_assoc])
      rw [h2]
      field_simp [hcP_ne]
