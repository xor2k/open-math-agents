import OMAStatements.S_mo_317088

open OMA.S_mo_317088 Polynomial

namespace F243d

lemma cubic_natDegree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

lemma cubic_ne_zero : cubic ≠ 0 := by
  intro h
  have h3 := cubic_natDegree
  rw [h] at h3
  simp at h3

lemma no_rat_root (r : ℚ) : r ^ 3 - r - 1 ≠ 0 := by
  intro h
  have hint : IsIntegral ℤ r := by
    refine ⟨X ^ 3 - X - 1, ?_, ?_⟩
    · monicity!
    · simp [h]
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hn] at h
  have h2 : (n : ℤ) ^ 3 - n - 1 = 0 := by
    have h5 : ((n ^ 3 - n - 1 : ℤ) : ℚ) = 0 := by
      push_cast
      simpa using h
    exact_mod_cast h5
  have h3 : n * (n ^ 2 - 1) = 1 := by linear_combination h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with rfl | rfl <;> norm_num at h2

lemma cubic_irr : Irreducible cubic := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three
    (by have := cubic_natDegree; omega) (by have := cubic_natDegree; omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots cubic_ne_zero] at hr
  have h : r ^ 3 - r - 1 = 0 := by simpa [cubic, IsRoot] using hr
  exact no_rat_root r h

lemma real_root_unique (a b : ℝ) (ha : a ^ 3 - a - 1 = 0) (hb : b ^ 3 - b - 1 = 0) :
    a = b := by
  by_contra hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : a ^ 2 + a * b + b ^ 2 = 1 := by
    have h : (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hne
    · linarith
  have hq : a * b * (a + b) = -1 := by linear_combination a * h1 - ha
  have e : ((a - b) * (a + 2 * b) * (2 * a + b)) ^ 2
      = 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (a + b)) ^ 2 := by ring
  rw [h1, hq] at e
  linarith [sq_nonneg ((a - b) * (a + 2 * b) * (2 * a + b))]

lemma card_real : Fintype.card (cubic.rootSet ℝ) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [mem_rootSet] at ha hb
  have ha2 : a ^ 3 - a - 1 = 0 := by simpa [cubic] using ha.2
  have hb2 : b ^ 3 - b - 1 = 0 := by simpa [cubic] using hb.2
  exact Subtype.ext (real_root_unique a b ha2 hb2)

lemma card_complex : Fintype.card (cubic.rootSet ℂ) = 3 := by
  rw [card_rootSet_eq_natDegree cubic_irr.separable (IsAlgClosed.splits _), cubic_natDegree]

lemma act_bij : Function.Bijective act := by
  unfold act
  apply Polynomial.Gal.galActionHom_bijective_of_prime_degree' cubic_irr
  · rw [cubic_natDegree]; norm_num
  · have h1 := card_real
    have h2 := card_complex
    omega
  · have h2 := card_complex
    omega

lemma disc (a b c : ℂ)
    (h : cubic.map (algebraMap ℚ ℂ) = (X - C a) * (X - C b) * (X - C c)) :
    ((a - b) * (b - c) * (c - a)) ^ 2 = -23 := by
  have ev : ∀ z : ℂ, z ^ 3 - z - 1 = (z - a) * (z - b) * (z - c) := by
    intro z
    have h2 := congrArg (Polynomial.eval z) h
    simpa [cubic] using h2
  have e0 := ev 0
  have e1 := ev 1
  have e2 := ev (-1)
  have h3 : a * b * c = 1 := by linear_combination e0
  have h1 : a + b + c = 0 := by linear_combination (-1) * e0 + (1 / 2) * e1 + (1 / 2) * e2
  have h2 : a * b + b * c + c * a = -1 := by
    linear_combination (-1 / 2) * e1 + (1 / 2) * e2
  linear_combination
    ((a + b + c) * (a * b + b * c + c * a) ^ 2 - 4 * (a + b + c) ^ 2 * (a * b * c)
      + 18 * (a * b + b * c + c * a) * (a * b * c)) * h1
    + (-4 * ((a * b + b * c + c * a) ^ 2 - (a * b + b * c + c * a) + 1)) * h2
    + (-27 * (a * b * c + 1)) * h3

lemma affine_perm : ∀ (τ : Equiv.Perm (ZMod 3)) (x : ZMod 3),
    τ x = (τ 1 - τ 0) * x + τ 0 := by decide

lemma perm_exists : ∀ e b : ZMod 3, e = 1 ∨ e = -1 →
    ∃ τ : Equiv.Perm (ZMod 3), τ 1 - τ 0 = e ∧ τ 0 = b := by decide

lemma sign_perm3 : ∀ τ : Equiv.Perm (ZMod 3),
    (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ZMod 3) = τ 1 - τ 0 := by decide

lemma fix_perm3 : ∀ τ : Equiv.Perm (ZMod 3),
    (((Finset.univ.filter (fun x => τ x = x)).card : ℕ) : ZMod 3) - 1 = τ 1 - τ 0 + 1 := by
  decide

lemma nonsplit_aux : ∀ w0 w1 c : ZMod 3, w1 ≠ 0 → w0 + w1 = c * w0 → w1 = c * w1 → False := by
  decide

lemma tri_mul (e b e2 b2 : ZMod 3) : tri e b * tri e2 b2 = tri (e * e2) (e * b2 + b) := by
  unfold tri
  rw [Matrix.mul_fin_two]
  simp

lemma tri_inj {e b e2 b2 : ZMod 3} (h : tri e b = tri e2 b2) : e = e2 ∧ b = b2 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [tri] at h00 h01
  exact ⟨h00, h01⟩

/-- Every permutation of F_3 is affine; this is the resulting matrix representation. -/
def aff : Equiv.Perm (ZMod 3) →* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun τ := tri (τ 1 - τ 0) (τ 0)
  map_one' := by
    simp only [Equiv.Perm.one_apply, sub_zero]
    unfold tri
    exact Matrix.one_fin_two.symm
  map_mul' σ τ := by
    have h1 := affine_perm σ (τ 1)
    have h0 := affine_perm σ (τ 0)
    rw [tri_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h0]
    congr 1
    ring

end F243d

open F243d

theorem OMA.solution : type_of% @OMA.S_mo_317088.main := by
  refine ⟨act_bij, disc, ?_⟩
  let e : ↥(cubic.rootSet ℂ) ≃ ZMod 3 :=
    Fintype.equivOfCardEq (by rw [card_complex, ZMod.card])
  let T : cubic.Gal → Equiv.Perm (ZMod 3) := fun σ => e.permCongr (act σ)
  let ρ : cubic.Gal →* Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    aff.comp (e.permCongrHom.toMonoidHom.comp act)
  have hρ : ∀ σ, ρ σ = tri (T σ 1 - T σ 0) (T σ 0) := fun σ => rfl
  have hTinj : Function.Injective T := fun σ σ2 h => act_bij.1 (e.permCongr.injective h)
  have hTsurj : Function.Surjective T := fun τ => by
    obtain ⟨σ, hσ⟩ := act_bij.2 (e.permCongr.symm τ)
    refine ⟨σ, ?_⟩
    show e.permCongr (act σ) = τ
    rw [hσ, Equiv.apply_symm_apply]
  have hsurj : ∀ e2 b : ZMod 3, e2 = 1 ∨ e2 = -1 → ∃ σ, ρ σ = tri e2 b := by
    intro e2 b he
    obtain ⟨τ, h1, h0⟩ := perm_exists e2 b he
    obtain ⟨σ, hσ⟩ := hTsurj τ
    exact ⟨σ, by rw [hρ, hσ, h1, h0]⟩
  refine ⟨ρ, ?_, ?_, hsurj, ?_, ?_⟩
  · intro σ σ2 h
    rw [hρ, hρ] at h
    obtain ⟨h1, h0⟩ := tri_inj h
    apply hTinj
    ext x
    rw [affine_perm (T σ) x, affine_perm (T σ2) x, h1, h0]
  · intro σ
    refine ⟨T σ 0, ?_⟩
    rw [hρ, ← sign_perm3 (T σ)]
    congr 1
    show _ = (((Equiv.Perm.sign (act σ) : ℤˣ) : ℤ) : ZMod 3)
    rw [← Equiv.Perm.sign_permCongr e (act σ)]
  · rintro ⟨w, hw, h⟩
    obtain ⟨σ, hσ⟩ := hsurj 1 1 (Or.inl rfl)
    obtain ⟨c, hc⟩ := h σ
    rw [hσ] at hc
    have h0 : w 0 + w 1 = c * w 0 := by
      have h5 := congrFun hc 0
      simpa [tri, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h5
    have h1 : w 1 = c * w 1 := by
      have h5 := congrFun hc 1
      simpa [tri, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h5
    exact nonsplit_aux (w 0) (w 1) c hw h0 h1
  · intro σ
    have hset : ⇑e '' Function.fixedPoints ⇑(act σ)
        = ↑(Finset.univ.filter (fun x => T σ x = x)) := by
      ext y
      simp only [Set.mem_image, Function.mem_fixedPoints, Function.IsFixedPt,
        Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        show e.permCongr (act σ) (e x) = e x
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hx]
      · intro hy
        have hy2 : e (act σ (e.symm y)) = y := by
          rw [← Equiv.permCongr_apply]
          exact hy
        exact ⟨e.symm y, e.injective (by rw [hy2, Equiv.apply_symm_apply]),
          Equiv.apply_symm_apply e y⟩
    have hfix : (Function.fixedPoints ⇑(act σ)).ncard
        = (Finset.univ.filter (fun x => T σ x = x)).card := by
      rw [← Set.ncard_image_of_injective _ e.injective, hset, Set.ncard_coe_finset]
    rw [hρ, hfix, fix_perm3 (T σ)]
    simp [tri, Matrix.trace_fin_two]
