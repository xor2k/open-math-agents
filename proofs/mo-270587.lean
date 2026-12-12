import OMAStatements.S_mo_270587
import Mathlib.Data.Rat.Cast.Order

namespace OMA.S_mo_270587_proof

private def transportH {H : ℕ → ℕ → Type} [∀ q k, AddCommGroup (H q k)]
    {q₁ q₂ k₁ k₂ : ℕ} (hq : q₁ = q₂) (hk : k₁ = k₂) : H q₁ k₁ ≃+ H q₂ k₂ := by
  subst hq
  subst hk
  exact AddEquiv.refl _

end OMA.S_mo_270587_proof

theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn x
      refine ⟨x / (n : ℚ), ?_⟩
      have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact mul_div_cancel₀ x hn'
    · intro q₁ q₂ h
      funext k
      exact congrFun h (k + 1)
    · rintro ⟨q, hq⟩
      have h0 := congrFun hq 0
      simp at h0
  · intro TK TL TM TZ TH _ _ _ _ _ Tf Tg Tι Tf' Tπ h1 h2 h3 h4 h5 h6 h7
    refine ⟨?_, ?_⟩
    · intro h
      rcases h5 h with ⟨z, hz⟩
      exact ⟨Tι z, h2 z, z, rfl, hz⟩
    · intro y₁ y₂ z₁ z₂ hy₁ hy₂
      constructor
      · intro hπ
        have hsub : Tπ (z₁ - z₂) = 0 := by
          rw [map_sub, hπ, sub_self]
        rcases h7 (z₁ - z₂) hsub with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [← h1 x, hx, map_sub, hy₁, hy₂]
      · rintro ⟨x, hx⟩
        have hι : Tι (z₁ - z₂) = Tι (Tf' x) := by
          rw [map_sub, hy₁, hy₂, h1 x, hx]
        have hz : z₁ - z₂ = Tf' x := h3 _ _ hι
        have hπ0 : Tπ (z₁ - z₂) = 0 := by
          rw [hz]
          exact h6 x
        rw [map_sub, sub_eq_zero] at hπ0
        exact hπ0
  · intro H0Z H0J H _ _ _ ι0 π0 δ0 δ hι_inj hπ_comp_ι h_ex1 hδ0_comp_π h_ex2 hδ0_surj hδ_inj hδ_surj
    dsimp only
    have hι_inj2 : ∀ k x₁ x₂, ι0 k x₁ = ι0 k x₂ → x₁ = x₂ := by
      intro k x₁ x₂ h
      have h0 : ι0 k (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      exact sub_eq_zero.mp (hι_inj k (x₁ - x₂) h0)
    have dim_shift : ∀ m q k, 1 ≤ q →
        ∃ (f : H q (k + m) →+ H (q + m) k),
          (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
      intro m
      induction m with
      | zero =>
        intro q k _
        exact ⟨AddMonoidHom.id (H q k), fun _ h => h, fun y => ⟨y, rfl⟩⟩
      | succ m ih =>
        intro q k hq
        rcases ih (q + 1) k (Nat.le_add_left 1 q) with ⟨f_ih, hf_inj, hf_surj⟩
        let tDom : H q (k + (m + 1)) ≃+ H q ((k + m) + 1) :=
          OMA.S_mo_270587_proof.transportH rfl (Nat.add_assoc k m 1).symm
        let tCod : H ((q + 1) + m) k ≃+ H (q + (m + 1)) k :=
          OMA.S_mo_270587_proof.transportH (by omega) rfl
        let f : H q (k + (m + 1)) →+ H (q + (m + 1)) k :=
          tCod.toAddMonoidHom.comp (f_ih.comp ((δ q (k + m) hq).comp tDom.toAddMonoidHom))
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          have h1 : f_ih (δ q (k + m) hq (tDom x)) = 0 :=
            tCod.injective (by simpa [f] using hx)
          have h2 : δ q (k + m) hq (tDom x) = 0 := hf_inj _ h1
          have h3 : tDom x = 0 := hδ_inj q (k + m) hq _ h2
          exact tDom.injective (by simpa using h3)
        · intro y
          rcases hf_surj (tCod.symm y) with ⟨w, hw⟩
          rcases hδ_surj q (k + m) hq w with ⟨u, hu⟩
          refine ⟨tDom.symm u, ?_⟩
          simp [f, hu, hw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k y
      simp [AddMonoidHom.comp_apply, hπ_comp_ι]
    · refine ⟨?_, ?_, ?_⟩
      · intro x
        simp [AddMonoidHom.comp_apply, hπ_comp_ι]
      · exact hι_inj2 0
      · intro y hy
        simp only [AddMonoidHom.comp_apply] at hy
        exact h_ex1 0 y (hι_inj 1 _ hy)
    · intro m k
      have hs := dim_shift m 1 k (le_refl 1)
      rw [Nat.add_comm 1 m] at hs
      exact hs
    · intro m
      refine ⟨?_, ?_⟩
      · intro y
        constructor
        · intro hy
          simp only [AddMonoidHom.comp_apply] at hy
          exact h_ex1 (m + 1) y (hι_inj (m + 2) _ hy)
        · rintro ⟨z, rfl⟩
          simp [AddMonoidHom.comp_apply, hπ_comp_ι]
      · rcases dim_shift m 1 0 (le_refl 1) with ⟨f, hf_inj, hf_surj⟩
        let tDom : H 1 m ≃+ H 1 (0 + m) :=
          OMA.S_mo_270587_proof.transportH rfl (Nat.zero_add m).symm
        let tCod : H (1 + m) 0 ≃+ H (m + 1) 0 :=
          OMA.S_mo_270587_proof.transportH (Nat.add_comm 1 m) rfl
        let ψ : H0Z (m + 1) →+ H (m + 1) 0 :=
          tCod.toAddMonoidHom.comp (f.comp (tDom.toAddMonoidHom.comp (δ0 m)))
        refine ⟨ψ, ?_, ?_⟩
        · intro h
          rcases hf_surj (tCod.symm h) with ⟨w, hw⟩
          rcases hδ0_surj m (tDom.symm w) with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          simp [ψ, hz, hw]
        · intro z
          constructor
          · intro hz
            have h1 : f (tDom (δ0 m z)) = 0 := tCod.injective (by simpa [ψ] using hz)
            have h2 : tDom (δ0 m z) = 0 := hf_inj _ h1
            have h3 : δ0 m z = 0 := tDom.injective (by simpa using h2)
            rcases h_ex2 m z h3 with ⟨x, hx⟩
            exact ⟨x, by simp [AddMonoidHom.comp_apply, hx]⟩
          · rintro ⟨x, hx⟩
            have hx' : π0 m x = z :=
              hι_inj2 (m + 1) _ _ (by simpa [AddMonoidHom.comp_apply] using hx)
            have h0 : δ0 m z = 0 := by
              rw [← hx']
              exact hδ0_comp_π m x
            simp [ψ, h0]
  · intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _
      dA0 dA1 dB0 dB1 e0 e1 e2 ιA qA ιB qB
      he0 he1 hιA_inj hιA_ker hqA_surj hqA_ker hιB_inj hιB_ker hqB_surj hqB_ker
    let R : HA → HB → Prop := fun hA hB =>
      ∃ (zA : ZA) (zB : ZB), qA zA = hA ∧ qB zB = hB ∧ e1 (ιA zA) = ιB zB
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · intro hA
      rcases hqA_surj hA with ⟨zA, hzA⟩
      have hdA : dA1 (ιA zA) = 0 := (hιA_ker (ιA zA)).mpr ⟨zA, rfl⟩
      have hdB : dB1 (e1 (ιA zA)) = 0 := by
        rw [← he1, hdA, map_zero]
      rcases (hιB_ker (e1 (ιA zA))).mp hdB with ⟨zB, hzB⟩
      refine ⟨qB zB, ⟨zA, zB, hzA, rfl, hzB.symm⟩, ?_⟩
      rintro hB' ⟨zA', zB', hzA', rfl, he'⟩
      have hqA0 : qA (zA' - zA) = 0 := by
        rw [map_sub, hzA', hzA, sub_self]
      rcases (hqA_ker (zA' - zA)).mp hqA0 with ⟨xA, hxA⟩
      have hdB0 : dB0 (e0 xA) = ιB (zB' - zB) := by
        rw [← he0, hxA, map_sub, map_sub, map_sub, he', hzB]
      have hqB0 : qB (zB' - zB) = 0 := (hqB_ker (zB' - zB)).mpr ⟨e0 xA, hdB0⟩
      rw [map_sub, sub_eq_zero] at hqB0
      exact hqB0
    · intro hB
      rcases hqB_surj hB with ⟨zB, hzB⟩
      have hdB : dB1 (ιB zB) = 0 := (hιB_ker (ιB zB)).mpr ⟨zB, rfl⟩
      have hdA : dA1 (e1.symm (ιB zB)) = 0 := by
        apply e2.injective
        rw [he1, e1.apply_symm_apply, hdB, map_zero]
      rcases (hιA_ker (e1.symm (ιB zB))).mp hdA with ⟨zA, hzA⟩
      have heAB : e1 (ιA zA) = ιB zB := by
        rw [hzA, e1.apply_symm_apply]
      refine ⟨qA zA, ⟨zA, zB, rfl, hzB, heAB⟩, ?_⟩
      rintro hA' ⟨zA', zB', rfl, hzB', he'⟩
      have hqB0 : qB (zB' - zB) = 0 := by
        rw [map_sub, hzB', hzB, sub_self]
      rcases (hqB_ker (zB' - zB)).mp hqB0 with ⟨xB, hxB⟩
      have hdA0 : dA0 (e0.symm xB) = ιA (zA' - zA) := by
        apply e1.injective
        rw [he0, e0.apply_symm_apply, hxB, map_sub, map_sub, map_sub, he', heAB]
      have hqA0 : qA (zA' - zA) = 0 := (hqA_ker (zA' - zA)).mpr ⟨e0.symm xB, hdA0⟩
      rw [map_sub, sub_eq_zero] at hqA0
      exact hqA0
    · exact ⟨0, 0, map_zero qA, map_zero qB, by rw [map_zero, map_zero, map_zero]⟩
    · rintro hA₁ hA₂ hB₁ hB₂
        ⟨zA₁, zB₁, hzA₁, hzB₁, he₁⟩ ⟨zA₂, zB₂, hzA₂, hzB₂, he₂⟩
      refine ⟨zA₁ + zA₂, zB₁ + zB₂, ?_, ?_, ?_⟩
      · rw [map_add, hzA₁, hzA₂]
      · rw [map_add, hzB₁, hzB₂]
      · rw [map_add, map_add, map_add, he₁, he₂]
