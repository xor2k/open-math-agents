import OMAStatements.S_mo_275349
import Mathlib.Tactic.Abel

open OMA.S_mo_275349

namespace OMA.P_mo_275349

private lemma add_hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (g : A → B) (hg : ∀ a b, g (a + b) = g a + g b) : g 0 = 0 := by
  have h := hg 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

private lemma sub_hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (g : A → B) (hg0 : g 0 = 0) (hg : ∀ a b, g (a - b) = g a - g b) (a : A) :
    g (-a) = -g a := by
  have h := hg 0 a
  rw [zero_sub, hg0, zero_sub] at h
  exact h

private lemma signAction_sub_one {A : Type} [AddCommGroup A] (p : ℤ) (a : A) :
    signAction (p - 1) a = -signAction p a := by
  unfold signAction
  split_ifs with h1 h2
  · omega
  · exact (neg_neg a).symm
  · rfl
  · omega

end OMA.P_mo_275349

theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hdM_add hdS_sub hf_add hdM2 hdS2 hcomm
    have hdM0 : ∀ q, dM q 0 = 0 := fun q => OMA.P_mo_275349.add_hom_zero (dM q) (hdM_add q)
    have hf0 : ∀ q, fStar q 0 = 0 := fun q => OMA.P_mo_275349.add_hom_zero (fStar q) (hf_add q)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q x
      ext
      · simp [coneDiff, hdM2]
      · simp only [coneDiff, Prod.snd_zero]
        have hzero : dS q (dS (q - 1) x.2) = 0 := by
          have h := hdS2 (q - 1) x.2
          rwa [sub_add_cancel] at h
        rw [add_sub_cancel_right, hdS_sub, hcomm, hzero, sub_zero, sub_self]
    · intro θ
      rfl
    · intro θ₁ θ₂ h
      exact (Prod.mk.inj h).2
    · intro ω
      exact ⟨(ω, 0), rfl⟩
    · intro x
      constructor
      · intro hx
        exact ⟨x.2, by ext <;> [exact hx.symm; rfl]⟩
      · rintro ⟨θ, rfl⟩
        rfl
    · intro q θ
      ext
      · simp [coneDiff, coneAlpha, hdM0]
      · simp only [coneDiff, coneAlpha, hf0, zero_sub, add_sub_cancel_right]
    · intro q x
      rfl
  · intro A_M A_S _ _ dM dS fStar hdM0 hdS_sub hdS0 hf0 hf_sub hdM2 hdS2 hcomm
    have hdS_neg : ∀ q θ, dS q (-θ) = -dS q θ :=
      fun q => OMA.P_mo_275349.sub_hom_neg (dS q) (hdS0 q) (hdS_sub q)
    refine ⟨?_, ?_, ?_⟩
    · intro q ω hω
      constructor
      · rintro ⟨x, hx, η, hη⟩
        have hx1 : dM q x.1 = 0 := (Prod.mk.inj hx).1
        have hx2 : fStar q x.1 - dS (q - 1) x.2 = 0 := (Prod.mk.inj hx).2
        have hfx : fStar q x.1 = dS (q - 1) x.2 := sub_eq_zero.mp hx2
        change x.1 - ω = dM (q - 1) η at hη
        have hfsub := congrArg (fStar q) hη
        rw [hf_sub, hfx] at hfsub
        have hf_dM : fStar q (dM (q - 1) η) = dS (q - 1) (fStar (q - 1) η) := by
          have h := (hcomm (q - 1) η).symm
          rwa [sub_add_cancel] at h
        rw [hf_dM] at hfsub
        refine ⟨x.2 - fStar (q - 1) η, ?_⟩
        rw [hdS_sub, ← hfsub]
        abel
      · rintro ⟨θ, hθ⟩
        refine ⟨(ω, θ), ?_, 0, ?_⟩
        · ext
          · exact hω
          · simp [coneDiff, hθ]
        · simp [coneBeta, hdM0]
    · intro q θ hθ
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x.1, -x.2, (Prod.mk.inj hx).1, ?_⟩
        have hx2 : fStar q x.1 - dS (q - 1) x.2 = θ := (Prod.mk.inj hx).2
        rw [hdS_neg, ← hx2]
        abel
      · rintro ⟨ω, η, hω, hη⟩
        refine ⟨(ω, -η), ?_⟩
        ext
        · exact hω
        · simp only [coneDiff, coneAlpha, hdS_neg, sub_neg_eq_add]
          rw [← hη]
          abel
    · intro q x hx
      have hx1 : dM (q + 1) x.1 = 0 := (Prod.mk.inj hx).1
      have hx2 : fStar (q + 1) x.1 - dS q x.2 = 0 := by
        simpa [coneDiff] using (Prod.mk.inj hx).2
      have hfx : fStar (q + 1) x.1 = dS q x.2 := sub_eq_zero.mp hx2
      constructor
      · rintro ⟨θ, hθ, y, hy⟩
        exact ⟨y.1, by simpa [coneBeta, coneAlpha, coneDiff] using (Prod.mk.inj hy).1⟩
      · rintro ⟨η, hη⟩
        change x.1 = dM q η at hη
        refine ⟨x.2 - fStar q η, ?_, (η, 0), ?_⟩
        · rw [hdS_sub, hcomm, ← hη, hfx, sub_self]
        · ext
          · simpa [coneBeta, coneAlpha, coneDiff] using hη
          · simp [coneAlpha, coneDiff, hdS0]
  · intro A_M A_S _ _ dM dS fStar mulM mulS hM_assoc hS_assoc hS_sub hS_neg hf_mul hcomm hdM_leib hdS_leib
    refine ⟨?_, ?_, ?_⟩
    · intro p q x₁ x₂
      ext
      · simp [coneDiff, coneProd, hdM_leib]
      · simp only [coneDiff, coneProd, Prod.snd_add, hf_mul]
        have hpq : p + q - 1 = (p - 1) + q := by omega
        rw [hpq, hdS_leib, hcomm, OMA.P_mo_275349.signAction_sub_one, hS_sub]
        abel
    · intro q r x₁ x₂ x₃
      ext
      · simp [coneProd, hM_assoc]
      · simp [coneProd, hS_assoc, hf_mul]
    · intro q x₁ x₂
      rfl
  · intro A_M A_S _ _ dM dS fStar gStar K hdS_sub hK
    refine ⟨?_, ?_, ?_⟩
    · intro q x
      ext
      · rfl
      · simp only [coneHomotopyMap, coneDiff, hdS_sub]
        rw [eq_add_of_sub_eq (hK q x.1)]
        abel
    · intro q x
      ext <;> simp [coneHomotopyMap]
    · intro q x
      ext <;> simp [coneHomotopyMap]
  · intro A_M A_S _ _ dM dS fStar hdM_sub hdM2 hdS0 hf_sub hcomm hf_surj
    refine ⟨?_, ?_⟩
    · intro q x hx
      have hx1 : dM q x.1 = 0 := (Prod.mk.inj hx).1
      have hx2 : fStar q x.1 - dS (q - 1) x.2 = 0 := (Prod.mk.inj hx).2
      have hfx : fStar q x.1 = dS (q - 1) x.2 := sub_eq_zero.mp hx2
      obtain ⟨η, hη⟩ := hf_surj (q - 1) x.2
      refine ⟨x.1 - dM (q - 1) η, η, ?_, ?_, ?_⟩
      · have hdM_zero : dM q (dM (q - 1) η) = 0 := by
          have h := hdM2 (q - 1) η
          rwa [sub_add_cancel] at h
        rw [hdM_sub, hx1, hdM_zero, sub_zero]
      · have hf_dM : fStar q (dM (q - 1) η) = dS (q - 1) (fStar (q - 1) η) := by
          have h := (hcomm (q - 1) η).symm
          rwa [sub_add_cancel] at h
        rw [hf_sub, hfx, hf_dM, hη, sub_self]
      · ext
        · simp [coneEmbed, coneDiff]
        · simp [coneEmbed, coneDiff, hdS0, hη]
    · intro q ω y hfω hy
      have hy1 : ω = dM (q - 1) y.1 := (Prod.mk.inj hy).1
      have hy2 : 0 = fStar (q - 1) y.1 - dS ((q - 1) - 1) y.2 := (Prod.mk.inj hy).2
      have hq2 : (q - 1) - 1 = q - 2 := by omega
      rw [hq2] at hy2
      have hfy : fStar (q - 1) y.1 = dS (q - 2) y.2 := (sub_eq_zero.mp hy2.symm)
      obtain ⟨ξ, hξ⟩ := hf_surj (q - 2) y.2
      refine ⟨y.1 - dM (q - 2) ξ, ?_, ?_⟩
      · have hf_dM : fStar (q - 1) (dM (q - 2) ξ) = dS (q - 2) (fStar (q - 2) ξ) := by
          have h := (hcomm (q - 2) ξ).symm
          have hq : q - 2 + 1 = q - 1 := by omega
          rwa [hq] at h
        rw [hf_sub, hfy, hf_dM, hξ, sub_self]
      · have hdM_zero : dM (q - 1) (dM (q - 2) ξ) = 0 := by
          have h := hdM2 (q - 2) ξ
          have hq : q - 2 + 1 = q - 1 := by omega
          rwa [hq] at h
        rw [hdM_sub, ← hy1, hdM_zero, sub_zero]
