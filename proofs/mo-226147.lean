import OMAStatements.S_mo_226147
import Mathlib

open OMA.S_mo_226147

theorem OMA.solution : type_of% @OMA.S_mo_226147.main := by
  intro G X _ _ _ act I _ o ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨⟨fun i => b.u i • b.x i, fun i j => b.u j * (b.u i)⁻¹,
      ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro i
      simp
    · intro i j k _ _
      simp [mul_assoc]
    · intro i j hij
      rw [mul_smul, inv_smul_smul]
      exact act _ (b.chain hij)
    · intro i j _
      simp
  · intro a
    have hg (i j : I) (h : i ≤ j) : a.g i j = a.g o j * (a.g o i)⁻¹ := by
      rw [← a.comp o i j (ho i) h, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨⟨a.g o, fun i => (a.g o i)⁻¹ • a.y i, ?_⟩, ?_, hg⟩
    · intro i j hij
      have h := a.arrow i j hij
      rw [hg i j hij, mul_smul] at h
      simpa using act (a.g o j)⁻¹ h
    · intro i
      simp
  · intro a b c hb
    constructor
    · intro hc
      let t := (b.u o)⁻¹ * c.u o
      have hu (i : I) : c.u i = b.u i * t := by
        dsimp [t]
        rw [← mul_assoc, ← hb.2 o i (ho i), hc.2 o i (ho i)]
        simp [mul_assoc]
      refine ⟨t, hu, ?_⟩
      intro i
      have h := (hc.1 i).symm.trans (hb.1 i)
      rw [hu i, mul_smul] at h
      have e : t • c.x i = b.x i := by
        simpa using congrArg (fun x : X => (b.u i)⁻¹ • x) h
      rw [← e, inv_smul_smul]
    · rintro ⟨t, hu, hx⟩
      constructor
      · intro i
        rw [hb.1 i, hu i, hx i, mul_smul, smul_inv_smul]
      · intro i j hij
        rw [hb.2 i j hij, hu i, hu j]
        simp [mul_assoc]
  · intro a b hb J _ f h
    exact ⟨fun i => hb.1 (f i), fun i j hij => hb.2 (f i) (f j) (h hij)⟩
