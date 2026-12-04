import OMAStatements.S_mo_162210

open OMA.S_mo_162210

theorem OMA.solution : type_of% @OMA.S_mo_162210.main := by
  intro 𝕜 A B C _ _ _ _ _ _ _ _ _ _ i q hi hq hex
  classical
  let K := q.ker
  let L := Kᗮ
  have hK : IsClosed (K : Set B) := q.isClosed_ker
  letI : CompleteSpace K := hK.completeSpace_coe
  have hL : IsClosed (L : Set B) := Submodule.isClosed_orthogonal K
  letI : CompleteSpace L := hL.completeSpace_coe
  have hKL : IsCompl K L := Submodule.isCompl_orthogonal K
  have split (b : B) : ∃ k ∈ K, ∃ l ∈ L, k + l = b := by
    apply Submodule.mem_sup.mp
    rw [hKL.sup_eq_top]
    exact Submodule.mem_top
  have hzero (x : B) (hxK : x ∈ K) (hxL : x ∈ L) : x = 0 := by
    have hx : x ∈ K ⊓ L := ⟨hxK, hxL⟩
    rwa [hKL.inf_eq_bot, Submodule.mem_bot] at hx
  let r : L →L[𝕜] C := q.comp L.subtypeL
  have hr : Function.Bijective r := by
    constructor
    · intro x y heq
      have hker : (x : B) - (y : B) ∈ K := by
        change q ((x : B) - (y : B)) = 0
        rw [map_sub, sub_eq_zero]
        exact heq
      exact Subtype.ext (sub_eq_zero.mp (hzero _ hker (L.sub_mem x.property y.property)))
    · intro c
      obtain ⟨b, hb⟩ := hq c
      obtain ⟨k, hk, l, hl, hkl⟩ := split b
      refine ⟨⟨l, hl⟩, ?_⟩
      change q l = c
      have hk0 : q k = 0 := hk
      rw [← hkl, map_add, hk0, zero_add] at hb
      exact hb
  let er : L ≃L[𝕜] C := ContinuousLinearEquiv.ofBijective r
    (LinearMap.ker_eq_bot.mpr hr.1) (LinearMap.range_eq_top.mpr hr.2)
  let s : C →L[𝕜] B := L.subtypeL.comp er.symm.toContinuousLinearMap
  have hs (c : C) : q (s c) = c := er.apply_symm_apply c
  have hi0 (a : A) : q (i a) = 0 := (hex (i a)).2 ⟨a, rfl⟩
  let f : (A × C) →L[𝕜] B :=
    i.comp (ContinuousLinearMap.fst 𝕜 A C) + s.comp (ContinuousLinearMap.snd 𝕜 A C)
  have hf (z : A × C) : f z = i z.1 + s z.2 := rfl
  have hqf (z : A × C) : q (f z) = z.2 := by
    rw [hf, map_add, hi0, zero_add, hs]
  have hbij : Function.Bijective f := by
    constructor
    · intro x y heq
      have h₂ : x.2 = y.2 := by rw [← hqf x, ← hqf y, heq]
      have h₁ : x.1 = y.1 := by
        apply hi
        rw [hf, hf, h₂] at heq
        exact add_right_cancel heq
      exact Prod.ext h₁ h₂
    · intro b
      have hker : q (b - s (q b)) = 0 := by rw [map_sub, hs, sub_self]
      obtain ⟨a, ha⟩ := (hex _).1 hker
      refine ⟨(a, q b), ?_⟩
      rw [hf]
      change i a + s (q b) = b
      rw [ha, sub_add_cancel]
  let e : (A × C) ≃L[𝕜] B := ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨e, ?_, ?_⟩
  · intro a
    change f (a, 0) = i a
    rw [hf]
    change i a + s 0 = i a
    rw [map_zero, add_zero]
  · exact hqf
