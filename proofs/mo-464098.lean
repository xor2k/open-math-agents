import OMAStatements.S_mo_464098
import Mathlib

namespace OMA.Sol464098

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits OMA.S_mo_464098

universe u
variable (k : Type u) [Field k]

noncomputable def badAct : GaTimesA3 k ⟶ A3 k :=
  homOfVector (pullback.snd _ _ ≫ A3 k ↘ Base k)
    (fun i =>
      let x := (pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) i)
      let t := (pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨⟩)
      if i.down = 0 then x + t else if i.down = 1 then x + t ^ 2 else x)

theorem badAct_over : badAct k ≫ A3 k ↘ Base k = pullback.snd _ _ ≫ A3 k ↘ Base k := by
  simp [badAct]

theorem badAct_unital : zeroTimesId k ≫ badAct k = 𝟙 (A3 k) := by
  apply AffineSpace.hom_ext
  · simp only [badAct, homOfVector_over, zeroTimesId]
    rw [Category.assoc, homOfVector_over, pullback.lift_snd_assoc, Category.id_comp]
  · intro i
    unfold badAct
    rw [comp_homOfVector]
    simp only [homOfVector_appTop_coord, Function.comp_apply, Scheme.Hom.id_appTop]
    have h1 : (zeroTimesId k).appTop ((pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop
        (coord (Base k) ⟨⟩)) = 0 := by
      have e : zeroTimesId k ≫ pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k) = A3 k ↘ Base k ≫ gaZero k :=
        pullback.lift_fst _ _ _
      have := congrArg (fun f => f.appTop (coord (Base k) ⟨⟩)) e
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      rw [this]
      simp [gaZero]
    have h2 : (zeroTimesId k).appTop ((pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop
        (coord (Base k) i)) = coord (Base k) i := by
      have e : zeroTimesId k ≫ pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k) = 𝟙 (A3 k) :=
        pullback.lift_snd _ _ _
      have := congrArg (fun f => f.appTop (coord (Base k) i)) e
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      rw [this]
      simp
    split_ifs <;> simp [map_add, map_pow, h1, h2]


noncomputable def badμ : GaAction k := ⟨badAct k, badAct_over k, badAct_unital k⟩

noncomputable abbrev P3 := pullback (A3 k ↘ Base k) (A3 k ↘ Base k)

noncomputable def invShear : P3 k ⟶ GaTimesA3 k :=
  pullback.lift
    (homOfVector (pullback.snd _ _ ≫ A3 k ↘ Base k) (fun _ =>
      (pullback.fst (A3 k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨0⟩) -
      (pullback.snd (A3 k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨0⟩)))
    (pullback.snd _ _) (by simp)

theorem appc {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem shear_inv : shear (badμ k) ≫ invShear k = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, invShear, pullback.lift_fst, Category.id_comp]
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, homOfVector_over]
      rw [← Category.assoc, shear, pullback.lift_snd]
      exact (pullback.condition).symm
    · intro i
      rw [comp_homOfVector, homOfVector_appTop_coord]
      simp only [Function.comp_apply, map_sub]
      rw [← appc, ← appc, shear, pullback.lift_fst, pullback.lift_snd]
      simp [badμ, badAct]
  · rw [Category.assoc, invShear, pullback.lift_snd, Category.id_comp, shear, pullback.lift_snd]

theorem badμ_free : (badμ k).IsFree := by
  unfold GaAction.IsFree
  exact SplitMono.mono ⟨invShear k, shear_inv k⟩


noncomputable def sec (c : Γ(A3 k, ⊤)) : A3 k ⟶ GaTimesA3 k :=
  pullback.lift (homOfVector (A3 k ↘ Base k) (fun _ => c)) (𝟙 _) (by simp)

theorem sec_fst (c : Γ(A3 k, ⊤)) :
    (sec k c).appTop ((pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨⟩)) = c := by
  rw [← appc, sec, pullback.lift_fst, homOfVector_appTop_coord]

theorem sec_snd (c : Γ(A3 k, ⊤)) (i) :
    (sec k c).appTop ((pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) i)) =
      coord (Base k) i := by
  rw [← appc, sec, pullback.lift_snd]; rfl

theorem sec_idTimes (c : Γ(A3 k, ⊤)) (φ : A3 k ⟶ A3 k) (hφ : φ ≫ A3 k ↘ Base k = A3 k ↘ Base k)
    (hc : φ.appTop c = c) : sec k c ≫ idTimes φ hφ = φ ≫ sec k c := by
  apply pullback.hom_ext
  · rw [Category.assoc, idTimes, pullback.lift_fst, sec, pullback.lift_fst_assoc, Category.comp_id,
      Category.assoc, pullback.lift_fst, comp_homOfVector, hφ]
    congr 1
    funext _
    simp [hc]
  · rw [Category.assoc, idTimes, pullback.lift_snd, sec, pullback.lift_snd_assoc, Category.id_comp,
      Category.assoc, pullback.lift_snd, Category.comp_id]


theorem Mcoord (c : Γ(A3 k, ⊤)) (i) : (sec k c ≫ badAct k).appTop (coord (Base k) i) =
    if i.down = 0 then coord (Base k) i + c else if i.down = 1 then coord (Base k) i + c ^ 2
    else coord (Base k) i := by
  unfold badAct
  rw [comp_homOfVector, homOfVector_appTop_coord]
  simp only [Function.comp_apply]
  split_ifs <;> simp [map_add, map_pow, sec_fst, sec_snd]

theorem Tcoord (c : Γ(A3 k, ⊤)) (i) : (sec k c ≫ translationAction k).appTop (coord (Base k) i) =
    if i.down = 0 then coord (Base k) i + c else coord (Base k) i := by
  unfold translationAction
  rw [comp_homOfVector, homOfVector_appTop_coord]
  simp only [Function.comp_apply]
  split_ifs <;> simp [map_add, sec_fst, sec_snd]

theorem Tover (c : Γ(A3 k, ⊤)) : (sec k c ≫ translationAction k) ≫ A3 k ↘ Base k = A3 k ↘ Base k := by
  rw [Category.assoc, translationAction, homOfVector_over, sec, pullback.lift_snd_assoc, Category.id_comp]

theorem TT : (sec k 1 ≫ translationAction k) ≫ (sec k 1 ≫ translationAction k) =
    sec k (1 + 1) ≫ translationAction k := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Tover, Tover, Tover]
  · intro i
    rw [appc, Tcoord, Tcoord]
    by_cases h : i.down = 0
    · rw [if_pos h, if_pos h, map_add, Tcoord, if_pos h, map_one]; ring
    · rw [if_neg h, if_neg h, Tcoord, if_neg h]

noncomputable abbrev K := AlgebraicClosure (ULift.{u} (ZMod 3))

theorem charK : ringChar K.{u} ≠ 0 := by rw [ringChar.eq K.{u} 3]; norm_num

theorem noconj (H : ∀ μ : GaAction K.{u}, μ.IsFree → μ.IsConjugateToTranslation) : False := by
  let k := K.{u}
  obtain ⟨φ, ⟨hiso, hover⟩, hconj⟩ := H (badμ k) (badμ_free k)
  have hMT : ∀ c, φ.appTop c = c → (sec k c ≫ badAct k) ≫ φ =
      φ ≫ (sec k c ≫ OMA.S_mo_464098.translationAction k) := by
    intro c hc
    rw [Category.assoc]
    change sec k c ≫ (badμ k).act ≫ φ = _
    rw [hconj, ← Category.assoc, sec_idTimes k c φ hover hc, Category.assoc]
  have h1 := hMT 1 (map_one _)
  have h2 := hMT (1 + 1) (by rw [map_add, map_one])
  have key : ((sec k 1 ≫ badAct k) ≫
      (sec k 1 ≫ badAct k)) ≫ φ =
      (sec k (1 + 1) ≫ badAct k) ≫ φ := by
    rw [Category.assoc, h1, ← Category.assoc, h1, Category.assoc, TT, h2]
  have e := congrArg (fun f => Scheme.Hom.appTop f (coord (Base k) ⟨1⟩)) ((cancel_mono φ).mp key)
  simp only at e
  rw [appc, Mcoord, Mcoord] at e
  have f10 : ((1 : Fin 3) = 0) = False := by decide
  simp only [f10, if_false, if_true, one_pow] at e
  rw [map_add, map_one, Mcoord] at e
  simp only [f10, if_false, if_true, one_pow] at e
  have h3 : (3 : Γ(A3 k, ⊤)) = 0 := by
    have : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
    have h := congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (A3 k ↘ Base k).appTop) this
    simp only [map_zero] at h
    rwa [map_ofNat] at h
  have hne : Nonempty (⊤ : (A3 k).Opens) := by
    obtain ⟨x⟩ : Nonempty (Base k) := inferInstance
    obtain ⟨y, -⟩ := (A3 k ↘ Base k).surjective x
    exact ⟨⟨y, trivial⟩⟩
  have : (1 : Γ(A3 k, ⊤)) = 0 := by linear_combination e + h3
  exact one_ne_zero this

end OMA.Sol464098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098.main) := by
  intro H
  exact OMA.Sol464098.noconj (H _ OMA.Sol464098.charK)
