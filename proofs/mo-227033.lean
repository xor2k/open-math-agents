import OMAStatements.S_mo_227033
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic

namespace OMA.S_mo_227033_Helper

open OMA.S_mo_227033

private lemma coboundary3_is_cocycle {G A : Type} [Group G] [AddCommGroup A]
    (β : G → G → A) :
    ∃ α : Cocycle3 G A, α.fn = coboundary3Fn β := by
  refine ⟨⟨coboundary3Fn β, fun x y z w => ?_⟩, rfl⟩
  simp only [coboundary3Fn, mul_assoc]
  abel

private lemma cohomologous3_refl {G A : Type} [Group G] [AddCommGroup A]
    (α : Cocycle3 G A) : Cohomologous3 α α := by
  refine ⟨fun _ _ => 0, fun x y z => ?_⟩
  simp only [coboundary3Fn]
  abel

private lemma cohomologous3_symm {G A : Type} [Group G] [AddCommGroup A]
    {α₁ α₂ : Cocycle3 G A} (h : Cohomologous3 α₁ α₂) : Cohomologous3 α₂ α₁ := by
  rcases h with ⟨β, hβ⟩
  refine ⟨fun x y => -β x y, fun x y z => ?_⟩
  have h1 := hβ x y z
  simp only [coboundary3Fn] at h1 ⊢
  have h2 : α₂.fn x y z - α₁.fn x y z = -(α₁.fn x y z - α₂.fn x y z) := by abel
  rw [h2, h1]
  abel

private lemma cohomologous3_trans {G A : Type} [Group G] [AddCommGroup A]
    {α₁ α₂ α₃ : Cocycle3 G A} (h₁ : Cohomologous3 α₁ α₂) (h₂ : Cohomologous3 α₂ α₃) :
    Cohomologous3 α₁ α₃ := by
  rcases h₁ with ⟨β₁, hβ₁⟩
  rcases h₂ with ⟨β₂, hβ₂⟩
  refine ⟨fun x y => β₁ x y + β₂ x y, fun x y z => ?_⟩
  have h1 := hβ₁ x y z
  have h2 := hβ₂ x y z
  simp only [coboundary3Fn] at h1 h2 ⊢
  have h3 : α₁.fn x y z - α₃.fn x y z =
      (α₁.fn x y z - α₂.fn x y z) + (α₂.fn x y z - α₃.fn x y z) := by abel
  rw [h3, h1, h2]
  abel

private lemma pullback3_cohomologous {H G A : Type} [Group H] [Group G] [AddCommGroup A]
    (f : GrpHom H G) {α₁ α₂ : Cocycle3 G A} (h : Cohomologous3 α₁ α₂) :
    Cohomologous3 (pullback3 f α₁) (pullback3 f α₂) := by
  rcases h with ⟨β, hβ⟩
  refine ⟨fun x y => β (f.toFun x) (f.toFun y), fun x y z => ?_⟩
  simp only [pullback3, coboundary3Fn, f.map_mul]
  exact hβ (f.toFun x) (f.toFun y) (f.toFun z)

private lemma innerAut_cohomologous {G A : Type} [Group G] [AddCommGroup A]
    (α : Cocycle3 G A) (c : G) :
    Cohomologous3 (pullback3 (innerAut c) α) α := by
  let f : G → G := (innerAut c).toFun
  let β : G → G → A := fun x y => -(α.fn c x y - α.fn (f x) c y + α.fn (f x) (f y) c)
  refine ⟨β, fun x y z => ?_⟩
  have hfx : f x * c = c * x := by
    simp only [f, innerAut, mul_assoc, inv_mul_cancel, mul_one]
  have hfy : f y * c = c * y := by
    simp only [f, innerAut, mul_assoc, inv_mul_cancel, mul_one]
  have hfz : f z * c = c * z := by
    simp only [f, innerAut, mul_assoc, inv_mul_cancel, mul_one]
  have hfxy : f (x * y) = f x * f y := (innerAut c).map_mul x y
  have hfyz : f (y * z) = f y * f z := (innerAut c).map_mul y z
  have h1 := α.cocycle c x y z
  have h2 := α.cocycle (f x) c y z
  have h3 := α.cocycle (f x) (f y) c z
  have h4 := α.cocycle (f x) (f y) (f z) c
  rw [hfx, ← hfy] at h2
  rw [← hfz] at h3
  have hzero :
      -(α.fn x y z + α.fn c (x * y) z + α.fn c x y - (α.fn (c * x) y z + α.fn c x (y * z))) +
      (α.fn c y z + α.fn (f x) (f y * c) z + α.fn (f x) c y -
        (α.fn (c * x) y z + α.fn (f x) c (y * z))) -
      (α.fn (f y) c z + α.fn (f x) (f y * c) z + α.fn (f x) (f y) c -
        (α.fn (f x * f y) c z + α.fn (f x) (f y) (f z * c))) +
      (α.fn (f y) (f z) c + α.fn (f x) (f y * f z) c + α.fn (f x) (f y) (f z) -
        (α.fn (f x * f y) (f z) c + α.fn (f x) (f y) (f z * c))) = 0 := by
    rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3, sub_eq_zero.mpr h4]
    abel
  simp only [pullback3, coboundary3Fn, β, hfxy, hfyz]
  apply eq_of_sub_eq_zero
  rw [← hzero]
  change (α.fn (f x) (f y) (f z) - α.fn x y z) -
    (-(α.fn c y z - α.fn (f y) c z + α.fn (f y) (f z) c) -
      -(α.fn c (x * y) z - α.fn (f x * f y) c z + α.fn (f x * f y) (f z) c) +
      -(α.fn c x (y * z) - α.fn (f x) c (y * z) + α.fn (f x) (f y * f z) c) -
      -(α.fn c x y - α.fn (f x) c y + α.fn (f x) (f y) c)) = _
  abel

private lemma conjugate_embedding_cohomologous {H G A : Type} [Group H] [Group G] [AddCommGroup A]
    (α : Cocycle3 G A) (c : G) (j₁ j₂ : GrpHom H G)
    (hj : ∀ h, j₂.toFun h = c * j₁.toFun h * c⁻¹) :
    Cohomologous3 (pullback3 j₂ α) (pullback3 j₁ α) := by
  have heq : pullback3 j₂ α = pullback3 j₁ (pullback3 (innerAut c) α) := by
    cases j₁ with
    | mk f₁ hf₁ =>
      cases j₂ with
      | mk f₂ hf₂ =>
        have hfun : f₂ = fun h => c * f₁ h * c⁻¹ := funext hj
        subst hfun
        rfl
  rw [heq]
  exact pullback3_cohomologous j₁ (innerAut_cohomologous α c)

private lemma semidirect_conj {K : Type} [Group K] (φ₁ φ₂ : InvolAut K)
    (ψ ψinv : GrpHom K K)
    (h1 : ∀ k, ψinv.toFun (ψ.toFun k) = k)
    (h2 : ∀ k, ψ.toFun (ψinv.toFun k) = k)
    (hconj : ∀ k, φ₂.toHom.toFun k = ψ.toFun (φ₁.toHom.toFun (ψinv.toFun k))) :
    ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
      (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
      (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
      (∀ p q, F (semiMul p q) = semiMul (F p) (F q)) := by
  refine ⟨fun p => ⟨ψinv.toFun p.fst, p.snd⟩, fun q => ⟨ψ.toFun q.fst, q.snd⟩, ?_, ?_, ?_⟩
  · intro ⟨k, b⟩
    simp only [h2]
  · intro ⟨k, b⟩
    simp only [h1]
  · intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    cases b₁ with
    | false =>
      simp only [semiMul, actZ2, ψinv.map_mul]
    | true =>
      simp only [semiMul, actZ2, ψinv.map_mul, hconj, h1]

private lemma semidirect_inner {K : Type} [Group K] (φ₁ φ₂ : InvolAut K)
    (c : K) (hc : c * φ₁.toHom.toFun c = 1)
    (hconj : ∀ k, φ₂.toHom.toFun k = c * φ₁.toHom.toFun k * c⁻¹) :
    ∃ (F : SemiDirectZ2 K φ₂ → SemiDirectZ2 K φ₁)
      (G : SemiDirectZ2 K φ₁ → SemiDirectZ2 K φ₂),
      (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
      (∀ k, F ⟨k, false⟩ = ⟨k, false⟩) ∧
      (∀ p q, F (semiMul p q) = semiMul (F p) (F q)) := by
  have hφc : φ₁.toHom.toFun c = c⁻¹ := eq_inv_of_mul_eq_one_right hc
  refine ⟨fun p => match p with | ⟨k, false⟩ => ⟨k, false⟩ | ⟨k, true⟩ => ⟨k * c, true⟩,
          fun q => match q with | ⟨k, false⟩ => ⟨k, false⟩ | ⟨k, true⟩ => ⟨k * c⁻¹, true⟩,
          ?_, ?_, ?_, ?_⟩
  · intro ⟨k, b⟩
    cases b with
    | false => rfl
    | true => simp only [mul_inv_cancel_right]
  · intro ⟨k, b⟩
    cases b with
    | false => rfl
    | true => simp only [inv_mul_cancel_right]
  · intro k
    rfl
  · intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    cases b₁ <;> cases b₂
    · rfl
    · simp only [semiMul, actZ2, Bool.false_xor, mul_assoc]
    · simp only [semiMul, actZ2, Bool.true_xor, Bool.not_false, hconj, mul_assoc,
        inv_mul_cancel, mul_one]
    · simp only [semiMul, actZ2, Bool.true_xor, Bool.not_true, hconj, φ₁.toHom.map_mul,
        hφc, mul_assoc]

private lemma z12_twelve_nsmul (x : Z12) : (12 : ℕ) • x = 0 := by
  cases x <;> rfl

private lemma z12_1288_nsmul (x : Z12) : (1288 : ℕ) • x = (4 : ℕ) • x := by
  have h1 : (1288 : ℕ) = 107 * 12 + 4 := rfl
  rw [h1, add_nsmul, mul_nsmul', z12_twelve_nsmul, nsmul_zero, zero_add]

private lemma transfer_bound (B : Type) [AddCommGroup B] (res : Z12 → B) (cor : B → Z12)
    (_hres : ∀ x y, res (x + y) = res x + res y)
    (hcor : ∀ u v, cor (u + v) = cor u + cor v)
    (hcomp : ∀ x : Z12, cor (res x) = (1288 : ℕ) • x) :
    (∀ x : Z12, res x = 0 → (4 : ℕ) • x = 0) ∧
    (∀ x y : Z12, (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 → res x = res y → x = y) := by
  have hcor0 : cor 0 = 0 := by
    have h0 := hcor 0 0
    rw [add_zero] at h0
    have h1 : cor 0 + cor 0 - cor 0 = cor 0 - cor 0 := congrArg (· - cor 0) h0.symm
    rw [add_sub_cancel_right, sub_self] at h1
    exact h1
  constructor
  · intro x hx
    have h1 := hcomp x
    rw [hx, hcor0, z12_1288_nsmul] at h1
    exact h1.symm
  · intro x y hx hy hxy
    have h1 : (4 : ℕ) • x = (4 : ℕ) • y := by
      rw [← z12_1288_nsmul, ← z12_1288_nsmul, ← hcomp, ← hcomp, hxy]
    have hx4 : (4 : ℕ) • x = x := by
      change (3 + 1) • x = x
      rw [add_nsmul, hx, zero_add, one_nsmul]
    have hy4 : (4 : ℕ) • y = y := by
      change (3 + 1) • y = y
      rw [add_nsmul, hy, zero_add, one_nsmul]
    rw [hx4, hy4] at h1
    exact h1

end OMA.S_mo_227033_Helper

theorem OMA.solution : type_of% @OMA.S_mo_227033.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A _ _
    exact ⟨OMA.S_mo_227033_Helper.coboundary3_is_cocycle,
      OMA.S_mo_227033_Helper.cohomologous3_refl,
      fun _ _ => OMA.S_mo_227033_Helper.cohomologous3_symm,
      fun _ _ _ => OMA.S_mo_227033_Helper.cohomologous3_trans,
      fun _ _ f _ _ => OMA.S_mo_227033_Helper.pullback3_cohomologous f,
      fun _ _ _ _ _ _ _ => rfl⟩
  · intro G A _ _ α c
    exact ⟨OMA.S_mo_227033_Helper.innerAut_cohomologous α c,
      fun _ _ j₁ j₂ hj => OMA.S_mo_227033_Helper.conjugate_embedding_cohomologous α c j₁ j₂ hj⟩
  · intro K _ φ₁ φ₂
    refine ⟨?_, ?_⟩
    · rintro ⟨ψ, ψinv, h1, h2, hconj⟩
      exact OMA.S_mo_227033_Helper.semidirect_conj φ₁ φ₂ ψ ψinv h1 h2 hconj
    · rintro ⟨c, hc, hconj⟩
      exact OMA.S_mo_227033_Helper.semidirect_inner φ₁ φ₂ c hc hconj
  · exact ⟨rfl, OMA.S_mo_227033_Helper.transfer_bound⟩
