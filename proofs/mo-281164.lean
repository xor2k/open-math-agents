import OMAStatements.S_mo_281164
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_281164

variable {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]

lemma factor {V W U : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] (d : V →ₗ[k] W) (p : V →ₗ[k] U)
    (hp : ∀ x, d x = 0 → p x = 0) : ∃ h : W →ₗ[k] U, p = h.comp d := by
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨h, hh⟩ := LinearMap.exists_extend (p.comp s)
  refine ⟨h, ?_⟩
  ext x
  have h1 : h (d x) = p (s (d.rangeRestrict x)) := LinearMap.congr_fun hh (d.rangeRestrict x)
  have h2 : d (s (d.rangeRestrict x)) = d x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
  have h3 := hp (x - s (d.rangeRestrict x)) (by rw [map_sub, h2, sub_self])
  rw [map_sub, sub_eq_zero] at h3
  rw [LinearMap.comp_apply, h1, h3]

lemma ind_mk {C : ChainComplex k obj} (f : FormalityMorphism C) (n : ℕ) (z : cycles C n) :
    inducedAut f n (Submodule.Quotient.mk z) = f.toFun n z := rfl

lemma ind_act {C : ChainComplex k obj} (φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n)
    (f : FormalityMorphism C) (n : ℕ) (q : Homology C n) :
    inducedAut (actFormality C φ f) n q = φ n (inducedAut f n q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

lemma exists_formality (C : ChainComplex k obj) : Nonempty (FormalityMorphism C) := by
  choose F hF using fun n => LinearMap.exists_extend (boundariesInCycles C n).mkQ
  have hF' : ∀ n (z : cycles C n), F n z = Submodule.Quotient.mk z :=
    fun n z => LinearMap.congr_fun (hF n) z
  have hc : ∀ n x, C.d n x ∈ cycles C n := by
    intro n x
    cases n with
    | zero => exact Submodule.mem_top
    | succ n => exact LinearMap.congr_fun (C.d_comp_d n) x
  have h0 : ∀ n, (F n).comp (C.d n) = 0 := by
    intro n
    ext x
    refine (hF' n ⟨C.d n x, hc n x⟩).trans ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  refine ⟨⟨F, h0, fun n => ?_⟩⟩
  have : inducedHomology C F h0 n = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext z
    exact hF' n z
  rw [this]
  exact Function.bijective_id

lemma homotopic_iff {C : ChainComplex k obj} (f g : FormalityMorphism C) :
    ChainHomotopic f g ↔ ∀ n : ℕ, inducedAut f n = inducedAut g n := by
  constructor
  · rintro ⟨h, h0, hs⟩ n
    ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [ind_mk, ind_mk]
    cases n with
    | zero => rw [h0]
    | succ n =>
      have h1 := LinearMap.congr_fun (hs n) z
      have h2 : C.d n z = 0 := z.2
      rw [LinearMap.comp_apply, h2, map_zero, LinearMap.sub_apply, sub_eq_zero] at h1
      exact h1
  · intro H
    have key : ∀ n (z : cycles C n), f.toFun n z = g.toFun n z := fun n z => by
      rw [← ind_mk, ← ind_mk, H n]
    choose h hh using fun n => factor (C.d n) (f.toFun (n + 1) - g.toFun (n + 1))
      (fun x hx => by
        rw [LinearMap.sub_apply, sub_eq_zero]
        exact key (n + 1) ⟨x, hx⟩)
    exact ⟨h, LinearMap.ext fun x => key 0 ⟨x, Submodule.mem_top⟩, hh⟩

lemma torsor (C : ChainComplex k obj) (x y : Quotient (chainHomotopySetoid C)) :
    ∃! φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n, actHomotopyClass C φ x = y := by
  induction x using Quotient.inductionOn with | _ f
  induction y using Quotient.inductionOn with | _ g
  have hiff : ∀ φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n,
      actHomotopyClass C φ (Quotient.mk _ f) = Quotient.mk _ g ↔
        ∀ n q, φ n (inducedAut f n q) = inducedAut g n q := by
    intro φ
    refine (Quotient.eq (r := chainHomotopySetoid C)).trans
      ((homotopic_iff (actFormality C φ f) g).trans ?_)
    refine forall_congr' fun n => ?_
    rw [LinearEquiv.ext_iff]
    exact forall_congr' fun q => by rw [ind_act]
  refine ⟨fun n => (inducedAut f n).symm.trans (inducedAut g n), (hiff _).2 fun n q => by simp, ?_⟩
  intro φ hφ
  funext n
  ext q
  have := (hiff φ).1 hφ n ((inducedAut f n).symm q)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

lemma act_refl (C : ChainComplex k obj) (x : Quotient (chainHomotopySetoid C)) :
    actHomotopyClass C (fun _ => LinearEquiv.refl k _) x = x := by
  induction x using Quotient.inductionOn with | _ f
  rfl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_281164.main := by
  intro k _ obj _ _ C
  refine ⟨exists_formality C, homotopic_iff, torsor C, ?_⟩
  intro A actA V hA h1 ht hV
  constructor
  · intro a b hab
    obtain ⟨φ, hφ, -⟩ := ht a b
    have h2 := hV φ a
    rw [hφ, ← hab] at h2
    have h3 := (torsor C (V a) (V a)).unique h2.symm (act_refl C _)
    rw [← hφ, h3, h1]
  · intro y
    obtain ⟨a⟩ := hA
    obtain ⟨φ, hφ, -⟩ := torsor C (V a) y
    exact ⟨actA φ a, (hV φ a).trans hφ⟩
