import OMAStatements.S_mo_281164
import Mathlib

namespace OMA_H_S
open OMA.S_mo_281164

variable {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {C : ChainComplex k obj}

theorem exists_formality (C : ChainComplex k obj) : Nonempty (FormalityMorphism C) := by
  have hp : ∀ n, ∃ p : obj n →ₗ[k] cycles C n, p.comp (cycles C n).subtype = LinearMap.id :=
    fun n => LinearMap.exists_leftInverse_of_injective _ (Submodule.ker_subtype _)
  choose p hp using hp
  have hp' : ∀ n (z : cycles C n), p n (z : obj n) = z := fun n z => LinearMap.congr_fun (hp n) z
  have hd : ∀ n, ((boundariesInCycles C n).mkQ.comp (p n)).comp (C.d n) = 0 := by
    intro n
    ext x
    have hc : C.d n x ∈ cycles C n := by
      cases n with
      | zero => exact Submodule.mem_top
      | succ m => exact LinearMap.congr_fun (C.d_comp_d m) x
    have := hp' n ⟨_, hc⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    rw [this, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  refine ⟨⟨fun n => (boundariesInCycles C n).mkQ.comp (p n), hd, fun n => ?_⟩⟩
  have : inducedHomology C (fun n => (boundariesInCycles C n).mkQ.comp (p n)) hd n = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext z
    show Submodule.Quotient.mk (p n (z : obj n)) = Submodule.Quotient.mk z
    rw [hp']
  rw [this]
  exact Function.bijective_id

theorem homotopic_iff (f g : FormalityMorphism C) :
    ChainHomotopic f g ↔ ∀ n : ℕ, inducedAut f n = inducedAut g n := by
  constructor
  · rintro ⟨h, h0, hs⟩ n
    apply LinearEquiv.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      show f.toFun n (z : obj n) = g.toFun n (z : obj n)
      cases n with
      | zero => rw [h0]
      | succ m =>
        have := LinearMap.congr_fun (hs m) (z : obj (m+1))
        have hz : C.d m (z : obj (m+1)) = 0 := z.2
        rw [LinearMap.sub_apply, LinearMap.comp_apply, hz, map_zero, sub_eq_zero] at this
        exact this
  · intro H
    have key : ∀ n (z : obj n), z ∈ cycles C n → f.toFun n z = g.toFun n z := by
      intro n z hz
      exact LinearEquiv.congr_fun (H n) (Submodule.Quotient.mk ⟨z, hz⟩)
    have : ∀ n, ∃ h : obj n →ₗ[k] Homology C (n + 1),
        f.toFun (n + 1) - g.toFun (n + 1) = h.comp (C.d n) := by
      intro n
      obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (C.d n).rangeRestrict
        (LinearMap.range_rangeRestrict _)
      obtain ⟨h, hh⟩ := LinearMap.exists_extend
        ((f.toFun (n + 1) - g.toFun (n + 1)).comp s)
      refine ⟨h, ?_⟩
      ext x
      have h1 := LinearMap.congr_fun hh ((C.d n).rangeRestrict x)
      have h2 := LinearMap.congr_fun hs ((C.d n).rangeRestrict x)
      have h3 : C.d n (s ((C.d n).rangeRestrict x)) = C.d n x := congrArg Subtype.val h2
      have h4 := key (n+1) (x - s ((C.d n).rangeRestrict x)) (by
        show C.d n _ = 0
        rw [map_sub, h3, sub_self])
      rw [map_sub, map_sub] at h4
      have h5 : h (C.d n x) = (f.toFun (n + 1) - g.toFun (n + 1)) (s ((C.d n).rangeRestrict x)) := h1
      rw [LinearMap.comp_apply, h5, LinearMap.sub_apply, LinearMap.sub_apply]
      exact sub_eq_sub_iff_sub_eq_sub.mpr h4
    choose h hh using this
    refine ⟨h, ?_, hh⟩
    ext x
    exact key 0 x Submodule.mem_top

theorem act_aut (φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n) (f : FormalityMorphism C) (n : ℕ)
    (q : Homology C n) : inducedAut (actFormality C φ f) n q = φ n (inducedAut f n q) := by
  induction q using Submodule.Quotient.induction_on with
  | H z => rfl

theorem torsor (x y : Quotient (chainHomotopySetoid C)) :
    ∃! φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n, actHomotopyClass C φ x = y := by
  induction x using Quotient.inductionOn with
  | h f =>
  induction y using Quotient.inductionOn with
  | h g =>
  refine ⟨fun n => (inducedAut f n).symm.trans (inducedAut g n), ?_, ?_⟩
  · apply Quotient.sound
    show ChainHomotopic _ g
    rw [homotopic_iff]
    intro n
    apply LinearEquiv.ext
    intro q
    rw [act_aut]
    simp
  · intro ψ hψ
    have h1 : ChainHomotopic (actFormality C ψ f) g := Quotient.exact hψ
    rw [homotopic_iff] at h1
    funext n
    apply LinearEquiv.ext
    intro q
    have := LinearEquiv.congr_fun (h1 n) ((inducedAut f n).symm q)
    rw [act_aut, LinearEquiv.apply_symm_apply] at this
    simpa using this

theorem act_refl (x : Quotient (chainHomotopySetoid C)) :
    actHomotopyClass C (fun _ => LinearEquiv.refl k _) x = x := by
  induction x using Quotient.inductionOn with
  | h f =>
  apply Quotient.sound
  show ChainHomotopic _ f
  rw [homotopic_iff]
  intro n
  apply LinearEquiv.ext
  intro q
  rw [act_aut]
  rfl

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_281164.main := by
  intro k _ obj _ _ C
  refine ⟨OMA_H_S.exists_formality C, OMA_H_S.homotopic_iff, OMA_H_S.torsor, ?_⟩
  intro A actA V hA h1 h2 h3
  constructor
  · intro a b hab
    obtain ⟨φ, hφ, -⟩ := h2 a b
    have e1 : OMA.S_mo_281164.actHomotopyClass C φ (V a) = V a := by
      rw [← h3, hφ, hab]
    have e2 := (OMA_H_S.torsor (V a) (V a)).unique e1 (OMA_H_S.act_refl (V a))
    rw [← hφ, e2, h1]
  · intro y
    obtain ⟨a⟩ := hA
    obtain ⟨φ, hφ, -⟩ := OMA_H_S.torsor (V a) y
    exact ⟨actA φ a, by rw [h3, hφ]⟩
